import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1
import Mathlib
namespace Q7.Orbit033355
def adjacent (p x : Nat) : Bool := [1,2,4,8,16,32].contains (p ^^^ x)

def odd6 (x : Nat) : Bool :=
  ((List.range 6).countP x.testBit % 2 == 1)


-- Only the disjoint successive pairs of the projected walk are needed.
def paired : List Nat → Prop
  | [] => True
  | [_] => False
  | x :: y :: xs => adjacent x y = true ∧ paired xs


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem flip (x y : Nat) (hx : x < 64) (a : adjacent x y) :
    odd6 x != odd6 y := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => odd6 i.val != odd6 (i.val ^^^ k)) = true := by decide
  have t := List.all_eq_true.mp (all ⟨x,hx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp only [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] at t
  exact t

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem balance (w : List Nat) (bounds : ∀ x ∈ w, x < 64)
    (pairs : paired w) : 2 * w.countP odd6 = w.length := by
  match w with
  | [] => simp
  | [_] => exact False.elim pairs
  | x :: y :: xs =>
    have ih := balance xs (fun z hz => bounds z (by simp [hz])) pairs.2
    have f := flip x y (bounds x (by simp)) pairs.1
    cases ex : odd6 x <;> cases ey : odd6 y <;>
      simp [ex,ey] at f ⊢ <;> omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
-- true indexes odd holes (the two even ports).
def fstPort (b : Bool) : Nat := if b then 0 else 62
def sndPort (b : Bool) : Nat := if b then 48 else 14
def common (b : Bool) : List Nat := if b then [16,32] else [30,46]
def exclL (b : Bool) : List Nat := if b then [1,2,4,8] else [54,58,60,63]
def exclR (b : Bool) : List Nat := if b then [49,50,52,56] else [6,10,12,15]
def region (b : Bool) := common b ++ exclL b ++ exclR b
def columns (b : Bool) := (List.range 64).filter (fun x => odd6 x == b)
def outside (b : Bool) := (columns b).filter (fun x => !(region b).contains x)
def missing (w l : List Nat) := (l.filter (fun x => !w.contains x)).length

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem balanceBoth (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w) (b : Bool) : missing w (columns b) = 8 := by
  have no : (columns b).Nodup := List.nodup_range.sublist List.filter_sublist
  have bal := balance w bounds pairs
  have cnt : w.countP (fun x => odd6 x == b) = 24 := by
    have splitCount (l : List Nat) :
        l.countP odd6 + l.countP (fun x => !odd6 x) = l.length := by
      induction l with
      | nil => simp
      | cons x xs ih => cases e : odd6 x <;> simp [e] <;> omega
    have := splitCount w
    cases b
    · simp; change w.countP (fun x => !odd6 x) = 24; omega
    · simp; change w.countP odd6 = 24; omega
  have eq : ((columns b).filter w.contains).length = w.countP (fun x => odd6 x == b) := by
    rw [List.countP_eq_length_filter]
    apply Nat.le_antisymm
    · apply List.Nodup.length_le_of_subset (no.sublist List.filter_sublist)
      intro x hx
      simp only [columns,List.mem_filter,List.contains_iff_mem] at hx ⊢
      exact ⟨hx.2,hx.1.2⟩
    · apply List.Nodup.length_le_of_subset (nd.sublist List.filter_sublist)
      intro x hx
      simp only [columns,List.mem_filter,List.contains_iff_mem,List.mem_range] at hx ⊢
      exact ⟨⟨bounds x hx.1,hx.2⟩,hx.1⟩
  have part := partition (columns b) w (fun _ => true)
  have trivialFilter (l : List Nat) : l.filter (fun _ => true) = l := by
    induction l with
    | nil => rfl
    | cons x xs ih => simp [ih]
  simp only [List.countP_eq_length_filter, trivialFilter] at part
  have total : (columns b).length = 32 := by cases b <;> decide
  unfold missing
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem missing_append (w a b : List Nat) :
    missing w (a++b) = missing w a + missing w b := by simp [missing,List.filter_append]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem demand (w ns : List Nat) (x : Nat) (nsOk : ns.Nodup ∧ ns.length = 6 ∧ ∀ y ∈ ns, adjacent x y)
    (degree : w.countP (adjacent x) ≤ 2) : 4 ≤ missing w ns := by
  have part := partition ns w (adjacent x)
  have all (l : List Nat) (h : ∀ y ∈ l, adjacent x y) : l.countP (adjacent x) = l.length := by
    induction l with
    | nil => rfl
    | cons y ys ih =>
      simp [h y (by simp),ih (fun z hz => h z (by simp [hz]))]
  have sub := subsetCount ns w (adjacent x) nsOk.1
  rw [all ns nsOk.2.2,all _ (fun y hy => nsOk.2.2 y (List.mem_filter.mp hy).1),
    all _ (fun y hy => nsOk.2.2 y (List.mem_filter.mp hy).1)] at part
  rw [all _ (fun y hy => nsOk.2.2 y (List.mem_filter.mp hy).1)] at sub
  unfold missing; omega

-- A reusable local statement. The two lists of six distinct neighbors
-- certify the decomposition directly, without choosing a cube isometry.
def neighborhood (x : Nat) (ns : List Nat) : Prop :=
  ns.Nodup ∧ ns.length = 6 ∧ ∀ y ∈ ns, adjacent x y
instance (x ns) : Decidable (neighborhood x ns) := by unfold neighborhood; infer_instance

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem exclusive_demand (w : List Nat) (x y : Nat) (shared left right : List Nat)
    (nx : neighborhood x (shared ++ left)) (ny : neighborhood y (shared ++ right))
    (dx : w.countP (adjacent x) ≤ 2) (dy : w.countP (adjacent y) ≤ 2) :
    4 - missing w shared ≤ missing w left ∧
    4 - missing w shared ≤ missing w right := by
  have a := demand w _ x nx dx
  have c := demand w _ y ny dy
  rw [missing_append] at a c
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pair_geometry (b : Bool) :
    odd6 (fstPort b) = odd6 (sndPort b) ∧
    (List.range 6).countP (fstPort b ^^^ sndPort b).testBit = 2 ∧
    (common b).length = 2 ∧ (exclL b).length = 4 ∧ (exclR b).length = 4 ∧
    (region b).Nodup ∧
    neighborhood (fstPort b) (common b ++ exclL b) ∧
    neighborhood (sndPort b) (common b ++ exclR b) := by
  cases b <;> decide

structure PoolCut (w : List Nat) (b : Bool) : Prop where
  eight : missing w (columns b) = 8
  left : 4 - missing w (common b) ≤ missing w (exclL b)
  right : 4 - missing w (common b) ≤ missing w (exclR b)
  outer : missing w (outside b) ≤ missing w (common b)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem geometry (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w)
    (degree : ∀ p ∈ [0,62,14,48], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
  have eight := balanceBoth w bounds nd size pairs b
  obtain ⟨_,_,_,_,_,_,nx,ny⟩ := pair_geometry b
  obtain ⟨dl,dr⟩ := exclusive_demand w _ _ _ _ _ nx ny
    (degree _ (by cases b <;> decide)) (degree _ (by cases b <;> decide))
  have sub : region b ++ outside b ⊆ columns b := by cases b <;> decide
  have nod : (region b ++ outside b).Nodup := by cases b <;> decide
  have bound : missing w (region b ++ outside b) ≤ missing w (columns b) := by
    apply List.Nodup.length_le_of_subset (nod.sublist List.filter_sublist)
    intro x hx
    obtain ⟨m,u⟩ := List.mem_filter.mp hx
    exact List.mem_filter.mpr ⟨sub m,u⟩
  simp only [region,missing_append] at bound
  exact ⟨eight,dl,dr,by omega⟩
end Q7.Orbit033355
namespace Q7.Orbit033355
abbrev Path := Fin 52 → Bool × Fin 64
abbrev pack (x : Fin 64) := x.val
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pack_lt (x : Fin 64) : pack x < 64 := x.isLt
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pack_injective : Function.Injective pack := fun _ _ e => Fin.ext e
abbrev col (p : Path) (i : Fin 52) := pack (p i).2
abbrev Good (p : Path) := Function.Injective p ∧ ∀ i j,
  ((p i).1=(p j).1 ∧ adjacent (col p i) (col p j)) ∨ ((p i).1≠(p j).1 ∧ (p i).2=(p j).2) ↔
  i.val+1=j.val ∨ j.val+1=i.val
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem adj_pack (x y : Fin 64) : adjacent (pack x) (pack y) ↔ adjacent (pack x) (pack y) := Iff.rfl
def Ports (p : Path) (a b c d e : Nat) (len : a+b+c+d+e=47) :=
  [col p ⟨a,by omega⟩,col p ⟨a+1+b+1,by omega⟩,
   col p ⟨a+1+b+1+c,by omega⟩,col p ⟨a+1+b+1+c+1+d+1,by omega⟩]

def side (p : Path) (k l m n : Nat) (i : Nat) :=
  if i ≤ k ∨ (l < i ∧ i ≤ m) ∨ n < i then (p 0).1 else !(p 0).1


def Shape (p : Path) (a b c d e : Nat) :=
    ∀ i, (p i).1 = side p a (a+b+1) (a+b+c+2) (a+b+c+d+3) i.val
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem sides (p : Path) (a b c d e : Nat) (_ : a+b+c+d+e=47) (sh : Shape p a b c d e) :
    ∀ i, (p i).1 = side p a (a+b+1) (a+b+c+2) (a+b+c+d+3) i.val := sh
structure Cuts where
  k : Nat
  l : Nat
  m : Nat
  n : Nat
  kl : k+1 < l
  lm : l+1 < m
  mn : m+1 < n
  hi : n < 51

def Cuts.cross (t : Cuts) (i : Nat) := i=t.k ∨ i=t.l ∨ i=t.m ∨ i=t.n
def Cuts.rank (t : Cuts) (i : Nat) :=
  if i ≤ t.k then i else if i ≤ t.l then i-1 else if i ≤ t.m then i-2 else if i ≤ t.n then i-3 else i-4

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem step (t : Cuts) (p : Path) (ord : Good p)
    (sh : ∀ i, (p i).1 = side p t.k t.l t.m t.n i.val)
    (i j : Fin 52) (ij : i.val+1=j.val) :
    (t.cross i.val ∧ t.rank i.val = t.rank j.val ∧ col p i = col p j ∧ (p i).1 ≠ (p j).1) ∨
    (¬t.cross i.val ∧ t.rank i.val + 1 = t.rank j.val ∧ adjacent (col p i) (col p j)) := by
  have a := t.kl
  have b := t.lm
  have c := t.mn
  have dh : (p i).1 ≠ (p j).1 ↔ t.cross i.val := by
    rw [sh,sh]
    unfold side Cuts.cross
    split <;> split <;> simp <;> omega
  rcases (ord.2 i j).mpr (Or.inl ij) with h | h
  · have nc := mt dh.mpr (fun z => z h.1)
    refine Or.inr ⟨nc,?_,(adj_pack _ _).mpr h.2⟩
    unfold Cuts.cross at nc
    unfold Cuts.rank
    repeat' first | omega | split
  · have cr := dh.mp h.1
    refine Or.inl ⟨cr,?_,congrArg pack h.2,h.1⟩
    unfold Cuts.cross at cr
    unfold Cuts.rank
    repeat' first | omega | split

def Cuts.pick (t : Cuts) (i : Fin 48) : Fin 52 :=
  ⟨if i.val ≤ t.k then i.val else if i.val+1 ≤ t.l then i.val+1 else
    if i.val+2 ≤ t.m then i.val+2 else if i.val+3 ≤ t.n then i.val+3 else i.val+4,
    by repeat' first | omega | split⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Cuts.right (t : Cuts) (i : Fin 48) : t.rank (t.pick i) = i.val := by
  unfold pick rank
  simp only
  repeat' first | omega | split

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Cuts.bound (t : Cuts) (i : Fin 52) : t.rank i.val < 48 := by
  have := t.kl; have := t.lm; have := t.mn; have := t.hi
  unfold rank
  repeat' first | omega | split

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Cuts.fiber (t : Cuts) (i j : Fin 52) (le : i.val < j.val) :
    t.rank i.val = t.rank j.val → i.val+1=j.val := by
  have := t.kl; have := t.lm; have := t.mn
  unfold rank
  repeat' first | omega | split | intro

structure Trace (t : Cuts) (p : Path) : Prop where
  ord : Good p
  sh : ∀ i, (p i).1 = side p t.k t.l t.m t.n i.val

variable {t : Cuts} {p : Path}
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.same (h : Trace t p) (i j : Fin 52) :
    col p i = col p j ↔ t.rank i.val = t.rank j.val := by
  have f : ∀ u v : Fin 52, u.val + 1 = v.val →
      (col p u = col p v ↔ t.rank u.val = t.rank v.val) := by
    intro u v uv
    rcases step t p h.ord h.sh u v uv with a|a
    · exact iff_of_true a.2.2.1 a.2.1
    · have ne : col p u ≠ col p v := by
        intro eq
        have ad := a.2.2
        rw [eq, adjacent,Nat.xor_self] at ad
        contradiction
      exact iff_of_false ne (by have := a.2.1; omega)
  constructor
  · intro eq
    by_cases s : (p i).1 = (p j).1
    · rw [h.ord.1 (Prod.ext s (pack_injective eq))]
    rcases (h.ord.2 i j).mp (Or.inr ⟨s,pack_injective eq⟩) with a|a
    · exact (f i j a).mp eq
    · exact ((f j i a).mp eq.symm).symm
  · intro e
    by_cases l : i.val < j.val
    · exact (f i j (t.fiber i j l e)).mpr e
    by_cases g : j.val < i.val
    · exact ((f j i (t.fiber j i g e.symm)).mpr e.symm).symm
    rw [show i=j from Fin.ext (by omega)]

def walk (t : Cuts) (p : Path) := List.ofFn fun i : Fin 48 => col p (t.pick i)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.mem (h : Trace t p) (x : Nat) : x ∈ walk t p ↔ ∃ i, col p i = x := by
  rw [walk,List.mem_ofFn]
  constructor
  · rintro ⟨i,rfl⟩; exact ⟨_,rfl⟩
  · rintro ⟨i,rfl⟩
    exact ⟨⟨_,t.bound i⟩,(h.same _ _).mpr (t.right _)⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.nd (h : Trace t p) : (walk t p).Nodup := by
  apply List.pairwise_iff_getElem.mpr
  intro i j hi hj lt eq
  simp only [walk,List.getElem_ofFn] at eq
  have e := (h.same _ _).mp eq
  rw [t.right,t.right] at e
  exact Nat.ne_of_lt lt e

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem paired_fn {n : Nat} (f : Fin n → Nat) (even : n%2 = 0)
    (adj : ∀ i j, i.val+1=j.val → adjacent (f i) (f j)) : paired (List.ofFn f) := by
  match n with
  | 0 => simp [paired]
  | 1 => omega
  | n+2 =>
    rw [List.ofFn_succ,List.ofFn_succ,paired]
    exact ⟨adj 0 (Fin.succ 0) rfl,paired_fn _ (by omega) (fun i j e =>
      adj i.succ.succ j.succ.succ (by simp; omega))⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.pairs (h : Trace t p) : paired (walk t p) := by
  apply paired_fn _ (by decide)
  intro i j ij
  have r := t.right j
  have pos : 0 < (t.pick j).val := by
    apply Classical.byContradiction; intro e
    rw [show (t.pick j).val=0 by omega] at r
    simp [Cuts.rank] at r
    omega
  let v : Fin 52 := ⟨(t.pick j).val - 1,by omega⟩
  have ev : v.val+1=(t.pick j).val := by simp [v]; omega
  rcases step t p h.ord h.sh v (t.pick j) ev with a|a
  · have ne : (t.pick j).val ≠ 0 := by omega
    have pick_first : ∀ u : Fin 52, t.rank u.val = j.val → (t.pick j).val ≤ u.val := by
      intro u
      unfold Cuts.rank Cuts.pick
      simp only
      repeat' first | omega | split | intro
    have := pick_first v (a.2.1.trans r)
    omega
  · have eq := (h.same v (t.pick i)).mpr (by rw [t.right]; have := a.2.1; omega)
    rw [← eq]
    exact a.2.2

def Double (p : Path) (x : Nat) := ∃ i j : Fin 52, i.val+1=j.val ∧
  col p i = x ∧ col p j = x ∧ (p i).1 ≠ (p j).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.doubled (h : Trace t p) (i : Fin 52) (cr : t.cross i.val) : Double p (col p i) := by
  have b : i.val < 51 := by
    have := t.kl; have := t.lm; have := t.mn; have := t.hi
    unfold Cuts.cross at cr
    omega
  let j : Fin 52 := ⟨i.val+1,by omega⟩
  rcases step t p h.ord h.sh i j rfl with a|a
  · exact ⟨i,j,rfl,rfl,a.2.2.1.symm,a.2.2.2⟩
  · exact (a.1 cr).elim

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.degree (h : Trace t p) (x : Nat) (dbl : Double p x) :
    (walk t p).countP (adjacent x) ≤ 2 := by
  obtain ⟨i,j,ij,ci,cj,ne⟩ := dbl
  let l : Fin 52 := ⟨i.val-1,by omega⟩
  let r : Fin 52 := ⟨(j.val+1)%52,by omega⟩
  rw [List.countP_eq_length_filter]
  suffices sub : (walk t p).filter (adjacent x) ⊆ [col p l,col p r] from
    (h.nd.sublist List.filter_sublist).length_le_of_subset sub
  intro y mem
  obtain ⟨m,a⟩ := List.mem_filter.mp mem
  obtain ⟨v,rfl⟩ := (h.mem y).mp m
  have sep : col p v ≠ x := by
    intro eq
    rw [eq,adjacent,Nat.xor_self] at a
    contradiction
  have vi : v ≠ i := fun e => sep (e ▸ ci)
  have vj : v ≠ j := fun e => sep (e ▸ cj)
  have close : ∀ u, col p u = x → (p u).1 = (p v).1 →
      u.val+1=v.val ∨ v.val+1=u.val := by
    intro u c s
    rw [← c] at a
    exact (h.ord.2 u v).mp (Or.inl ⟨s,(adj_pack _ _).mp a⟩)
  by_cases si : (p i).1 = (p v).1
  · have := close i ci si
    have eq : v = l := Fin.ext (by simp [l]; omega)
    exact List.mem_cons.mpr (Or.inl (congrArg (col p) eq))
  · have sj : (p j).1 = (p v).1 := by
      cases e : (p i).1 <;> cases f : (p j).1 <;> cases g : (p v).1 <;> simp_all
    have := close j cj sj
    have eq : v = r := Fin.ext (by simp [r,Nat.mod_eq_of_lt (show j.val+1<52 by omega)]; omega)
    simp [eq]

def cutsOf (a b c d e : Nat) (len : a+b+c+d+e=47) (hb : 2≤b) (hc : 2≤c) (hd : 2≤d) :
    Cuts := ⟨a,a+b+1,a+b+c+2,a+b+c+d+3,by omega,by omega,by omega,by omega⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem port_double {a b c d e : Nat} {len : a+b+c+d+e=47} {hb : 2≤b} {hc : 2≤c} {hd : 2≤d}
    (h : Trace (cutsOf a b c d e len hb hc hd) p) (x : Nat)
    (hx : x ∈ Ports p a b c d e len) : Double p x := by
  simp only [Ports,List.mem_cons,List.not_mem_nil,or_false] at hx
  have after : ∀ i : Fin 52, i.val = a+1+b+1 ∨ i.val = a+1+b+1+c+1+d+1 → Double p (col p i) := by
    intro i e1
    let j : Fin 52 := ⟨i.val-1,by omega⟩
    have cr : (cutsOf a b c d e len hb hc hd).cross j.val := by
      simp only [Cuts.cross,cutsOf,j]
      rcases e1 with e1|e1
      · right; left; omega
      · right; right; right; omega
    rcases step _ _ h.ord h.sh j i (by simp [j]; omega) with g|g
    · rw [← g.2.2.1]; exact h.doubled j cr
    · exact (g.1 cr).elim
  rcases hx with rfl|rfl|rfl|rfl
  · exact h.doubled _ (Or.inl rfl)
  · exact after _ (Or.inl rfl)
  · apply h.doubled; right; right; left; simp [cutsOf]; omega
  · exact after _ (Or.inr rfl)

end Q7.Orbit033355
namespace Cert033355
def Valid (f : Nat → Bool) (c : Nat) : Prop :=
  ∃ k, c.testBit k ∧ f (k / 2) = (k % 2 == 0)

def pos (i : Nat) := 2^(2*i)
def neg (i : Nat) := 2^(2*i+1)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem resolve (f : Nat → Bool) (a b i : Nat) (u : Valid f a) (v : Valid f b) :
    Valid f ((a ^^^ pos i) ||| (b ^^^ neg i)) := by
  obtain ⟨x,hx,ex⟩ := u
  obtain ⟨y,hy,ey⟩ := v
  by_cases h : 2*i=x
  · by_cases g : 2*i+1=y
    · subst x y
      rw [show 2*i/2=i by omega,show 2*i%2=0 by omega] at ex
      rw [show (2*i+1)/2=i by omega,show (2*i+1)%2=1 by omega] at ey
      simp_all
    · exact ⟨y,by simp [Nat.testBit_or,Nat.testBit_xor,neg,g,hy],ey⟩
  · exact ⟨x,by simp [Nat.testBit_or,Nat.testBit_xor,pos,h,hx],ex⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem empty (f : Nat → Bool) (h : Valid f 0) : False := by
  obtain ⟨k,hk,_⟩ := h
  simp at hk
end Cert033355
namespace Cert033355
open Q7.Orbit033355
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,62,14,48]
def pin (x : Nat) := ports.contains x
def goodNs (x : Nat) (ns : List Nat) : Prop :=
  ns.Nodup ∧ ∀ y ∈ ns, adjacent x y = true
instance (x ns) : Decidable (goodNs x ns) := by unfold goodNs; infer_instance

def present (f : Assignment) (x : Nat) := f (slot x 0) = true ∨ f (slot x 1) = true

structure Model (f : Assignment) : Prop where
  port : ∀ x s, x ∈ ports → s < 2 → f (slot x s) = true
  sep : ∀ x, x < 64 → x ∉ ports → f (slot x 0) = true → f (slot x 1) = true → False
  upper : ∀ x s ns, x < 64 → s < 2 → goodNs x ns →
    ns.length = (if pin x then 2 else 3) → f (slot x s) = true →
    (∀ y ∈ ns, f (slot y s) = true) → False
  lower : ∀ x s ns, x < 64 → s < 2 → goodNs x ns →
    ns.length = (if pin x then 6 else 5) → f (slot x s) = true →
    (s = 0 ∧ f (endpoint x) = true) ∨ ∃ y ∈ ns, f (slot y s) = true
  bit : ∀ x i, x < 64 → i < 6 → f (endpoint x) = true → f (digit x i) = true
  conflict : ∀ k, k < 12 → f (193+2*k) = true → f (194+2*k) = true → False
  limit : ∀ b xs cs, xs.Nodup → cs.Nodup → xs ⊆ outside b → cs ⊆ common b →
    xs.length + cs.length = 3 → (∀ y ∈ cs, present f y) → ∃ x ∈ xs, present f x

def lits (g : Nat → Nat) : List Nat → Nat
  | [] => 0
  | x::xs => g x ||| lits g xs

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem left {f : Assignment} {a b} (h : Valid f a) : Valid f (a ||| b) := by
  obtain ⟨k,t,e⟩ := h
  exact ⟨k,by simp [Nat.testBit_or,t],e⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem right {f : Assignment} {a b} (h : Valid f b) : Valid f (a ||| b) := by
  rw [Nat.or_comm]; exact left h
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem posOk {f : Assignment} {i} (h : f i = true) : Valid f (pos i) :=
  ⟨2*i,by simp [pos],by rw [show 2*i/2=i by omega,show 2*i%2=0 by omega];exact h⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem negOk {f : Assignment} {i} (h : f i ≠ true) : Valid f (neg i) :=
  ⟨2*i+1,by simp [neg],by rw [show (2*i+1)/2=i by omega,show (2*i+1)%2=1 by omega];exact Bool.eq_false_iff.mpr h⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem anyOk {f : Assignment} {g xs x} (mem : x ∈ xs) (h : Valid f (g x)) : Valid f (lits g xs) := by
  induction xs with
  | nil => contradiction
  | cons y ys ih =>
    rw [lits]
    rcases List.mem_cons.mp mem with rfl|m
    · exact left h
    · exact right (ih m)

namespace Model
variable {f : Assignment} (m : Model f)
include m
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pinC (x s : Nat) (h : x ∈ ports ∧ s < 2) : Valid f (pos (slot x s)) :=
  posOk (m.port x s h.1 h.2)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem sepC (x : Nat) (h : x < 64 ∧ x ∉ ports) : Valid f (neg (slot x 0) ||| neg (slot x 1)) := by
  by_cases a : f (slot x 0)
  · exact right (negOk (m.sep x h.1 h.2 a))
  exact left (negOk a)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem upC (x s : Nat) (ns : List Nat)
    (h : x < 64 ∧ s < 2 ∧ goodNs x ns ∧ ns.length = (if pin x then 2 else 3)) :
    Valid f (neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) := by
  by_cases a : f (slot x s)
  · apply right
    apply Classical.byContradiction
    intro no
    apply m.upper x s ns h.1 h.2.1 h.2.2.1 h.2.2.2 a
    intro y hy
    exact Classical.byContradiction (fun ne => no (anyOk (g:=fun z => neg (slot z s)) hy (negOk ne)))
  exact left (negOk a)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem lowC (x s : Nat) (ns : List Nat)
    (h : x < 64 ∧ s < 2 ∧ goodNs x ns ∧ ns.length = (if pin x then 6 else 5)) :
    Valid f (neg (slot x s) ||| (if s = 0 then pos (endpoint x) else 0) |||
      lits (fun y => pos (slot y s)) ns) := by
  by_cases a : f (slot x s)
  · rcases m.lower x s ns h.1 h.2.1 h.2.2.1 h.2.2.2 a with ⟨rfl,b⟩|⟨y,hy,b⟩
    · exact left (right (posOk b))
    · exact right (anyOk (g:=fun z => pos (slot z s)) hy (posOk b))
  exact left (left (negOk a))
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem bitC (x i : Nat) (h : x < 64 ∧ i < 6) : Valid f (neg (endpoint x) ||| pos (digit x i)) := by
  by_cases a : f (endpoint x)
  · exact right (posOk (m.bit x i h.1 h.2 a))
  exact left (negOk a)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem conC (k : Nat) (h : k < 12) : Valid f (neg (193+2*k) ||| neg (194+2*k)) := by
  by_cases a : f (193+2*k)
  · exact right (negOk (m.conflict k h a))
  exact left (negOk a)
def both (x : Nat) := pos (slot x 0) ||| pos (slot x 1)
def regionList (b : Bool) : List Nat :=
  if b then [7,11,13,19,21,22,25,26,28,31,35,37,38,41,42,44,47,55,59,61]
  else [3,5,9,17,18,20,23,24,27,29,33,34,36,39,40,43,45,51,53,57]
def which (s t x : Nat) := if x = 16 ∨ x = 30 then s else t
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem poolC (b : Bool) (xs cs : List Nat) (s t : Nat)
    (h : xs.Nodup ∧ cs.Nodup ∧ xs ⊆ regionList b ∧ cs ⊆ common b ∧
      xs.length + cs.length = 3 ∧ s<2 ∧ t<2) :
    Valid f (lits both xs ||| lits (fun y => neg (slot y (which s t y))) cs) := by
  obtain ⟨nx,nc,xo,cc,len,hs,ht⟩ := h
  have sub : regionList b ⊆ outside b := by cases b <;> decide
  by_cases a : ∀ y ∈ cs, f (slot y (which s t y)) = true
  · have pc : ∀ y ∈ cs, present f y := by
      intro y hy
      have e := a y hy
      have dy : which s t y < 2 := by unfold which; split <;> assumption
      rcases (show which s t y = 0 ∨ which s t y = 1 by omega) with g|g
      · rw [g] at e; exact Or.inl e
      · rw [g] at e; exact Or.inr e
    obtain ⟨x,hx,p⟩ := m.limit b xs cs nx nc (fun _ h => sub (xo h)) cc len pc
    apply left
    apply anyOk hx
    exact p.elim (fun u => left (posOk u)) (fun u => right (posOk u))
  · apply right
    apply Classical.byContradiction
    intro no
    apply a
    intro y hy
    exact Classical.byContradiction (fun ne =>
      no (anyOk (g:=fun z => neg (slot z (which s t z))) hy (negOk ne)))
end Model
end Cert033355
namespace Q7.Orbit033355
open Cert033355
def layer (p : Path) (i : Fin 52) : Nat := if (p i).1 = (p 0).1 then 0 else 1
def Seen (p : Path) (x s : Nat) := ∃ i, col p i = x ∧ layer p i = s
def EndAt (p : Path) (x : Nat) := col p 0 = x ∨ col p 51 = x

structure Physical (t : Cuts) (p : Path) : Prop extends Trace t p where
  dbl : ∀ x ∈ ports, Double p x
  only : ∀ i : Fin 52, t.cross i.val → col p i ∈ ports

variable {p : Path} {t : Cuts}

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem physical {a b c d e : Nat} (len : a+b+c+d+e=47) (ord : Good p) (sh : Shape p a b c d e)
    (hb : 2≤b) (hc : 2≤c) (hd : 2≤d) (portsEq : Ports p a b c d e len = ports) :
    Physical (cutsOf a b c d e len hb hc hd) p := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h, fun x hx => port_double h x (portsEq.symm ▸ hx), ?_⟩
  intro i cr
  have hit : ∀ j : Fin 52, i.val+1=j.val → col p i = col p j := by
    intro j e1
    rcases step _ _ ord h.sh i j e1 with g|g
    · exact g.2.2.1
    · exact (g.1 cr).elim
  rw [←portsEq]
  simp only [Ports,List.mem_cons,List.not_mem_nil,or_false]
  simp only [Cuts.cross,cutsOf] at cr
  rcases cr with f|f|f|f
  · left; exact congrArg (col p) (Fin.ext f)
  · right; left; apply hit; simp; omega
  · right; right; left; apply congrArg (col p); apply Fin.ext; simp; omega
  · right; right; right; apply hit; simp; omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem layer_eq (p : Path) (i j : Fin 52) : layer p i = layer p j ↔ (p i).1 = (p j).1 := by
  unfold layer
  cases (p i).1 <;> cases (p j).1 <;> cases (p 0).1 <;> decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem layer_lt (p : Path) (i : Fin 52) : layer p i < 2 := by unfold layer; split <;> decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem col_lt (p : Path) (i : Fin 52) : col p i < 64 := pack_lt (p i).2

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.endLayer (h : Physical t p) : layer p 51 = 0 := by
  have e := h.sh 51
  rw [side,if_pos (by right; right; exact t.hi)] at e
  exact if_pos e

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.both (h : Physical t p) (x s : Nat) (hx : x ∈ ports) (hs : s < 2) :
    Seen p x s := by
  obtain ⟨i,j,_,a,b,c⟩ := h.dbl x hx
  have ne := mt (layer_eq p i j).mp c
  have := layer_lt p i
  have := layer_lt p j
  by_cases g : layer p i = s
  · exact ⟨i,a,g⟩
  exact ⟨j,b,by omega⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.sameCol (h : Physical t p) (i j : Fin 52) (eq : col p i = col p j) (ne : i ≠ j) :
    col p i ∈ ports := by
  have dif : (p i).1 ≠ (p j).1 := fun e => ne (h.ord.1 (Prod.ext e (pack_injective eq)))
  have cross : ∀ u v : Fin 52, u.val+1=v.val → col p u = col p v → col p u ∈ ports := by
    intro u v uv e
    rcases step _ _ h.ord h.sh u v uv with g|g
    · exact h.only u g.1
    · have := (h.toTrace.same u v).mp e
      have := g.2.1
      omega
  rcases (h.ord.2 i j).mp (Or.inr ⟨dif,pack_injective eq⟩) with a|a
  · exact cross i j a eq
  · rw [eq]; exact cross j i a eq.symm

def color (p : Path) (i : Fin 52) : Bool := odd6 (col p i) != (p i).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem flipSix (x y : Nat) (hx : x < 64) (a : adjacent x y) :
    odd6 x != odd6 y := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => odd6 i.val != odd6 (i.val ^^^ k)) = true := by decide
  have t := List.all_eq_true.mp (all ⟨x,hx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp only [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] at t
  exact t

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.opp (h : Physical t p) : odd6 (col p 0) ≠ odd6 (col p 51) := by
  have flip : ∀ i j : Fin 52, i.val+1=j.val → color p j = !(color p i) := by
    intro i j ij
    unfold color
    rcases (h.ord.2 i j).mpr (Or.inl ij) with ⟨s,a⟩|⟨s,a⟩
    · have e := flipSix _ _ (col_lt p i) ((adj_pack _ _).mpr a)
      rw [s]
      revert e
      change (odd6 (col p i) != odd6 (col p j)) = true → _
      cases odd6 (col p i) <;> cases odd6 (col p j) <;> cases (p j).1 <;> decide
    · rw [show col p i = col p j from congrArg pack a,Bool.eq_not_of_ne s]
      cases odd6 (col p j) <;> cases (p j).1 <;> decide
  have parity : ∀ n (hn : n < 52), color p ⟨n,hn⟩ =
      if n%2=0 then color p 0 else !(color p 0) := by
    intro n
    induction n with
    | zero => intro; rfl
    | succ n ih =>
      intro hn
      rw [flip ⟨n,by omega⟩ ⟨n+1,hn⟩ rfl,ih]
      split <;> split <;> first | omega | simp
  have e : color p 51 = !(color p 0) := parity 51 (by decide)
  have s : (p 51).1 = (p 0).1 := (layer_eq p 51 0).mp (by rw [h.endLayer];simp [layer])
  intro eq
  unfold color at e
  rw [eq,s] at e
  exact (Bool.not_eq_self _).mp e.symm

open scoped Classical
noncomputable def assign (p : Path) (n : Nat) : Bool := by
  classical
  exact decide (if n ≤ 128 then Seen p ((n-1)%64) ((n-1)/64)
                else if n ≤ 192 then EndAt p (n-129)
                else ∃ x i, EndAt p x ∧ i < 6 ∧ digit x i = n)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem cell {x s : Nat} (hx : x < 64) (hs : s < 2) :
    assign p (slot x s) = true ↔ Seen p x s := by
  unfold assign slot
  rw [decide_eq_true_eq,if_pos (by omega),show (1+x+64*s-1)%64 = x by omega,
    show (1+x+64*s-1)/64 = s by omega]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem atEnd {x : Nat} (hx : x < 64) : assign p (endpoint x) = true ↔ EndAt p x := by
  unfold assign endpoint
  rw [decide_eq_true_eq,if_neg (by omega),if_pos (by omega),show 129+x-129=x by omega]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem bits {x i : Nat} (hx : x < 64) (hi : i < 6) (a : assign p (endpoint x) = true) :
    assign p (digit x i) = true := by
  have lo : 192 < digit x i := by unfold digit; omega
  unfold assign
  rw [decide_eq_true_eq,if_neg (by omega),if_neg (by omega)]
  exact ⟨x,i,(atEnd hx).mp a,hi,rfl⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.conflict (h : Physical t p) (k : Nat) (_ : k < 12)
    (a : assign p (193+2*k) = true) (b : assign p (194+2*k) = true) : False := by
  unfold assign at a b
  rw [decide_eq_true_eq,if_neg (by omega),if_neg (by omega)] at a b
  obtain ⟨x,i,ex,hi,dx⟩ := a
  obtain ⟨y,j,ey,hj,dy⟩ := b
  unfold digit at dx dy
  have eq : odd6 x = odd6 y ∧ i = j := by
    cases px : odd6 x <;> cases py : odd6 y <;>
      cases bx : x.testBit i <;> cases byy : y.testBit j <;>
      simp only [px,py,bx,byy,Bool.toNat_false,Bool.toNat_true] at dx dy <;> simp <;> omega
  have xy : x = y := by
    have neq := h.opp
    rcases ex with rfl|rfl <;> rcases ey with rfl|rfl <;> first | rfl | exact (neq eq.1).elim | exact (neq eq.1.symm).elim
  rw [xy,eq.2] at dx
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.present_iff (h : Physical t p) {x : Nat} (hx : x<64) :
    present (assign p) x ↔ x ∈ walk t p := by
  rw [present, cell hx (by decide),cell hx (by decide), h.toTrace.mem]
  constructor
  · rintro (⟨i,e,_⟩ | ⟨i,e,_⟩) <;> exact ⟨i,e⟩
  · rintro ⟨i,e⟩
    have := layer_lt p i
    by_cases a : layer p i = 0
    · exact Or.inl ⟨i,e,a⟩
    · exact Or.inr ⟨i,e,by omega⟩
end Q7.Orbit033355
namespace Q7.Orbit033355
open Cert033355
variable {p : Path} {t : Cuts}

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem adjBound {x y : Nat} (bx : x < 64) (a : adjacent x y) : y < 64 := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => decide ((i.val ^^^ k) < 64)) = true := by decide
  have g := List.all_eq_true.mp (all ⟨x,bx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp [← Nat.xor_assoc] at g
  exact g

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem sixCap {x : Nat} {ys : List Nat} (nd : ys.Nodup) (ad : ∀ y ∈ ys, adjacent x y) :
    ys.length ≤ 6 := by
  apply List.Nodup.length_le_of_subset nd (l₂:=[1,2,4,8,16,32].map (fun z => x ^^^ z))
  intro y hy
  exact List.mem_map.mpr ⟨x ^^^ y,List.contains_iff_mem.mp (ad y hy),
    by rw [← Nat.xor_assoc,Nat.xor_self,Nat.zero_xor]⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.upper (h : Physical t p) (x s : Nat) (ns : List Nat)
    (bx : x<64) (bs : s<2) (n : goodNs x ns) (sz : ns.length = if pin x then 2 else 3)
    (a : assign p (slot x s)) (all : ∀ y ∈ ns, assign p (slot y s) = true) : False := by
  obtain ⟨i,ci,li⟩ := (cell bx bs).mp a
  let l : Fin 52 := ⟨i.val-1,by omega⟩
  let r : Fin 52 := ⟨(i.val+1)%52,by omega⟩
  have close : ∀ j : Fin 52, (i.val+1=j.val ∨ j.val+1=i.val) →
      col p j ∈ [col p l,col p r] := by
    intro j e
    rcases e with e|e
    · have g : j=r := Fin.ext (by simp [r,Nat.mod_eq_of_lt (show i.val+1<52 by omega)]; omega)
      simp [g]
    · have g : j=l := Fin.ext (by simp [l]; omega)
      simp [g]
  have sub : ns ⊆ [col p l,col p r] := by
    intro y hy
    have adj := n.2 y hy
    obtain ⟨j,cj,lj⟩ := (cell (adjBound bx adj) bs).mp (all y hy)
    rw [← ci,← cj] at adj
    rw [← cj]
    exact close j ((h.ord.2 i j).mp (Or.inl ⟨(layer_eq p i j).mp (li.trans lj.symm),
      (adj_pack _ _).mp adj⟩))
  split at sz
  · rename_i hit
    have hp : x ∈ ports := List.contains_iff_mem.mp hit
    have xx : x ∉ ns := by
      intro hx
      have ad := n.2 x hx
      rw [adjacent,Nat.xor_self] at ad; contradiction
    have ox : x ∈ [col p l,col p r] := by
      obtain ⟨j,cj,lj⟩ := h.both x (1-s) hp (by omega)
      have dif : (p i).1 ≠ (p j).1 := by
        intro e
        have := (layer_eq p i j).mpr e
        omega
      rw [← cj]
      exact close j ((h.ord.2 i j).mp (Or.inr ⟨dif,pack_injective (ci.trans cj.symm)⟩))
    have b := (List.nodup_cons.mpr ⟨xx,n.1⟩).length_le_of_subset (List.cons_subset.mpr ⟨ox,sub⟩)
    simp [sz] at b
  · have b := n.1.length_le_of_subset sub
    simp [sz] at b

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.lower (h : Physical t p) (x s : Nat) (ns : List Nat)
    (bx : x<64) (bs : s<2) (n : goodNs x ns) (sz : ns.length = if pin x then 6 else 5)
    (a : assign p (slot x s)) :
    (s = 0 ∧ assign p (endpoint x) = true) ∨ ∃ y ∈ ns, assign p (slot y s) = true := by
  obtain ⟨i,ci,li⟩ := (cell bx bs).mp a
  by_cases lo : i = 0
  · subst i
    exact Or.inl ⟨by simpa [layer] using li.symm,(atEnd bx).mpr (Or.inl ci)⟩
  by_cases hi : i = 51
  · subst i
    exact Or.inl ⟨li.symm.trans h.endLayer,(atEnd bx).mpr (Or.inr ci)⟩
  right
  let l : Fin 52 := ⟨i.val-1,by omega⟩
  let r : Fin 52 := ⟨i.val+1,by omega⟩
  have le : l.val+1=i.val := by simp [l]; omega
  have re : i.val+1=r.val := rfl
  have lr : col p l ≠ col p r := by
    intro eq
    have := t.fiber l r (by omega) ((h.toTrace.same l r).mp eq)
    omega
  apply Classical.byContradiction
  intro no
  have near : ∀ j : Fin 52, i.val+1=j.val ∨ j.val+1=i.val →
      (col p j = x ∧ x ∈ ports) ∨ (adjacent x (col p j) = true ∧ col p j ∉ ns) := by
    intro j ij
    rcases (h.ord.2 i j).mpr ij with ⟨sl,adj⟩|⟨dif,eq⟩
    · right
      refine ⟨ci ▸ (adj_pack _ _).mpr adj,?_⟩
      intro mem
      exact no ⟨_,mem,(cell (col_lt p j) bs).mpr ⟨j,rfl,((layer_eq p i j).mpr sl).symm.trans li⟩⟩
    · have same : col p i = col p j := congrArg pack eq
      exact Or.inl ⟨same.symm.trans ci,ci ▸ h.sameCol i j same (by omega)⟩
  have six : ∀ y, adjacent x y → y ∉ ns → ns.length ≤ 5 := by
    intro y ad ny
    have b := sixCap (x:=x) (List.nodup_cons.mpr ⟨ny,n.1⟩) (by
      intro z hz
      rcases List.mem_cons.mp hz with rfl|m
      · exact ad
      exact n.2 _ m)
    simp at b
    omega
  have u := near l (Or.inr le)
  have v := near r (Or.inl re)
  simp only [pin,List.contains_iff_mem] at sz
  rcases u with ⟨u,hp⟩|⟨u,nu⟩ <;> rcases v with ⟨v,hq⟩|⟨v,nv⟩
  · exact lr (u.trans v.symm)
  · rw [if_pos hp] at sz; have := six _ v nv; omega
  · rw [if_pos hq] at sz; have := six _ u nu; omega
  · have nd : (col p l :: col p r :: ns).Nodup :=
      List.nodup_cons.mpr ⟨by simp [lr,nu],List.nodup_cons.mpr ⟨nv,n.1⟩⟩
    have b := sixCap (x:=x) nd (by
      intro z hz
      simp only [List.mem_cons] at hz
      rcases hz with rfl|rfl|m
      · exact u
      · exact v
      exact n.2 _ m)
    simp at b
    split at sz <;> omega
end Q7.Orbit033355
namespace Q7.Orbit033355
open Cert033355
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 62 14 48 = [0,3,3,3,5,5] := by decide

-- A pair of ports has a two-column intersection. If k of these are occupied,
-- at most 2-k columns can be missing outside the two neighborhoods.
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.limit (h : Physical t p) (cut : ∀ b, PoolCut (walk t p) b)
    (b : Bool) (xs cs : List Nat) (nx : xs.Nodup) (nc : cs.Nodup)
    (xo : xs ⊆ outside b) (cc : cs ⊆ common b)
    (len : xs.length + cs.length = 3) (pc : ∀ y ∈ cs, present (assign p) y) :
    ∃ x ∈ xs, present (assign p) x := by
  apply Classical.byContradiction
  intro no
  let w := walk t p
  have xm : xs.length ≤ missing w (outside b) := by
    apply nx.length_le_of_subset
    intro x hx
    have o := xo hx
    have bx := List.mem_range.mp (List.mem_filter.mp (List.mem_filter.mp o).1).1
    have nw : x ∉ w := fun yes => no ⟨x,hx,(h.present_iff bx).mpr yes⟩
    exact List.mem_filter.mpr ⟨o,by simp [nw]⟩
  let vacant := (common b).filter (fun x => !w.contains x)
  have nd : (common b).Nodup := by cases b <;> decide
  have both : (cs ++ vacant).Nodup := by
    refine List.nodup_append.mpr ⟨nc,nd.sublist List.filter_sublist,?_⟩
    intro x hx y hy e
    subst y
    have bx : x<64 := List.mem_range.mp ((show common b ⊆ List.range 64 by cases b <;> decide) (cc hx))
    have mem : x ∈ w := (h.present_iff bx).mp (pc x hx)
    have miss := (List.mem_filter.mp hy).2
    simp [mem] at miss
  have sub : cs ++ vacant ⊆ common b := by
    intro x hx
    exact (List.mem_append.mp hx).elim (fun u => cc u) (fun u => (List.mem_filter.mp u).1)
  have sum := both.length_le_of_subset sub
  rw [List.length_append,show (common b).length = 2 by cases b <;> decide] at sum
  change cs.length + missing w (common b) ≤ 2 at sum
  have bound : missing w (outside b) ≤ missing w (common b) := (cut b).outer
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.model (h : Physical t p) (cut : ∀ b, PoolCut (walk t p) b) :
    Model (assign p) := by
  refine ⟨?_,?_,h.upper,h.lower,fun _ _ => bits,h.conflict,h.limit cut⟩
  · intro x s hx hs
    have bx : x<64 := by
      simp [ports] at hx;omega
    exact (cell bx hs).mpr (h.both x s hx hs)
  · intro x bx out a b
    obtain ⟨i,ci,li⟩ := (cell bx (by decide)).mp a
    obtain ⟨j,cj,lj⟩ := (cell bx (by decide)).mp b
    apply out
    rw [← ci]
    exact h.sameCol i j (ci.trans cj.symm) (by intro e; subst j;omega)
end Q7.Orbit033355
namespace Q7.Orbit033355
open Cert033355
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem physicalSet {p : Path} {a b c d e : Nat} (len : a+b+c+d+e=47) (ord : Good p) (sh : Shape p a b c d e)
    (hb : 2≤b) (hc : 2≤c) (hd : 2≤d) (portsEq : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ ports) :
    Physical (cutsOf a b c d e len hb hc hd) p := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h, fun x hx => port_double h x ((portsEq x).mpr hx), ?_⟩
  intro i cr
  have hit : ∀ j : Fin 52, i.val+1=j.val → col p i = col p j := by
    intro j e1
    rcases step _ _ ord h.sh i j e1 with g|g
    · exact g.2.2.1
    · exact (g.1 cr).elim
  apply (portsEq _).mp
  simp only [Ports,List.mem_cons,List.not_mem_nil,or_false]
  simp only [Cuts.cross,cutsOf] at cr
  rcases cr with f|f|f|f
  · left; exact congrArg (col p) (Fin.ext f)
  · right; left; apply hit; simp; omega
  · right; right; left; apply congrArg (col p); apply Fin.ext; simp; omega
  · right; right; right; apply hit; simp; omega


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem bridgeSet (p : Path) (a b c d e : Nat) (len : a+b+c+d+e=47)
    (ord : Good p) (sh : Shape p a b c d e) (hb : 2≤b) (hc : 2≤c) (hd : 2≤d)
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,62,14,48]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit033355
open Q7.Orbit033355 Cert033355



namespace ReplayFast

def Sat (f : Nat → Bool) (m : Nat) : Prop :=
  ∃ i, m.testBit i = true ∧ f (i / 2) = (i % 2 == 0)

def merge (x y k : Nat) : Nat :=
  (x ^^^ (2 ^ (2 * k))) ||| (y ^^^ (2 ^ (2 * k + 1)))

theorem merge_sound {f : Nat → Bool} {x y : Nat} (a : Sat f x) (b : Sat f y) (k : Nat) :
    Sat f (merge x y k) := by
  obtain ⟨i, h, e⟩ := a
  obtain ⟨j, g, d⟩ := b
  by_cases u : 2 * k = i
  · by_cases v : 2 * k + 1 = j
    · subst i j
      have e' : f k = true := by simpa [Nat.mul_div_cancel_left _ (by decide : 0 < 2)] using e
      have d' : f k = false := by
        have h1 : (2 * k + 1) / 2 = k := by omega
        have h2 : (2 * k + 1) % 2 = 1 := by omega
        rw [h1, h2] at d
        exact d
      rw [e'] at d'; cases d'
    · refine ⟨j, ?_, d⟩
      simp [merge, Nat.testBit_or, Nat.testBit_xor, Nat.testBit_two_pow, v, g]
  · refine ⟨i, ?_, e⟩
    simp [merge, Nat.testBit_or, Nat.testBit_xor, Nat.testBit_two_pow, u, h]

theorem or_sound {f : Nat → Bool} {x y : Nat} (a : Sat f x) : Sat f (x ||| y) := by
  obtain ⟨i, h, e⟩ := a
  exact ⟨i, by simp [Nat.testBit_or, h], e⟩

theorem refute {f : Nat → Bool} (h : Sat f 0) : False := by
  obtain ⟨i, a, _⟩ := h
  simp at a

def evenMask (n : Nat) : Nat := (4 ^ n - 1) / 3

theorem evenMask_succ (n : Nat) : evenMask (n + 1) = 1 + 4 * evenMask n := by
  have hdiv : ∀ t, 3 ∣ (4 ^ t - 1) := by
    intro t
    induction t with
    | zero => exact ⟨0, rfl⟩
    | succ k ih =>
      obtain ⟨q, hq⟩ := ih
      have hgk : 1 ≤ 4 ^ k := Nat.one_le_pow k 4 (by decide)
      refine ⟨4 * q + 1, ?_⟩
      rw [Nat.pow_succ, Nat.mul_comm]
      omega
  unfold evenMask
  have h4 : 4 ^ (n + 1) = 4 * 4 ^ n := by rw [Nat.pow_succ, Nat.mul_comm]
  have hge : 1 ≤ 4 ^ n := Nat.one_le_pow n 4 (by decide)
  obtain ⟨q, hq⟩ := hdiv n
  omega

theorem evenMask_even (n : Nat) : ∀ k, (evenMask n).testBit k = true → k % 2 = 0 := by
  induction n with
  | zero => intro k hk; simp [evenMask] at hk
  | succ n ih =>
    intro k hk
    rw [evenMask_succ] at hk
    match k with
    | 0 => rfl
    | 1 =>
      have : (1 + 4 * evenMask n).testBit 1 = false := by
        rw [Nat.testBit_succ]
        have h1 : (1 + 4 * evenMask n) / 2 = 2 * evenMask n := by omega
        rw [h1, Nat.testBit_zero]
        have h2 : (2 * evenMask n) % 2 = 0 := by omega
        simp [h2]
      rw [this] at hk; cases hk
    | k + 2 =>
      rw [Nat.testBit_succ, Nat.testBit_succ] at hk
      have hdiv : (1 + 4 * evenMask n) / 2 / 2 = evenMask n := by omega
      rw [hdiv] at hk
      have := ih k hk
      omega

def res (mask x y : Nat) : Nat :=
  let m := (x &&& (y >>> 1)) &&& mask
  if m != 0 then
    let p := m ^^^ (m &&& (m - 1))
    (x ^^^ p) ||| (y ^^^ (p * 2))
  else
    let m2 := ((x >>> 1) &&& y) &&& mask
    if m2 != 0 then
      let p := m2 ^^^ (m2 &&& (m2 - 1))
      (y ^^^ p) ||| (x ^^^ (p * 2))
    else
      x ||| y

theorem res_sound {f : Nat → Bool} {n x y : Nat} (a : Sat f x) (b : Sat f y) :
    Sat f (res (evenMask n) x y) := by
  unfold res; dsimp only; split
  · rename_i hm
    have hm0 : ((x &&& (y >>> 1)) &&& evenMask n) ≠ 0 := by intro h; simp [h] at hm
    obtain ⟨j, hj_bit, hj_eq⟩ := lsb_pow2 _ hm0
    have hmask : (evenMask n).testBit j = true := by simp [Nat.testBit_and] at hj_bit; exact hj_bit.2
    have hev : j % 2 = 0 := evenMask_even n j hmask
    have hj2 : j = 2 * (j / 2) := by omega
    rw [hj_eq, hj2, show 2 ^ (2 * (j / 2)) * 2 = 2 ^ (2 * (j / 2) + 1) by rw [Nat.pow_succ]]
    exact merge_sound a b (j / 2)
  · split
    · rename_i hm2
      have hm0 : (((x >>> 1) &&& y) &&& evenMask n) ≠ 0 := by intro h; simp [h] at hm2
      obtain ⟨j, hj_bit, hj_eq⟩ := lsb_pow2 _ hm0
      have hmask : (evenMask n).testBit j = true := by simp [Nat.testBit_and] at hj_bit; exact hj_bit.2
      have hev : j % 2 = 0 := evenMask_even n j hmask
      have hj2 : j = 2 * (j / 2) := by omega
      rw [hj_eq, hj2, show 2 ^ (2 * (j / 2)) * 2 = 2 ^ (2 * (j / 2) + 1) by rw [Nat.pow_succ]]
      exact merge_sound b a (j / 2)
    · exact or_sound a

/-- Compact sparse clause decoder: packs 13-bit literal indices (supports up to 4,096 vars). -/
def mkLits : Nat → Nat → Nat
  | 0, _ => 0
  | n + 1, v => if v == 0 then 0 else (1 <<< (v &&& 8191)) ||| mkLits n (v >>> 13)

inductive Store4 where
  | tip : Nat → Store4
  | node : Store4 → Store4 → Store4 → Store4 → Store4

def lf (v : Nat) : Store4 := .tip (mkLits 64 v)

def get4 : Store4 → Nat → Nat
  | .tip v, _ => v
  | .node a b c d, i =>
    let r := i % 4; let q := i / 4
    if r < 2 then if r == 0 then get4 a q else get4 b q
    else if r == 2 then get4 c q else get4 d q

def put4 : Nat → Store4 → Nat → Nat → Store4
  | 0, _, _, x => .tip x
  | n + 1, .tip v, i, x =>
    let t := Store4.tip v; let r := i % 4; let q := i / 4
    if r < 2 then
      if r == 0 then .node (put4 n t q x) t t t else .node t (put4 n t q x) t t
    else
      if r == 2 then .node t t (put4 n t q x) t else .node t t t (put4 n t q x)
  | n + 1, .node a b c d, i, x =>
    let r := i % 4; let q := i / 4
    if r < 2 then
      if r == 0 then .node (put4 n a q x) b c d else .node a (put4 n b q x) c d
    else
      if r == 2 then .node a b (put4 n c q x) d else .node a b c (put4 n d q x)

def Good4 (f : Nat → Bool) (s : Store4) : Prop := ∀ i, Sat f (get4 s i)

theorem put4_sound {f : Nat → Bool} (n : Nat) {s : Store4} (h : Good4 f s) (i : Nat) {x : Nat} (hx : Sat f x) :
    Good4 f (put4 n s i x) := by
  induction n generalizing s i with
  | zero => intro _; exact hx
  | succ n ih =>
    cases s with
    | tip v =>
      have hv : Good4 f (.tip v) := h
      have t := ih hv (i / 4)
      intro k; simp only [put4]
      split <;> split <;> (rw [get4]; split <;> split <;> first | exact t (k / 4) | exact hv 0)
    | node a b c d =>
      have ha : Good4 f a := fun j => by
        have := h (4 * j); simpa [get4, show (4 * j) % 4 = 0 by omega, show (4 * j) / 4 = j by omega] using this
      have hb : Good4 f b := fun j => by
        have := h (4 * j + 1); simpa [get4, show (4 * j + 1) % 4 = 1 by omega, show (4 * j + 1) / 4 = j by omega] using this
      have hc : Good4 f c := fun j => by
        have := h (4 * j + 2); simpa [get4, show (4 * j + 2) % 4 = 2 by omega, show (4 * j + 2) / 4 = j by omega] using this
      have hd : Good4 f d := fun j => by
        have := h (4 * j + 3); simpa [get4, show (4 * j + 3) % 4 = 3 by omega, show (4 * j + 3) / 4 = j by omega] using this
      intro k; simp only [put4]
      split <;> split <;> (rw [get4]; split <;> split <;> first
        | exact ih ha (i / 4) (k / 4) | exact ih hb (i / 4) (k / 4)
        | exact ih hc (i / 4) (k / 4) | exact ih hd (i / 4) (k / 4)
        | exact ha (k / 4) | exact hb (k / 4) | exact hc (k / 4) | exact hd (k / 4))

def Claims4 (f : Nat → Bool) : Store4 → Prop
  | .tip m => Sat f m
  | .node a b c d => Claims4 f a ∧ Claims4 f b ∧ Claims4 f c ∧ Claims4 f d

theorem init4 {s : Store4} {f : Nat → Bool} (h : Claims4 f s) : Good4 f s := by
  induction s with
  | tip m => exact fun _ => h
  | node a b c d iha ihb ihc ihd =>
    obtain ⟨ha, hb, hc, hd⟩ := h; intro i; rw [get4]
    split <;> split
    · exact iha ha _
    · exact ihb hb _
    · exact ihc hc _
    · exact ihd hd _

inductive Prog where
  | w4 : Nat → Nat → Nat → Nat → Prog
  | seq : Prog → Prog → Prog

def stepTok (depth : Nat) (mask : Nat) (st : Store4 × Nat) (tok : Nat) : Store4 × Nat :=
  let tag := tok &&& 3
  let slot := tok >>> 2
  if tag == 0 then st
  else if tag == 1 then (st.1, get4 st.1 slot)
  else if tag == 2 then (st.1, res mask st.2 (get4 st.1 slot))
  else (put4 depth st.1 slot st.2, st.2)

def stepWord (depth : Nat) (mask : Nat) (st : Store4 × Nat) (w : Nat) : Store4 × Nat :=
  let st := stepTok depth mask st (w &&& 32767)
  let w := w >>> 15
  let st := stepTok depth mask st (w &&& 32767)
  let w := w >>> 15
  let st := stepTok depth mask st (w &&& 32767)
  stepTok depth mask st (w >>> 15)

def runProg (depth : Nat) (mask : Nat) : Store4 × Nat → Prog → Store4 × Nat
  | st, .w4 a b c d =>
    let st := stepWord depth mask st a
    let st := stepWord depth mask st b
    let st := stepWord depth mask st c
    stepWord depth mask st d
  | st, .seq p q => runProg depth mask (runProg depth mask st p) q

theorem stepTok_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Sat f st.2) (tok : Nat) :
    Good4 f (stepTok depth (evenMask n) st tok).1 ∧ Sat f (stepTok depth (evenMask n) st tok).2 := by
  unfold stepTok; dsimp only; split
  · exact ⟨hs, ha⟩
  · split
    · exact ⟨hs, hs _⟩
    · split
      · exact ⟨hs, res_sound ha (hs _)⟩
      · exact ⟨put4_sound depth hs _ ha, ha⟩

theorem stepWord_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Sat f st.2) (w : Nat) :
    Good4 f (stepWord depth (evenMask n) st w).1 ∧ Sat f (stepWord depth (evenMask n) st w).2 := by
  unfold stepWord; dsimp only
  have h1 := stepTok_sound depth n hs ha (w &&& 32767)
  have h2 := stepTok_sound depth n h1.1 h1.2 ((w >>> 15) &&& 32767)
  have h3 := stepTok_sound depth n h2.1 h2.2 (((w >>> 15) >>> 15) &&& 32767)
  exact stepTok_sound depth n h3.1 h3.2 (((w >>> 15) >>> 15) >>> 15)

theorem runProg_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Sat f st.2) (p : Prog) :
    Good4 f (runProg depth (evenMask n) st p).1 ∧ Sat f (runProg depth (evenMask n) st p).2 := by
  induction p generalizing st with
  | w4 a b c d =>
    unfold runProg; dsimp only
    have h1 := stepWord_sound depth n hs ha a
    have h2 := stepWord_sound depth n h1.1 h1.2 b
    have h3 := stepWord_sound depth n h2.1 h2.2 c
    exact stepWord_sound depth n h3.1 h3.2 d
  | seq p q ihp ihq =>
    unfold runProg
    have h1 := ihp hs ha
    exact ihq h1.1 h1.2

/-- Chunked splice: transfers ONLY the changed live slots between independent kernel theorems,
    resetting Lean's WHNF cache so peak RAM stays flat across arbitrary numbers of chunks! -/
def fits4 (s : Store4) : List (Nat × Nat) → Bool
  | [] => true
  | (i, v) :: t => (get4 s i == mkLits 64 v) && fits4 s t

def carry4 (depth : Nat) (s : Store4) : List (Nat × Nat) → Store4
  | [] => s
  | (i, v) :: t => put4 depth (carry4 depth s t) i (mkLits 64 v)

theorem splice4 {f : Nat → Bool} {depth n : Nat} {s : Store4} (hs : Good4 f s)
    {p : Prog} {a : List (Nat × Nat)}
    (ok : fits4 (runProg depth (evenMask n) (s, get4 s 0) p).1 a = true) :
    Good4 f (carry4 depth s a) := by
  have r := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).1
  induction a with
  | nil => exact hs
  | cons hd tl ih =>
    rcases hd with ⟨i, v⟩
    simp only [fits4, Bool.and_eq_true, beq_iff_eq] at ok
    apply put4_sound depth (ih ok.2) i
    rw [← ok.1]
    exact r i

theorem finish_prog {f : Nat → Bool} (depth n : Nat) {s : Store4} (hs : Good4 f s) (p : Prog)
    (he : (runProg depth (evenMask n) (s, get4 s 0) p).2 = 0) : False := by
  have h := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).2
  rw [he] at h
  exact refute h

theorem finish_target {f : Nat → Bool} (depth n : Nat) {s : Store4} (hs : Good4 f s) (p : Prog)
    {m : Nat} (he : (runProg depth (evenMask n) (s, get4 s 0) p).2 = m) : Sat f m := by
  have h := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).2
  rw [he] at h
  exact h


-- A source-format decoder only: returns the existing certified Prog, preserving each w4.
def packedGroup : Nat → Nat → Prog
  | 0, x =>
    let mask : Nat := 1152921504606846975
    .w4 (x &&& mask) ((x >>> 60) &&& mask)
      ((x >>> 120) &&& mask) (x >>> 180)
  | d + 1, x =>
    let n := 240 * 2 ^ d
    .seq (packedGroup d (x &&& ((1 <<< n) - 1))) (packedGroup d (x >>> n))

end ReplayFast

open ReplayFast ReplayFast.Store4
private abbrev w := ReplayFast.Prog.w4
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 524288 in
private def s28005 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3490135) (lf 155653) (lf 155653)) (node (lf 1564815) (lf 819749693805658136) (lf 1564815) (lf 1564815)) (node (lf 1053962173398212802) (lf 860285394758287372) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 16175194287) (lf 127555295051826) (lf 16175194287) (lf 16175194287))) (node (node (lf 92368641532036) (lf 1008913528579162128) (lf 92368641532036) (lf 92368641532036)) (node (lf 8633913991695749628042) (lf 136349911810076) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 12617996332616565440534) (lf 14966931530) (lf 12617996332616565440534) (lf 12617996332616565440534)) (lf 1693423836756508728)) (node (node (lf 9731956877) (lf 1008900885470511148) (lf 9731956877) (lf 9731956877)) (node (lf 135802102669463) (lf 7822257251347178405932) (lf 135802102669463) (lf 135802102669463)) (node (lf 794719) (lf 7748299118475156291592) (lf 794719) (lf 794719)) (lf 2105595)) (node (node (lf 14698127515) (lf 1008926174237950042) (lf 14698127515) (lf 14698127515)) (node (lf 8389107757) (lf 981901273039798344) (lf 8389107757) (lf 8389107757)) (node (lf 66527500755017) (lf 120956211920916) (lf 66527500755017) (lf 66527500755017)) (lf 3359007))) (node (node (node (lf 1597579) (lf 3309929) (lf 1597579) (lf 1597579)) (node (lf 15100813457) (lf 12482723864) (lf 15100813457) (lf 15100813457)) (node (lf 8781650092016033906830) (lf 860290892853379092) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16175177961) (lf 129754989428796) (lf 16175177961) (lf 16175177961))) (node (node (lf 7453250302387237781643) (lf 116561319460888) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 130303739125901) (lf 6715398561528040243240) (lf 130303739125901) (lf 130303739125901)) (node (lf 136354475983060) (lf 1004418177570586674) (lf 136354475983060) (lf 136354475983060)) (lf 2056315)) (node (node (lf 12013723795) (lf 1008906383028650038) (lf 12013723795) (lf 12013723795)) (node (lf 466969) (lf 7822347323339725979692) (lf 466969) (lf 466969)) (node (lf 876645) (lf 101164197019656) (lf 876645) (lf 876645)) (lf 8658067577)) (node (node (lf 85837127663781805736280084) (lf 1134986279256260624) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1564847) (lf 131955623329876) (lf 1564847) (lf 1564847)) (node (lf 9150666052579048063144) (lf 828755793682972708) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3359023))) (node (node (node (lf 10000343173) (lf 3449251) (lf 10000343173) (lf 10000343173)) (node (lf 57727112241189) (lf 1008922871206674456) (lf 57727112241189) (lf 57727112241189)) (node (lf 102158438020456222074355730) (lf 122606955348004) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16980582643) (lf 129757136912476) (lf 16980582643) (lf 16980582643))) (node (node (lf 6346382602072256233604) (lf 954870333855924252) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 130854635823274) (lf 954855485617012776) (lf 130854635823274) (lf 130854635823274)) (node (lf 9224371956933029675162) (lf 1004413780195098684) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 2072701)) (node (node (lf 117108525670533) (lf 116561319460936) (lf 117108525670533) (lf 117108525670533)) (node (lf 67623924949035) (lf 123156980039726) (lf 67623924949035) (lf 67623924949035)) (node (lf 1925315) (lf 8117513223126915891208) (lf 1925315) (lf 1925315)) (lf 1157563659344281824)) (node (node (lf 121506572181645) (lf 963849490866438160) (lf 121506572181645) (lf 121506572181645)) (node (lf 11953940559313576148996) (lf 8043735292514105196622) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 16846250155) (lf 1062952873400696868) (lf 16846250155) (lf 16846250155)) (lf 3375425))) (node (node (node (lf 1122313) (lf 107212047581200) (lf 1122313) (lf 1122313)) (node (lf 1400875) (lf 8264916049926136627228) (lf 1400875) (lf 1400875)) (node (lf 51132995510293) (lf 129749620613158) (lf 51132995510293) (lf 51132995510293)) (node (lf 7986667575) (lf 8560181066288524214332) (lf 7986667575) (lf 7986667575))) (node (node (lf 11745222795) (lf 13087604776) (lf 11745222795) (lf 11745222795)) (node (lf 4094058517) (lf 8265096200508301541416) (lf 4094058517) (lf 4094058517)) (node (lf 12839492374438441811996) (lf 1062972121162809418) (lf 12839492374438441811996) (lf 12839492374438441811996)) (lf 141304224653501)) (node (node (lf 963870385950048390) (lf 16107724912) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 9224227824150619963546) (lf 1135009369000837178) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 15906676933) (lf 127552744914956) (lf 15906676933) (lf 15906676933)) (lf 3375377)) (node (node (lf 188431) (lf 756690501989793816) (lf 188431) (lf 188431)) (node (lf 1035945575865442498) (lf 828737104602660872) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 132507057823917) (lf 1044943972181000230) (lf 132507057823917) (lf 132507057823917)) (lf 3342663)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3342685) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 2214830105) (lf 954857684640038936) (lf 2214830105) (lf 2214830105)) (node (lf 8634058124478159274122) (lf 1004418175020449804) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16040911023) (lf 108863999754296) (lf 16040911023) (lf 16040911023))) (node (node (lf 5033271307) (lf 107212852920344) (lf 5033271307) (lf 5033271307)) (node (lf 59926403964965) (lf 8855392004271011168284) (lf 59926403964965) (lf 59926403964965)) (node (lf 14430134423) (lf 14764728412) (lf 14430134423) (lf 14430134423)) (lf 16712130793)) (node (node (lf 10805715085) (lf 1135001675037114412) (lf 10805715085) (lf 10805715085)) (node (lf 9076653869361651925142) (lf 954857684640268332) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1843423) (lf 9127100424) (lf 1843423) (lf 1843423)) (lf 2105535)) (node (node (lf 14698111115) (lf 1135026963804553306) (lf 14698111115) (lf 14698111115)) (node (lf 103916399599773) (lf 1080987063388209224) (lf 103916399599773) (lf 103916399599773)) (node (lf 62129453998121) (lf 7748461254658811691028) (lf 62129453998121) (lf 62129453998121)) (lf 3195173))) (node (node (node (lf 1089541) (lf 3342701) (lf 1089541) (lf 1089541)) (node (lf 352291) (lf 136347495497752) (lf 352291) (lf 352291)) (node (lf 16175079569) (lf 891794096455729172) (lf 16175079569) (lf 16175079569)) (node (lf 1990771) (lf 120959433146436) (lf 1990771) (lf 1990771))) (node (node (lf 80999653353768227677749252) (lf 123156241842200) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 129753983303820) (lf 7895990182247599030312) (lf 129753983303820) (lf 129753983303820)) (node (lf 1794139) (lf 1044932977064927282) (lf 1794139) (lf 1794139)) (lf 8389615675)) (node (node (lf 14161436819) (lf 1135014320695902262) (lf 14161436819) (lf 14161436819)) (node (lf 3825541145) (lf 8265096202707324796972) (lf 3825541145) (lf 3825541145)) (node (lf 942187) (lf 120955406614536) (lf 942187) (lf 942187)) (lf 8658034801)) (node (node (lf 103914386186389) (lf 92368640737296) (lf 103914386186389) (lf 103914386186389)) (node (lf 175930450870304) (lf 123159664394326) (lf 175930450870304) (lf 175930450870304)) (node (lf 1117024664621449384) (lf 12616957988) (lf 1117024664621449384) (lf 1117024664621449384)) (lf 3506479))) (node (node (node (lf 13221666949) (lf 3219847) (lf 13221666949) (lf 13221666949)) (node (lf 31338833158153) (lf 1135039055815114776) (lf 31338833158153) (lf 31338833158153)) (node (lf 120410819158163) (lf 122608700391460) (lf 120410819158163) (lf 120410819158163)) (node (lf 16980582613) (lf 7453331383668640809016) (lf 16980582613) (lf 16980582613))) (node (node (lf 774704907278172292) (lf 1080953531236483100) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 1466419) (lf 1080956277062434856) (lf 1466419) (lf 1466419)) (node (lf 53332555817045) (lf 990899676537126980) (lf 53332555817045) (lf 53332555817045)) (lf 14020102025499227553852)) (node (node (lf 116558232961156) (lf 123158389325896) (lf 116558232961156) (lf 116558232961156)) (node (lf 103916399648923) (lf 7896161322331974303790) (lf 103916399648923) (lf 103916399648923)) (node (lf 8929278100447367282850) (lf 846753699786424332) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3227907)) (node (node (lf 8117288054694580748428) (lf 1134986279256653840) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 116561454579844) (lf 9298276019115222040654) (lf 116561454579844) (lf 116561454579844)) (node (lf 68727060930661) (lf 1044943972181000228) (lf 68727060930661) (lf 68727060930661)) (lf 3506497))) (node (node (node (lf 40133852274697) (lf 878294295977984016) (lf 40133852274697) (lf 40133852274697)) (node (lf 90068884532266470469812234) (lf 8264979100320919928860) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 14295916693) (lf 1004418177033715754) (lf 14295916693) (lf 14295916693)) (node (lf 16712130743) (lf 8117513257211776352326) (lf 16712130743) (lf 16712130743))) (node (node (lf 13892968591) (lf 981877088682983464) (lf 13892968591) (lf 13892968591)) (node (lf 3825508373) (lf 783720897994670124) (lf 3825508373) (lf 3825508373)) (node (lf 121510733455517) (lf 1062972121699680338) (lf 121510733455517) (lf 121510733455517)) (lf 9445872513899808129212)) (node (node (lf 10330428900450345598996) (lf 1008919577168183374) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 4094124077) (lf 9298167921729048674362) (lf 4094124077) (lf 4094124077)) (node (lf 7047274567) (lf 8560117989505461846028) (lf 7047274567) (lf 7047274567)) (lf 3490065)) (node (node (lf 1319067) (lf 1008892084880637976) (lf 1319067) (lf 1319067)) (node (lf 8486466157489704943750) (lf 909801897895477256) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 9298240007368016167084) (lf 108863060230186) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 3342667)))) (node (node (node (node (lf 1335429) (lf 3440993) (lf 1335429) (lf 1335429)) (node (lf 2214797329) (lf 11677319192) (lf 2214797329) (lf 2214797329)) (node (lf 12322920488879339913230) (lf 81370236108820) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 70926084186217) (lf 127555697705016) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 10403029131) (lf 107213926793240) (lf 10403029131) (lf 10403029131)) (node (lf 33538124849165) (lf 774711499716657192) (lf 33538124849165) (lf 33538124849165)) (node (lf 118211661586583) (lf 15839256684) (lf 118211661586583) (lf 118211661586583)) (lf 2105593)) (node (node (lf 3422724115) (lf 954870335063883822) (lf 3422724115) (lf 3422724115)) (node (lf 466999) (lf 113261241024556) (lf 466999) (lf 466999)) (node (lf 1843297) (lf 1044909887320260616) (lf 1843297) (lf 1843297)) (lf 2056383)) (node (node (lf 15944730714125) (lf 1117015865977405536) (lf 15944730714125) (lf 15944730714125)) (node (lf 103916332482716) (lf 116562057658446) (lf 103916332482716) (lf 103916332482716)) (node (lf 136905372803303) (lf 8560172037099036901396) (lf 136905372803303) (lf 136905372803303)) (lf 3162407))) (node (node (node (lf 4630585349) (lf 3441009) (lf 4630585349) (lf 4630585349)) (node (lf 3020234789) (lf 14362001432) (lf 3020234789) (lf 3020234789)) (node (lf 131956429406352) (lf 1004418175557320724) (lf 131956429406352) (lf 131956429406352)) (node (lf 2056435) (lf 127556637229126) (lf 2056435) (lf 2056435))) (node (node (lf 9887652997286160605188) (lf 756694358065217564) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 1433647) (lf 8264961092519480180776) (lf 1433647) (lf 1433647)) (node (lf 121510733439179) (lf 891813887665029176) (lf 121510733439179) (lf 121510733439179)) (lf 16980599003)) (node (node (lf 5704425491) (lf 1008908582051905594) (lf 5704425491) (lf 5704425491)) (node (lf 12416630952) (lf 9298167914032467279916) (lf 12416630952) (lf 12416630952)) (node (lf 1990885) (lf 7305739390291907379208) (lf 1990885) (lf 1990885)) (lf 1056881)) (node (node (lf 121508719730843) (lf 774698305577123856) (lf 121508719730843) (lf 121508719730843)) (node (lf 614467) (lf 136354072559706) (lf 614467) (lf 614467)) (node (lf 7181262891) (lf 14093533220) (lf 7181262891) (lf 7181262891)) (lf 3424567))) (node (node (node (lf 4764803079) (lf 3441021) (lf 4764803079) (lf 4764803079)) (node (lf 10920940896786378424328) (lf 7822176177757792567324) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 8043744303020015894674) (lf 122609640030244) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 138555110080740) (lf 7305793459875714990136) (lf 138555110080740) (lf 138555110080740))) (node (node (lf 1140973575) (lf 819747502097350696) (lf 1140973575) (lf 1140973575)) (node (lf 837769598262853778) (lf 116559507521576) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 68725718605853) (lf 945864779774967878) (lf 68725718605853) (lf 68725718605853)) (lf 16980599005)) (node (node (lf 3691192343) (lf 13826023502) (lf 3691192343) (lf 3691192343)) (node (lf 138001394393243) (lf 9298276001523035996206) (lf 138001394393243) (lf 138001394393243)) (node (lf 7047258149) (lf 6936741460621285212172) (lf 7047258149) (lf 7047258149)) (lf 3211529)) (node (node (lf 8117414157133615890572) (lf 119856431841296) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 47834058006599) (lf 9298276023513268551766) (lf 47834058006599) (lf 47834058006599)) (node (lf 13429734148749317144620) (lf 12616957990) (lf 13429734148749317144620) (lf 13429734148749317144620)) (lf 3195205))) (node (node (node (lf 79791760605869319544422404) (lf 107212047974416) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 129204361732267) (lf 954848888547246108) (lf 129204361732267) (lf 129204361732267)) (node (lf 14832803989) (lf 12348809272) (lf 14832803989) (lf 14832803989)) (lf 16577781943)) (node (node (lf 18143082815497) (lf 1080971124227833896) (lf 18143082815497) (lf 18143082815497)) (node (lf 31339772796967) (lf 9150368781461153497132) (lf 31339772796967) (lf 31339772796967)) (node (lf 139103322218653) (lf 630578717172793352) (lf 139103322218653) (lf 139103322218653)) (lf 1056863)) (node (node (lf 1269787) (lf 963886881576763476) (lf 1269787) (lf 1269787)) (node (lf 4094124061) (lf 14362001480) (lf 4094124061) (lf 4094124061)) (node (lf 16040927463) (lf 93468420816916) (lf 16040927463) (lf 16040927463)) (lf 3408153)) (node (node (lf 1826977) (lf 11274616856) (lf 1826977) (lf 1826977)) (node (lf 57729259970569) (lf 1062924286098661384) (lf 57729259970569) (lf 57729259970569)) (node (lf 1135039063399366828) (lf 127554758180906) (lf 1135039063399366828) (lf 1135039063399366828)) (lf 3490127)))) (node (node (node (node (lf 1335431) (lf 3539297) (lf 1335431) (lf 1335431)) (node (lf 6509830161) (lf 12214255640) (lf 6509830161) (lf 6509830161)) (node (lf 13893197967) (lf 14966489108) (lf 13893197967) (lf 13893197967)) (node (lf 132507192107241) (lf 111063291478076) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 13624270987) (lf 286744) (lf 13624270987) (lf 13624270987)) (node (lf 11068532865973856059428) (lf 7895981175048344272936) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 16711950551) (lf 882810542271004722) (lf 16711950551) (lf 16711950551)) (lf 17249018089)) (node (node (lf 10134659219) (lf 107214598111286) (lf 10134659219) (lf 10134659219)) (node (lf 3825655833) (lf 123156845821996) (lf 3825655833) (lf 3825655833)) (node (lf 17248821469) (lf 1044909887320277000) (lf 17248821469) (lf 17248821469)) (lf 1958111)) (node (node (lf 51129237020685) (lf 1135039058432458864) (lf 51129237020685) (lf 51129237020685)) (node (lf 1135011022429847708) (lf 131955220676686) (lf 1135011022429847708) (lf 1135011022429847708)) (node (lf 132506789388457) (lf 8117513229723985657876) (lf 132506789388457) (lf 132506789388457)) (lf 3162411))) (node (node (node (lf 2483200005) (lf 3539313) (lf 2483200005) (lf 2483200005)) (node (lf 88859811120682653817520134) (lf 16643981336) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 102158438020456222141603906) (lf 1062954525352886292) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16577880243) (lf 120960372670546) (lf 16577880243) (lf 16577880243))) (node (node (lf 86321394720901) (lf 837759151358033948) (lf 86321394720901) (lf 86321394720901)) (node (lf 1360147563759878158) (lf 8264979106917989695528) (lf 1360147563759878158) (lf 1360147563759878158)) (node (lf 138003407855819) (lf 1044936275599810616) (lf 138003407855819) (lf 138003407855819)) (lf 16846250203)) (node (node (lf 5704458261) (lf 1135009371618508858) (lf 5704458261) (lf 5704458261)) (node (lf 136351858475176) (lf 954858784151896110) (lf 136351858475176) (lf 136351858475176)) (node (lf 1990887) (lf 7305757404690416893960) (lf 1990887) (lf 1990887)) (lf 17249050849)) (node (node (lf 103914654638221) (lf 95667175669776) (lf 103914654638221) (lf 103914654638221)) (node (lf 1663171) (lf 138553498501216) (lf 1663171) (lf 1663171)) (node (lf 15906726059) (lf 1062947375842476068) (lf 15906726059) (lf 15906726059)) (lf 3440955))) (node (node (node (lf 13355786375) (lf 3441023) (lf 13355786375) (lf 13355786375)) (node (lf 15570641032) (lf 6862963500321660567580) (lf 15570641032) (lf 15570641032)) (node (lf 1744981) (lf 105015306240038) (lf 1744981) (lf 1744981)) (node (lf 138555109966036) (lf 7748524324844804292664) (lf 138555109966036) (lf 138555109966036))) (node (node (lf 9731956875) (lf 107213658587176) (lf 9731956875) (lf 9731956875)) (node (lf 8929061901273685835922) (lf 131952670539816) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 68725718556701) (lf 945866978798223434) (lf 68725718556701) (lf 68725718556701)) (lf 17249050861)) (node (node (lf 14429642899) (lf 14631329882) (lf 14429642899) (lf 14429642899)) (node (lf 138001260044443) (lf 131953610063926) (lf 138001260044443) (lf 138001260044443)) (node (lf 15906709733) (lf 107761535320076) (lf 15906709733) (lf 15906709733)) (lf 3244301)) (node (node (lf 778273) (lf 9298113855443775946768) (lf 778273) (lf 778273)) (node (lf 98531217821735768159698950) (lf 74773166325768) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 139104396091627) (lf 882806686598234150) (lf 139104396091627) (lf 139104396091627)) (lf 3342661))) (node (node (node (lf 79174032212100) (lf 963877532305375248) (lf 79174032212100) (lf 79174032212100)) (node (lf 6862972516324592599178) (lf 117658213859356) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 14832803989) (lf 13154115652) (lf 14832803989) (lf 14832803989)) (lf 1693423836756623464)) (node (node (lf 1224996691971784716) (lf 107213927022636) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 11437512781245968695318) (lf 8264961094718503436332) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 9298167940976811344028) (lf 666607514057605128) (lf 9298167940976811344028) (lf 9298167940976811344028)) (lf 974959)) (node (node (lf 6107389979) (lf 1008923975214694486) (lf 6107389979) (lf 6107389979)) (node (lf 499757) (lf 16643981384) (lf 499757) (lf 499757)) (node (lf 16577781959) (lf 107762072190996) (lf 16577781959) (lf 16577781959)) (lf 3391773)) (node (node (lf 1826971) (lf 1008898681950502936) (lf 1826971) (lf 1826971)) (node (lf 12175328513094792527882) (lf 122604942032908) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 7449731119) (lf 8707709972986590625834) (lf 7449731119) (lf 7449731119)) (lf 3277139))))) (node (node (node (node (node (lf 90119) (lf 3178845) (lf 90119) (lf 90119)) (node (lf 1826959) (lf 94562832187416) (lf 1826959) (lf 1826959)) (node (lf 981897982089117834) (lf 1004400582834143244) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16040943823) (lf 129754318340146) (lf 16040943823) (lf 16040943823))) (node (node (lf 1138699) (lf 1080953530431176720) (lf 1138699) (lf 1138699)) (node (lf 1417261) (lf 138548935098396) (lf 1417261) (lf 1417261)) (node (lf 12618104422856248573974) (lf 14093639762) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 16712130793)) (node (node (lf 9731956873) (lf 1008913530458210348) (lf 9731956873) (lf 9731956873)) (node (lf 135801968418967) (lf 8043618180232095678508) (lf 135801968418967) (lf 135801968418967)) (node (lf 778331) (lf 8117233999950018412552) (lf 778331) (lf 778331)) (lf 2105591)) (node (node (lf 12550627475) (lf 1008926176385433690) (lf 12550627475) (lf 12550627475)) (node (lf 8389107741) (lf 1080980466318344264) (lf 8389107741) (lf 8389107741)) (node (lf 62129454227497) (lf 127553281785876) (lf 62129454227497) (lf 62129454227497)) (lf 3440927))) (node (node (node (lf 1335443) (lf 3178861) (lf 1335443) (lf 1335443)) (node (lf 1335331) (lf 589848) (lf 1335331) (lf 1335331)) (node (lf 16175079631) (lf 1004406080929234964) (lf 16175079631) (lf 16175079631)) (node (lf 17248952557) (lf 108864805060676) (lf 17248952557) (lf 17248952557))) (node (node (lf 1155085) (lf 117658683621400) (lf 1155085) (lf 1155085)) (node (lf 130304812884109) (lf 783718698971414568) (lf 130304812884109) (lf 130304812884109)) (node (lf 16644751572) (lf 990896933328093234) (lf 16644751572) (lf 16644751572)) (lf 8389615731)) (node (node (lf 14161207443) (lf 1008913531129298998) (lf 14161207443) (lf 14161207443)) (node (lf 991289) (lf 8265069181109560524844) (lf 991289) (lf 991289)) (node (lf 942181) (lf 103363220307976) (lf 942181) (lf 942181)) (lf 8658067569)) (node (node (lf 85837127663781805736280076) (lf 85771570872336) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 175925887434784) (lf 136353669906516) (lf 175925887434784) (lf 175925887434784)) (node (lf 1080992019110461608) (lf 846770192460890148) (lf 1080992019110461608) (lf 1080992019110461608)) (lf 3408175))) (node (node (node (lf 13221568645) (lf 3506553) (lf 13221568645) (lf 13221568645)) (node (lf 31338833174537) (lf 1080980466318344216) (lf 31338833174537) (lf 31338833174537)) (node (lf 120410953392339) (lf 1564708) (lf 120410953392339) (lf 120410953392339)) (node (lf 16712098005) (lf 129757942218856) (lf 16712098005) (lf 16712098005))) (node (node (lf 702640716170477700) (lf 981874339434151964) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 1071961176664260750) (lf 963862685005971496) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 9224371956933029609626) (lf 1004418178241675324) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 68727732019261)) (node (node (lf 85771907383428) (lf 117660831105096) (lf 85771907383428) (lf 85771907383428)) (node (lf 11585104750433446281242) (lf 131953073193006) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 1925283) (lf 81373255860236) (lf 1925283) (lf 1925283)) (lf 3162371)) (node (node (lf 121508719730837) (lf 981863889644355600) (lf 121508719730837) (lf 121508719730837)) (node (lf 97926681115941660810297348) (lf 8043744299713359953998) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15772246187) (lf 891820483057057828) (lf 15772246187) (lf 15772246187)) (lf 3408193))) (node (node (node (lf 40133315338247) (lf 734172510832263184) (lf 40133315338247) (lf 40133315338247)) (node (lf 32438747504683) (lf 95667980976156) (lf 32438747504683) (lf 32438747504683)) (node (lf 14832804051) (lf 12819185706) (lf 14832804051) (lf 14832804051)) (node (lf 16712130803) (lf 7748524331441874059332) (lf 16712130803) (lf 16712130803))) (node (node (lf 13892706443) (lf 927833893154439208) (lf 13892706443) (lf 13892706443)) (node (lf 3422855189) (lf 8855446054063609479208) (lf 3422855189) (lf 3422855189)) (node (lf 139103322218715) (lf 990907373118521426) (lf 139103322218715) (lf 139103322218715)) (lf 16980484317)) (node (node (lf 31337759285257) (lf 16644595832) (lf 31337759285257) (lf 31337759285257)) (node (lf 9224227823600260169882) (lf 116560715481146) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1876165) (lf 129751768203276) (lf 1876165) (lf 1876165)) (lf 3408145)) (node (node (lf 778263) (lf 774704900767711256) (lf 778263) (lf 778263)) (node (lf 963883583311200390) (lf 846751503112175624) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 139104396091565) (lf 101166478721066) (lf 139104396091565) (lf 139104396091565)) (lf 3162443)))) (node (node (node (node (lf 1106053) (lf 3318163) (lf 1106053) (lf 1106053)) (node (lf 2214830097) (lf 963864884028997656) (lf 2214830097) (lf 2214830097)) (node (lf 1695823) (lf 1062972117002059788) (lf 1695823) (lf 1695823)) (node (lf 16040714415) (lf 111063023042616) (lf 16040714415) (lf 16040714415))) (node (node (lf 2885902347) (lf 92369915805720) (lf 2885902347) (lf 2885902347)) (node (lf 33538124898317) (lf 9298239962830412316700) (lf 33538124898317) (lf 33538124898317)) (node (lf 16577650887) (lf 14967079004) (lf 16577650887) (lf 16577650887)) (lf 136905775456441)) (node (node (lf 10805715081) (lf 107214061240366) (lf 10805715081) (lf 10805715081)) (node (lf 1107989974287310998) (lf 1008900880974020652) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 1827035) (lf 828737101985251336) (lf 1827035) (lf 1827035)) (lf 2056439)) (node (node (lf 14698373275) (lf 1080987066810892384) (lf 14698373275) (lf 14698373275)) (node (lf 139100906021037) (lf 1117015860944044104) (lf 139100906021037) (lf 139100906021037)) (node (lf 66527500509225) (lf 8117396136133673811988) (lf 66527500509225) (lf 66527500509225)) (lf 3227941))) (node (node (node (lf 872488965) (lf 3285391) (lf 872488965) (lf 872488965)) (node (lf 417827) (lf 138546787188760) (lf 417827) (lf 417827)) (node (lf 16107962574) (lf 909808494965243924) (lf 16107962574) (lf 16107962574)) (node (lf 7986896947) (lf 127556503011396) (lf 7986896947) (lf 7986896947))) (node (node (lf 9887580933094851559428) (lf 123158389325848) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 1062952877763674252) (lf 8264925063722461151272) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 51133398278219) (lf 1062954527366152242) (lf 51133398278219) (lf 51133398278219)) (lf 8255135803)) (node (node (lf 7748434236364146507923) (lf 107214866546746) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 8120639529) (lf 8855392013067104190508) (lf 8120639529) (lf 8120639529)) (node (lf 106994141370981130044981282) (lf 127552476479496) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 8658034785)) (node (node (lf 121506572230805) (lf 8043537100045640073232) (lf 121506572230805) (lf 121506572230805)) (node (lf 175930450837536) (lf 131955757547606) (lf 175930450837536) (lf 175930450837536)) (node (lf 1925227) (lf 13153894436) (lf 1925227) (lf 1925227)) (lf 3391797))) (node (node (node (lf 882786900221427845) (lf 3375485) (lf 882786900221427845) (lf 882786900221427845)) (node (lf 57728185999397) (lf 1135043453861691416) (lf 57728185999397) (lf 57728185999397)) (node (lf 120410953375891) (lf 108858027065380) (lf 120410953375891) (lf 120410953375891)) (node (lf 16711983317) (lf 7748479288848530505784) (lf 16711983317) (lf 16711983317))) (node (node (lf 774704907479523460) (lf 1134996726765027356) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 3959873587) (lf 1116985074618269736) (lf 3959873587) (lf 3959873587)) (node (lf 68725987057755) (lf 1044942872669577284) (lf 68725987057755) (lf 68725987057755)) (lf 14020102025499227422780)) (node (node (lf 954848892909928580) (lf 131954482479176) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 138001394393267) (lf 8265096203806836424750) (lf 138001394393267) (lf 138001394393267)) (node (lf 1876069) (lf 828739301008523276) (lf 1876069) (lf 1876069)) (lf 3260675)) (node (node (lf 8117414157133615939732) (lf 113259361976336) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 125357547602052) (lf 8855401042256591503444) (lf 125357547602052) (lf 125357547602052)) (node (lf 68727060930605) (lf 1062977062656868388) (lf 68727060930605) (lf 68727060930605)) (lf 3522881))) (node (node (node (lf 40134926016521) (lf 774708755769425936) (lf 40134926016521) (lf 40134926016521)) (node (lf 90068884532267569981440010) (lf 8855274910680699322396) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 14832804051) (lf 1062972119015325738) (lf 14832804051) (lf 14832804051)) (lf 16577880279)) (node (node (lf 7600842263877932630150) (lf 1008898686447255592) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 4093943829) (lf 95669054717996) (lf 4093943829) (lf 4093943829)) (node (lf 139103053766813) (lf 1044956066809110620) (lf 139103053766813) (lf 139103053766813)) (lf 1056891)) (node (node (lf 10330428896601853558792) (lf 1008919579315667022) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 4094124061) (lf 9298239979323086733370) (lf 4094124061) (lf 4094124061)) (node (lf 7047274535) (lf 8707709956493916209164) (lf 7047274535) (lf 7047274535)) (lf 3522833)) (node (node (lf 1319063) (lf 774711497837576216) (lf 1319063) (lf 1319063)) (node (lf 57729259987013) (lf 945830694914506760) (lf 57729259987013) (lf 57729259987013)) (node (lf 1080994218402152620) (lf 111062083518506) (lf 1080994218402152620) (lf 1080994218402152620)) (lf 3359055)))) (node (node (node (node (lf 1597573) (lf 3473761) (lf 1597573) (lf 1597573)) (node (lf 270361) (lf 954858784151683096) (lf 270361) (lf 270361)) (node (lf 100949364644899552838074382) (lf 860280997248581652) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 13577380161132323242088) (lf 129754720993336) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 11476770955) (lf 107214061027352) (lf 11476770955) (lf 11476770955)) (node (lf 59927477723173) (lf 94569274638376) (lf 59927477723173) (lf 59927477723173)) (node (lf 9076798001593970114710) (lf 860288695843356722) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 2040041)) (node (node (lf 5570207763) (lf 1008913530592428078) (lf 5570207763) (lf 5570207763)) (node (lf 3825655849) (lf 116559775957036) (lf 3825655849) (lf 3825655849)) (node (lf 12987084341976450695200) (lf 1062924286098178056) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 2023663)) (node (node (lf 33537051025429) (lf 1135030262339436640) (lf 33537051025429) (lf 33537051025429)) (node (lf 138551150198956) (lf 117661569302606) (lf 138551150198956) (lf 138551150198956)) (node (lf 132506789404841) (lf 7748524305053594992660) (lf 132506789404841) (lf 132506789404841)) (lf 3309863))) (node (node (node (lf 1409392645) (lf 3457393) (lf 1409392645) (lf 1409392645)) (node (lf 88255274378863047984037892) (lf 14630469656) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 131956429406352) (lf 990873288258060308) (lf 131956429406352) (lf 131956429406352)) (node (lf 1990867) (lf 129755660517446) (lf 1990867) (lf 1990867))) (node (node (lf 86321394720907) (lf 774708756574732316) (lf 86321394720907) (lf 86321394720907)) (node (lf 25841409253391) (lf 9150404808059149271080) (lf 25841409253391) (lf 25841409253391)) (node (lf 138003542139091) (lf 1004411580903374904) (lf 138003542139091) (lf 138003542139091)) (lf 16980598971)) (node (node (lf 1946361877) (lf 1008913531397734458) (lf 1946361877) (lf 1946361877)) (node (lf 136351858475176) (lf 9150666019036560490540) (lf 136351858475176) (lf 136351858475176)) (node (lf 1876163) (lf 7748461248061741924360) (lf 1876163) (lf 1876163)) (lf 1056865)) (node (node (lf 88521223348365) (lf 94567664025616) (lf 88521223348365) (lf 88521223348365)) (node (lf 680003) (lf 138553095848026) (lf 680003) (lf 680003)) (node (lf 16040960235) (lf 14764703780) (lf 16040960235) (lf 16040960235)) (lf 3522871))) (node (node (node (lf 4765048839) (lf 3539325) (lf 4765048839) (lf 4765048839)) (node (lf 128105521160329) (lf 8264898035527627112476) (lf 128105521160329) (lf 128105521160329)) (node (lf 8929188018558074372242) (lf 120952655151140) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 138555110080724) (lf 7748515317645549535288) (lf 138555110080724) (lf 138555110080724))) (node (node (lf 3154255887) (lf 878301994170105896) (lf 3154255887) (lf 3154255887)) (node (lf 1089973376620322978) (lf 117659019165736) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 68725987057749) (lf 990900776048754758) (lf 68725987057749) (lf 68725987057749)) (lf 16980598973)) (node (node (lf 5838675991) (lf 14228676692) (lf 5838675991) (lf 5838675991)) (node (lf 102816351084699) (lf 12214403126) (lf 102816351084699) (lf 102816351084699)) (node (lf 7315693637) (lf 97865930522636) (lf 7315693637) (lf 7315693637)) (lf 3293449)) (node (node (lf 270363) (lf 123154966773776) (lf 270363) (lf 270363)) (node (lf 98531217821735768226848834) (lf 9150666047623862812768) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 13429788193594314407980) (lf 15570108454) (lf 13429788193594314407980) (lf 13429788193594314407980)) (lf 3227973))) (node (node (node (lf 92918464454791) (lf 10939924496) (lf 92918464454791) (lf 92918464454791)) (node (lf 102815948431499) (lf 1134992876326420508) (lf 102815948431499) (lf 102815948431499)) (node (lf 1745093) (lf 12819333180) (lf 1745093) (lf 1745093)) (lf 16577650871)) (node (node (lf 10035172900632860393480) (lf 1134999476013858856) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 30239992635415) (lf 9297942734051098345516) (lf 30239992635415) (lf 30239992635415)) (node (lf 139103053717661) (lf 76974940848136) (lf 139103053717661) (lf 139103053717661)) (lf 1007735)) (node (node (lf 3959660571) (lf 1008922877850550356) (lf 3959660571) (lf 3959660571)) (node (lf 8389107771) (lf 14630469704) (lf 8389107771) (lf 8389107771)) (node (lf 16577798375) (lf 97866467393556) (lf 16577798375) (lf 16577798375)) (lf 3424537)) (node (node (lf 1269911) (lf 927833887449874456) (lf 1269911) (lf 1269911)) (node (lf 1663051) (lf 860268902083624972) (lf 1663051) (lf 1663051)) (node (lf 1957999) (lf 129753781469226) (lf 1957999) (lf 1957999)) (lf 3162451)))) (node (node (node (node (lf 1597575) (lf 3342691) (lf 1597575) (lf 1597575)) (node (lf 794657) (lf 1008906378532012056) (lf 794657) (lf 794657)) (node (lf 16040714439) (lf 860285395295158292) (lf 16040714439) (lf 16040714439)) (node (lf 16175194349) (lf 115461338054716) (lf 16175194349) (lf 16175194349))) (node (node (lf 11476885643) (lf 1335320) (lf 11476885643) (lf 11476885643)) (node (lf 11068532865973856059404) (lf 8264916056523206393896) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 16711950549) (lf 882803389875388466) (lf 16711950549) (lf 16711950549)) (lf 141303956185273)) (node (node (lf 10403094675) (lf 13087719478) (lf 10403094675) (lf 10403094675)) (node (lf 8120639543) (lf 131952938975276) (lf 8120639543) (lf 8120639543)) (node (lf 2105569) (lf 1062924286098194440) (lf 2105569) (lf 2105569)) (lf 1958079)) (node (node (lf 51131384569877) (lf 702640708586242064) (lf 51131384569877) (lf 51131384569877)) (node (lf 138551150084252) (lf 117661971955796) (lf 138551150084252) (lf 138551150084252)) (node (lf 136904835899561) (lf 311332) (lf 136904835899561) (lf 136904835899561)) (lf 3309867))) (node (node (node (lf 4630683653) (lf 3252619) (lf 4630683653) (lf 4630683653)) (node (lf 1384489) (lf 16912449560) (lf 1384489) (lf 1384489)) (node (lf 102157552558725185994768402) (lf 1062930883168428052) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16846315731) (lf 127557442535506) (lf 16846315731) (lf 16846315731))) (node (node (lf 95117487743109) (lf 107212853280796) (lf 95117487743109) (lf 95117487743109)) (node (lf 1360147563759845390) (lf 9297996775047603634216) (lf 1360147563759845390) (lf 1360147563759845390)) (node (lf 120410684874907) (lf 1062954527768805432) (lf 120410684874907) (lf 120410684874907)) (lf 16846250171)) (node (node (lf 5704491029) (lf 1597512) (lf 5704491029) (lf 5704491029)) (node (lf 16644513960) (lf 1008901980485648430) (lf 16644513960) (lf 16644513960)) (node (lf 1892547) (lf 8560136001704948105224) (lf 1892547) (lf 1892547)) (lf 17249018097)) (node (node (lf 121506840682637) (lf 9297978747454954586128) (lf 121506840682637) (lf 121506840682637)) (node (lf 1728707) (lf 136355548954736) (lf 1728707) (lf 1728707)) (node (lf 16040943819) (lf 846777889042399268) (lf 16040943819) (lf 16040943819)) (lf 3473723))) (node (node (node (lf 13355835527) (lf 3506559) (lf 13355835527) (lf 13355835527)) (node (lf 127555698237576) (lf 774704902646890524) (lf 127555698237576) (lf 127555698237576)) (node (lf 51132995625029) (lf 105015708942374) (lf 51132995625029) (lf 51132995625029)) (node (lf 2023543) (lf 8560181064089500958776) (lf 2023543) (lf 2023543))) (node (node (lf 9731956871) (lf 11274616867) (lf 9731956871) (lf 9731956871)) (node (lf 3825623077) (lf 136350717116456) (lf 3825623077) (lf 3825623077)) (node (lf 12839492374438441861204) (lf 990902975072010314) (lf 12839492374438441861204) (lf 12839492374438441861204)) (lf 17249050845)) (node (node (lf 12282159239) (lf 15033720928) (lf 12282159239) (lf 12282159239)) (node (lf 7010609527555859234970) (lf 8265123229802647207990) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1908965) (lf 108861046964236) (lf 1908965) (lf 1908965)) (lf 3260685)) (node (node (lf 221207) (lf 9298122862643030704144) (lf 221207) (lf 221207)) (node (lf 127008023109831) (lf 74773166342152) (lf 127008023109831) (lf 127008023109831)) (node (lf 132507057873069) (lf 891813885987192870) (lf 132507057873069) (lf 132507057873069)) (lf 3162439))) (node (node (node (lf 756683911430455428) (lf 981874338628845584) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 8633913991695816810658) (lf 119857237147676) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 14295802005) (lf 13289119814) (lf 14295802005) (lf 14295802005)) (lf 1693423836756623416)) (node (node (lf 1224996691971784712) (lf 11544059948) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 11437512781245968597014) (lf 9150404810258172526636) (lf 11437512781245968597014) (lf 11437512781245968597014)) (node (lf 1135030266232520860) (lf 81372987424776) (lf 1135030266232520860) (lf 1135030266232520860)) (lf 974943)) (node (node (lf 10537361555) (lf 1008923977362178134) (lf 10537361555) (lf 10537361555)) (node (lf 499741) (lf 16912449608) (lf 499741) (lf 499741)) (node (lf 1108016365787996358) (lf 108861583835156) (lf 1108016365787996358) (lf 1108016365787996358)) (lf 3473693)) (node (node (lf 1237135) (lf 1116985074618007576) (lf 1237135) (lf 1237135)) (node (lf 12175328519691862294538) (lf 1004396184787566604) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 16175194347) (lf 101167015591986) (lf 16175194347) (lf 16175194347)) (lf 3359063))))) (node (node (node (node (node (lf 155655) (lf 3244381) (lf 155655) (lf 155655)) (node (lf 8191210140627507527822) (lf 11543085080) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1053955576127045770) (lf 860288693293219852) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16040943791) (lf 103366441533496) (lf 16040943791) (lf 16040943791))) (node (node (lf 1812045835) (lf 1080971122617221136) (lf 1812045835) (lf 1812045835)) (node (lf 33538124898341) (lf 7822347314543632957468) (lf 33538124898341) (lf 33538124898341)) (node (lf 14430134471) (lf 14966997074) (lf 14430134471) (lf 14430134471)) (lf 2040055)) (node (node (lf 88520417976457) (lf 1080958479508570156) (lf 88520417976457) (lf 88520417976457)) (node (lf 855785096552530070) (lf 8264979109117012951084) (lf 855785096552530070) (lf 855785096552530070)) (node (lf 778327) (lf 8559955857719852957704) (lf 778327) (lf 778327)) (lf 2105583)) (node (node (lf 14698111123) (lf 1080983768276009050) (lf 14698111123) (lf 14698111123)) (node (lf 4094009373) (lf 1135023662652096584) (lf 4094009373) (lf 4094009373)) (node (lf 66528037642313) (lf 129752305074196) (lf 66528037642313) (lf 66528037642313)) (lf 3490079))) (node (node (node (lf 1597587) (lf 3244397) (lf 1597587) (lf 1597587)) (node (lf 303139) (lf 116553870278680) (lf 303139) (lf 303139)) (node (lf 15101190289) (lf 882810540257738772) (lf 15101190289) (lf 15101190289)) (node (lf 17248952553) (lf 111063828348996) (lf 17248952553) (lf 17248952553))) (node (node (lf 15944059559947) (lf 117660831105048) (lf 15944059559947) (lf 15944059559947)) (node (lf 103365704237196) (lf 95668786282536) (lf 103365704237196) (lf 103365704237196)) (node (lf 16644833494) (lf 990889780932476978) (lf 16644833494) (lf 16644833494)) (lf 8389615723)) (node (node (lf 12013756563) (lf 1080963977066709046) (lf 12013756563) (lf 12013756563)) (node (lf 3825541145) (lf 9150512896649229615148) (lf 3825541145) (lf 3825541145)) (node (lf 876647) (lf 107761266884616) (lf 876647) (lf 876647)) (lf 8658067553)) (node (node (lf 85837127663781805736230924) (lf 6346436645261274316816) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 175930450870328) (lf 138552693194836) (lf 175930450870328) (lf 175930450870328)) (node (lf 1117020816129425576) (lf 11945787428) (lf 1117020816129425576) (lf 1117020816129425576)) (lf 3440943))) (node (node (node (lf 10000375941) (lf 3539321) (lf 10000375941) (lf 10000375941)) (node (lf 57728185999399) (lf 1135023662652096536) (lf 57728185999399) (lf 57728185999399)) (node (lf 133605092925651) (lf 101161445556260) (lf 133605092925651) (lf 133605092925651)) (node (lf 16980533461) (lf 6936804531906789441586) (lf 16980533461) (lf 16980533461))) (node (node (lf 774698310208405636) (lf 1008895937198424092) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 130854635823246) (lf 981877083783888936) (lf 130854635823246) (lf 130854635823246)) (node (lf 9224371956382669815962) (lf 990895278490615868) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 68726792364093)) (node (node (lf 954848892909928580) (lf 119859854393416) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 11585104750433446215706) (lf 138550143057966) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 1990851) (lf 6789068428839538032652) (lf 1990851) (lf 1990851)) (lf 3187075)) (node (node (lf 121508719730829) (lf 1008885487811231760) (lf 121508719730829) (lf 121508719730829)) (node (lf 11953940565910645915652) (lf 8265105228598277226574) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 9224444023324234301610) (lf 1044942872669356068) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3440961))) (node (node (node (lf 40133315338245) (lf 878287698908119056) (lf 40133315338245) (lf 40133315338245)) (node (lf 58827831894059) (lf 100066027552796) (lf 58827831894059) (lf 58827831894059)) (node (lf 14295916741) (lf 860285396771553322) (lf 14295916741) (lf 14295916741)) (node (lf 16712130791) (lf 8707908145663846449220) (lf 16712130791) (lf 16712130791))) (node (node (lf 11745222791) (lf 927848736896958504) (lf 11745222791) (lf 11745222791)) (node (lf 4094107685) (lf 9150593959243499175976) (lf 4094107685) (lf 4094107685)) (node (lf 123709890977949) (lf 1044950569250971730) (lf 123709890977949) (lf 123709890977949)) (lf 16980484285)) (node (node (lf 84626873552489231146975240) (lf 16912769148) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 1548349) (lf 123157785346106) (lf 1548349) (lf 1548349)) (node (lf 1892455) (lf 6936804511016068513804) (lf 1892455) (lf 1892455)) (lf 3440913)) (node (node (lf 778255) (lf 10469212184) (lf 778255) (lf 778255)) (node (lf 1035941177349128326) (lf 882780300131205128) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 139104127590573) (lf 103365502009386) (lf 139104127590573) (lf 139104127590573)) (lf 3195211)))) (node (node (node (node (lf 1138821) (lf 3375457) (lf 1138821) (lf 1138821)) (node (lf 270365) (lf 1008900880973791256) (lf 270365) (lf 270365)) (node (lf 43435743043599) (lf 81370236092436) (lf 43435743043599) (lf 43435743043599)) (node (lf 8855513644349823500462) (lf 115461069619256) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 5033517067) (lf 107213658325016) (lf 5033517067) (lf 5033517067)) (node (lf 59927477723179) (lf 6715389554328785485864) (lf 59927477723179) (lf 59927477723179)) (node (lf 14430036119) (lf 15570821224) (lf 14430036119) (lf 14430036119)) (lf 16712130745)) (node (node (lf 720655664502898824) (lf 11678277678) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 1107989974220161174) (lf 1116987273641525292) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1827031) (lf 882780298319003656) (lf 1827031) (lf 1827031)) (lf 2056431)) (node (node (lf 8043618171440365453450) (lf 1080987068958376032) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 139100906021021) (lf 1135030259721961544) (lf 139100906021021) (lf 139100906021021)) (node (lf 108807456308923179341512744) (lf 7305793440084505690132) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3309861))) (node (node (node (lf 1409359877) (lf 3375473) (lf 1409359877) (lf 1409359877)) (node (lf 1400995) (lf 13825064984) (lf 1400995) (lf 1400995)) (node (lf 15034073232) (lf 1004413777510744084) (lf 15034073232) (lf 15034073232)) (node (lf 7718199347) (lf 129755526299716) (lf 7718199347) (lf 7718199347))) (node (node (lf 9887652990688889487364) (lf 131952334995480) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 1062952877763674252) (lf 819747495990444072) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 67626206978123) (lf 882806688410271800) (lf 67626206978123) (lf 67626206978123)) (lf 16980599027)) (node (node (lf 1220629) (lf 12483584058) (lf 1220629) (lf 1220629)) (node (lf 8120639513) (lf 8265105209906579554348) (lf 8120639513) (lf 8120639513)) (node (lf 1892581) (lf 129751499767816) (lf 1892581) (lf 1892581)) (lf 1056889)) (node (node (lf 103914386186381) (lf 9297915697060171284496) (lf 103914386186381) (lf 103914386186381)) (node (lf 565315) (lf 138552827412566) (lf 565315) (lf 565315)) (node (lf 7315742795) (lf 13288128548) (lf 7315742795) (lf 7315742795)) (lf 3424565))) (node (node (node (lf 1105927) (lf 3391869) (lf 1105927) (lf 1105927)) (node (lf 57727112224777) (lf 756690504137375772) (lf 57727112224777) (lf 57727112224777)) (node (lf 133605092909203) (lf 122609103093796) (lf 133605092909203) (lf 133605092909203)) (node (lf 16980418773) (lf 8117414170323392626744) (lf 16980418773) (lf 16980418773))) (node (node (lf 1171471) (lf 774711505823563816) (lf 1171471) (lf 1171471)) (node (lf 3959840787) (lf 1134999473396187176) (lf 3959840787) (lf 3959840787)) (node (lf 53332555816989) (lf 1062957271447494724) (lf 53332555816989) (lf 53332555816989)) (lf 114852675792889672121417788)) (node (node (lf 116558702747780) (lf 138551552344136) (lf 116558702747780) (lf 116558702747780)) (node (lf 103916399583387) (lf 8855392014166615818286) (lf 103916399583387) (lf 103916399583387)) (node (lf 7315726437) (lf 1044912086343532556) (lf 7315726437) (lf 7315726437)) (lf 3285391)) (node (node (lf 8117414157133615939724) (lf 116557896908816) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1026937276495052932) (lf 9298239993616737894484) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 13429788193594314408036) (lf 11408850982) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3547567))) (node (node (node (lf 40134926082057) (lf 819744752043212816) (lf 40134926082057) (lf 40134926082057)) (node (lf 102816082665643) (lf 9297996768450533867548) (lf 102816082665643) (lf 102816082665643)) (node (lf 14295916693) (lf 12819251250) (lf 14295916693) (lf 14295916693)) (lf 16577880247)) (node (node (lf 1187857) (lf 1008913530189774888) (lf 1187857) (lf 1187857)) (node (lf 1387141674337452052) (lf 7600842279266732589100) (lf 1387141674337452052) (lf 1387141674337452052)) (node (lf 139103322218709) (lf 1062970465587028060) (lf 139103322218709) (lf 139103322218709)) (lf 1056887)) (node (node (lf 10330428900450345598984) (lf 1080977171206242382) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 8389107771) (lf 13825065032) (lf 8389107771) (lf 8389107771)) (node (lf 7986798631) (lf 9932406804) (lf 7986798631) (lf 7986798631)) (lf 3326229)) (node (node (lf 1319055) (lf 819747494782369816) (lf 1319055) (lf 1319055)) (node (lf 40136939708425) (lf 990866691188293640) (lf 40136939708425) (lf 40136939708425)) (node (lf 1135039063399415980) (lf 115460130095146) (lf 1135039063399415980) (lf 1135039063399415980)) (lf 3440975)))) (node (node (node (node (lf 1138823) (lf 3490145) (lf 1138823) (lf 1138823)) (node (lf 6509830169) (lf 1135002771930857496) (lf 6509830169) (lf 6509830169)) (node (lf 13893198023) (lf 12819005460) (lf 13893198023) (lf 13893198023)) (node (lf 1657395039200723052) (lf 107764756545596) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 13624254603) (lf 107214597963800) (lf 13624254603) (lf 13624254603)) (node (lf 59926403915789) (lf 7600833269868454576168) (lf 59926403915789) (lf 59926403915789)) (node (lf 15101255893) (lf 860290894866645042) (lf 15101255893) (lf 15101255893)) (lf 16712016057)) (node (node (lf 3422773267) (lf 837769597188259894) (lf 3422773267) (lf 3422773267)) (node (lf 8120639543) (lf 117659287601196) (lf 8120639543) (lf 8120639543)) (node (lf 1585337444088922144) (lf 9127116808) (lf 1585337444088922144) (lf 1585337444088922144)) (lf 2023647)) (node (node (lf 51129237069837) (lf 1135030264486920288) (lf 51129237069837) (lf 51129237069837)) (node (lf 138551150198940) (lf 119860592590926) (lf 138551150198940) (lf 138551150198940)) (node (lf 136904835915945) (lf 8560181044298291658772) (lf 136904835915945) (lf 136904835915945)) (lf 3326247))) (node (node (node (lf 2483134469) (lf 3482023) (lf 2483134469) (lf 2483134469)) (node (lf 30239724216359) (lf 15033171992) (lf 30239724216359) (lf 30239724216359)) (node (lf 16107962512) (lf 1044940126843371540) (lf 16107962512) (lf 16107962512)) (node (lf 1990835) (lf 120959835799626) (lf 1990835) (lf 1990835))) (node (node (lf 95117487743115) (lf 819744752848519196) (lf 95117487743115) (lf 95117487743115)) (node (lf 61026049810471) (lf 9297978760649094119464) (lf 61026049810471) (lf 61026049810471)) (node (lf 138003542139083) (lf 909832140437930040) (lf 138003542139083) (lf 138003542139083)) (lf 16846315739)) (node (node (lf 46731190542357) (lf 1080966176089964602) (lf 46731190542357) (lf 46731190542357)) (node (lf 16644513974) (lf 9298276000423524368428) (lf 16644513974) (lf 16644513974)) (node (lf 1876131) (lf 8560117987306438590472) (lf 1876131) (lf 1876131)) (lf 17249050873)) (node (node (lf 103914654638229) (lf 7600833256674315042832) (lf 103914654638229) (lf 103914654638229)) (node (lf 1614019) (lf 131956428636256) (lf 1614019) (lf 1614019)) (node (lf 16846266603) (lf 15570108452) (lf 16846266603) (lf 16846266603)) (lf 3359035))) (node (node (node (lf 9597689991) (lf 3359103) (lf 9597689991) (lf 9597689991)) (node (lf 12349415560) (lf 9297915703657241051164) (lf 12349415560) (lf 12349415560)) (node (lf 8929206032956583854226) (lf 127550328922148) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 136355684057300) (lf 8117450199120411656248) (lf 136355684057300) (lf 136355684057300))) (node (node (lf 5301739535) (lf 837761900606865448) (lf 5301739535) (lf 5301739535)) (node (lf 1089971177395601554) (lf 119858042454056) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 53332555767837) (lf 1044943972181205062) (lf 53332555767837) (lf 53332555767837)) (lf 139105067180253)) (node (node (lf 5838921751) (lf 14362894422) (lf 5838921751) (lf 5838921751)) (node (lf 138001260109995) (lf 116560447045686) (lf 138001260109995) (lf 138001260109995)) (node (lf 7315693605) (lf 101164465455116) (lf 7315693605) (lf 7315693605)) (lf 3326217)) (node (node (lf 270359) (lf 136349106503696) (lf 270359) (lf 270359)) (node (lf 98530627489893313900199942) (lf 9298276037806919712880) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 13429788191944845590572) (lf 15838576678) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 3260741))) (node (node (node (lf 92918464454789) (lf 13087408144) (lf 92918464454789) (lf 92918464454789)) (node (lf 129205167038635) (lf 113260167282716) (lf 129205167038635) (lf 129205167038635)) (node (lf 14295802005) (lf 12617244732) (lf 14295802005) (lf 14295802005)) (lf 9150697582724241866934)) (node (node (lf 10035172900632860393480) (lf 819749701120606252) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 65424633258023) (lf 6863008545114027376684) (lf 65424633258023) (lf 65424633258023)) (node (lf 1135030266232520916) (lf 6789032397843495747592) (lf 1135030266232520916) (lf 1135030266232520916)) (lf 1007727)) (node (node (lf 6107144219) (lf 1080980471888609364) (lf 6107144219) (lf 6107144219)) (node (lf 68723570860077) (lf 15033172040) (lf 68723570860077) (lf 68723570860077)) (node (lf 15638257863) (lf 101165002326036) (lf 15638257863) (lf 15638257863)) (lf 3473689)) (node (node (lf 1269903) (lf 954855485616750616) (lf 1269903) (lf 1269903)) (node (lf 12175328519692063694914) (lf 1004384090159480844) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 7584211023) (lf 6936804527508742930474) (lf 7584211023) (lf 7584211023)) (lf 3195219)))) (node (node (node (node (lf 1204363) (lf 3178857) (lf 1204363) (lf 1204363)) (node (lf 10805813393) (lf 1116992771199516696) (lf 10805813393) (lf 10805813393)) (node (lf 13893165199) (lf 801722103908155412) (lf 13893165199) (lf 13893165199)) (node (lf 16175194345) (lf 120958896275516) (lf 16175194345) (lf 16175194345))) (node (node (lf 13624369291) (lf 548888) (lf 13624369291) (lf 13624369291)) (node (lf 103915460059277) (lf 9150359772062875484200) (lf 103915460059277) (lf 103915460059277)) (node (lf 136354475983060) (lf 891817741525762098) (lf 136354475983060) (lf 136354475983060)) (lf 17249018041)) (node (node (lf 12013707411) (lf 954870335600754742) (lf 12013707411) (lf 12013707411)) (node (lf 66524279136281) (lf 136350985551916) (lf 66524279136281) (lf 66524279136281)) (node (lf 1843361) (lf 93467615510536) (lf 1843361) (lf 1843361)) (lf 9445859000902036996286)) (node (node (lf 51131384569869) (lf 774698303697911824) (lf 51131384569869) (lf 51131384569869)) (node (lf 1564859) (lf 119860995244116) (lf 1564859) (lf 1564859)) (node (lf 136905372803241) (lf 129749620146212) (lf 136905372803241) (lf 136905372803241)) (lf 3326251))) (node (node (node (lf 4630814725) (lf 3375481) (lf 4630814725) (lf 4630814725)) (node (lf 31338833174565) (lf 954876376337989656) (lf 31338833174565) (lf 31338833174565)) (node (lf 102158438002440724053245970) (lf 1062972117538930708) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16846315699) (lf 129756465823826) (lf 16846315699) (lf 16846315699))) (node (node (lf 95118293082253) (lf 10940022812) (lf 95118293082253) (lf 95118293082253)) (node (lf 131403384971407) (lf 11274879016) (lf 131403384971407) (lf 131403384971407)) (node (lf 9224371956933029675210) (lf 882808887433527356) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 16846119099)) (node (node (lf 83418980732527781374738436) (lf 113262784528456) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1531963) (lf 113261375242286) (lf 1531963) (lf 1531963)) (node (lf 1892515) (lf 7748515291257270468616) (lf 1892515) (lf 1892515)) (lf 17249018081)) (node (node (lf 121508719763613) (lf 9664266256) (lf 121508719763613) (lf 121508719763613)) (node (lf 1613893) (lf 138554572243056) (lf 1613893) (lf 1613893)) (node (lf 16040943787) (lf 990893079265738788) (lf 16040943787) (lf 16040943787)) (lf 3522875))) (node (node (node (lf 13355901063) (lf 3539327) (lf 13355901063) (lf 13355901063)) (node (lf 127555698237576) (lf 94568469331996) (lf 127555698237576) (lf 127555698237576)) (node (lf 51132995624981) (lf 107758515421222) (lf 51132995624981) (lf 51132995624981)) (node (lf 8121147479) (lf 7305793462074738245692) (lf 8121147479) (lf 8121147479))) (node (node (lf 11745239183) (lf 11275624488) (lf 11745239183) (lf 11745239183)) (node (lf 3825623061) (lf 138549740404776) (lf 3825623061) (lf 3825623061)) (node (lf 12839366271999406669852) (lf 1044946171204460618) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 17249050813)) (node (node (lf 14429642887) (lf 15033983072) (lf 14429642887) (lf 14429642887)) (node (lf 9224227824150620029098) (lf 9298276005921082507318) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 15638241477) (lf 115458116829196) (lf 15638241477) (lf 15638241477)) (lf 3293453)) (node (node (lf 221199) (lf 9298239956233342550032) (lf 221199) (lf 221199)) (node (lf 118211393151111) (lf 12818907144) (lf 118211393151111) (lf 118211393151111)) (node (lf 139104127639725) (lf 891820483057057830) (lf 139104127639725) (lf 139104127639725)) (lf 3211591))) (node (node (node (lf 92368171745412) (lf 981891930814890000) (lf 92368171745412) (lf 92368171745412)) (node (lf 8633859947400709554314) (lf 123155772080156) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1761367) (lf 13288333382) (lf 1761367) (lf 1761367)) (lf 1693419988264484920)) (node (node (lf 1224996691971768328) (lf 13087637548) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 101717107957911) (lf 9297978762848117375020) (lf 101717107957911) (lf 101717107957911)) (node (lf 1135030266232471708) (lf 7231790284410349322248) (lf 1135030266232471708) (lf 1135030266232471708)) (lf 909407)) (node (node (lf 10537361547) (lf 1080981571400237142) (lf 10537361547) (lf 10537361547)) (node (lf 1024061) (lf 954876376337989704) (lf 1024061) (lf 1024061)) (node (lf 1908841) (lf 111060607123476) (lf 1908841) (lf 1908841)) (lf 3490077)) (node (node (lf 1564823) (lf 1134999473395925016) (lf 1564823) (lf 1564823)) (node (lf 99740291233317385788735498) (lf 12818939916) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16175194343) (lf 103366038880306) (lf 16175194343) (lf 16175194343)) (lf 3424599))))) (node (node (node (node (node (lf 155659) (lf 3277149) (lf 155659) (lf 155659)) (node (lf 1318945) (lf 927836086473162776) (lf 1318945) (lf 1318945)) (node (lf 1053962173196812426) (lf 1004413776973873164) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16040911055) (lf 107764488110136) (lf 16040911055) (lf 16040911055))) (node (node (lf 2885787659) (lf 89620666875928) (lf 2885787659) (lf 2885787659)) (node (lf 24741897609229) (lf 8265096193911231774748) (lf 24741897609229) (lf 24741897609229)) (node (lf 16577650899) (lf 14765514844) (lf 16577650899) (lf 16577650899)) (lf 16712130745)) (node (node (lf 9731940489) (lf 1116987276527599660) (lf 9731940489) (lf 9731940489)) (node (lf 1107989974287311026) (lf 11543314476) (lf 1107989974287311026) (lf 1107989974287311026)) (node (lf 778319) (lf 74769341120520) (lf 778319) (lf 778319)) (lf 2105567)) (node (node (lf 12550627467) (lf 1080983770423492698) (lf 12550627467) (lf 12550627467)) (node (lf 8389107741) (lf 1135024762163740744) (lf 8389107741) (lf 8389107741)) (node (lf 66528037642281) (lf 6936804515414115024916) (lf 66528037642281) (lf 66528037642281)) (lf 3178789))) (node (node (node (lf 7158066364012550996100) (lf 3309933) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 319523) (lf 123151745351704) (lf 319523) (lf 319523)) (node (lf 16174932113) (lf 882786897200971796) (lf 16174932113) (lf 16174932113)) (node (lf 1153054011731837160) (lf 115461874925636) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 24740957921293) (lf 119859854393368) (lf 24740957921293) (lf 24740957921293)) (node (lf 129754989961386) (lf 7600842277067709333544) (lf 129754989961386) (lf 129754989961386)) (node (lf 16644833492) (lf 1044940128856637490) (lf 16644833492) (lf 16644833492)) (lf 8389615707)) (node (node (lf 14161240211) (lf 1135007172595253302) (lf 14161240211) (lf 14161240211)) (node (lf 8120639513) (lf 9298086849239174463532) (lf 8120639513) (lf 8120639513)) (node (lf 942183) (lf 108860778528776) (lf 942183) (lf 942183)) (lf 1056893)) (node (node (lf 86322065875085) (lf 756683907067609104) (lf 86322065875085) (lf 86322065875085)) (node (lf 1441222253529727008) (lf 119861129461846) (lf 1441222253529727008) (lf 1441222253529727008)) (node (lf 1117024664621465768) (lf 12348489764) (lf 1117024664621465768) (lf 1117024664621465768)) (lf 3457327))) (node (node (node (lf 13221601413) (lf 3187075) (lf 13221601413) (lf 13221601413)) (node (lf 57727112241161) (lf 1135024762163740696) (lf 57727112241161) (lf 57727112241161)) (node (lf 118211795902611) (lf 107758515421220) (lf 118211795902611) (lf 118211795902611)) (node (lf 16980582629) (lf 7231970454783723536440) (lf 16980582629) (lf 16980582629))) (node (node (lf 774704907479523466) (lf 1008913529384468508) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 1071961176664260750) (lf 1008898681950765096) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1810525) (lf 891820484734795844) (lf 1810525) (lf 1810525)) (lf 14020102025499227553884)) (node (node (lf 116558702747794) (lf 123156241842248) (lf 116558702747794) (lf 116558702747794)) (node (lf 103916399648939) (lf 8265069182209072152622) (lf 103916399648939) (lf 103916399648939)) (node (lf 1990819) (lf 9395535884) (lf 1990819) (lf 1990819)) (lf 3219847)) (node (node (lf 6936696433977169445004) (lf 1116971880478736400) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 125358554259650) (lf 8265123242996786741326) (lf 125358554259650) (lf 125358554259650)) (node (lf 1941613) (lf 1062957271447273508) (lf 1941613) (lf 1941613)) (lf 3473729))) (node (node (node (lf 22541666230281) (lf 756694357259911184) (lf 22541666230281) (lf 22541666230281)) (node (lf 90068884478223274941366282) (lf 102265050841116) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1745107) (lf 860288695306485802) (lf 1745107) (lf 1745107)) (node (lf 16712130775) (lf 7748542346939895201862) (lf 16712130775) (lf 16712130775))) (node (node (lf 13892706439) (lf 963877533915988008) (lf 13892706439) (lf 13892706439)) (node (lf 4094107669) (lf 9298167911833444024360) (lf 4094107669) (lf 4094107669)) (node (lf 139103053766869) (lf 1062964968028889170) (lf 139103053766869) (lf 139103053766869)) (lf 16980353213)) (node (node (lf 10330320810210796666888) (lf 954876383787122766) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 499771) (lf 138550948364346) (lf 499771) (lf 499771)) (node (lf 7449944167) (lf 8117396131735627300876) (lf 7449944167) (lf 7449944167)) (lf 3457297)) (node (node (lf 10551960966120767406094) (lf 954848888546885656) (lf 10551960966120767406094) (lf 10551960966120767406094)) (node (lf 1035945575395639430) (lf 891787499385962504) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1135039063399416036) (lf 107763548586026) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 3260747)))) (node (node (node (node (lf 1204357) (lf 3408225) (lf 1204357) (lf 1204357)) (node (lf 6509830173) (lf 1135001672419213336) (lf 6509830173) (lf 6509830173)) (node (lf 12322920488879339945998) (lf 122605478903828) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 1974385) (lf 120958627840056) (lf 1974385) (lf 1974385))) (node (node (lf 9597722763) (lf 94568939094040) (lf 9597722763) (lf 9597722763)) (node (lf 59926403964941) (lf 6862963506918730334248) (lf 59926403964941) (lf 59926403964941)) (node (lf 16577650839) (lf 15570108511) (lf 16577650839) (lf 16577650839)) (lf 17249018089)) (node (node (lf 1204243) (lf 13087653934) (lf 1204243) (lf 1204243)) (node (lf 1515577) (lf 1135001672419442732) (lf 1515577) (lf 1515577)) (node (lf 1827023) (lf 891787497707962376) (lf 1827023) (lf 1827023)) (lf 2056415)) (node (node (lf 1286173) (lf 1117015863829921888) (lf 1286173) (lf 1286173)) (node (lf 139100905906333) (lf 1135043453861691464) (lf 139100905906333) (lf 139100905906333)) (node (lf 108807751456828358694338600) (lf 7748515297854340235284) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3326245))) (node (node (node (lf 2483101701) (lf 3408241) (lf 2483101701) (lf 2483101701)) (node (lf 1466531) (lf 14227767320) (lf 1466531) (lf 1466531)) (node (lf 16107815056) (lf 945837291984273428) (lf 16107815056) (lf 16107815056)) (node (lf 2023667) (lf 120959567364166) (lf 2023667) (lf 2023667))) (node (node (lf 9887652997285959254020) (lf 131954482479128) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 129754989961356) (lf 100066832859176) (lf 129754989961356) (lf 129754989961356)) (node (lf 51133398212635) (lf 891817741928415288) (lf 51133398212635) (lf 51133398212635)) (lf 16980599019)) (node (node (lf 46730922074131) (lf 13087752250) (lf 46730922074131) (lf 46730922074131)) (node (lf 136901614297257) (lf 9150593961442522431532) (lf 136901614297257) (lf 136901614297257)) (node (lf 1925349) (lf 7231952413996934955016) (lf 1925349) (lf 1925349)) (lf 8657969249)) (node (node (lf 121506572230797) (lf 6420241635954756255760) (lf 121506572230797) (lf 121506572230797)) (node (lf 581699) (lf 123159932829786) (lf 581699) (lf 581699)) (node (lf 7315742763) (lf 13556596772) (lf 7315742763) (lf 7315742763)) (lf 3359031))) (node (node (node (lf 2617319431) (lf 3416479) (lf 2617319431) (lf 2617319431)) (node (lf 57728185999369) (lf 92369446043676) (lf 57728185999369) (lf 57728185999369)) (node (lf 8929206034056162730178) (lf 115455096930340) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 1135043461781422292) (lf 8707709980683172020280) (lf 1135043461781422292) (lf 1135043461781422292))) (node (node (lf 1140973579) (lf 783718705078321192) (lf 1140973579) (lf 1140973579)) (node (lf 102816619585683) (lf 113260972589096) (lf 102816619585683) (lf 102816619585683)) (node (lf 51133398294557) (lf 909835982755938374) (lf 51133398294557) (lf 51133398294557)) (lf 16980599021)) (node (node (lf 1237015) (lf 13825761358) (lf 1237015) (lf 1237015)) (node (lf 138001394393259) (lf 9150539919346505515054) (lf 138001394393259) (lf 138001394393259)) (node (lf 7047258181) (lf 93467883945996) (lf 7047258181) (lf 7047258181)) (lf 3350935)) (node (node (lf 8117414155484147122316) (lf 117657408552976) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1630279) (lf 8265123247394833252438) (lf 1630279) (lf 1630279)) (node (lf 110016824881924623630630956) (lf 12348489766) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (lf 3178821))) (node (node (node (lf 79791760605864921497911300) (lf 837759150552727568) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 96218878664843) (lf 10469572636) (lf 96218878664843) (lf 96218878664843)) (node (lf 1810645) (lf 12819300408) (lf 1810645) (lf 1810645)) (lf 16577781975)) (node (node (lf 9346855575561) (lf 1080956280485314600) (lf 9346855575561) (lf 9346855575561)) (node (lf 1499191) (lf 8264925065921484406828) (lf 1499191) (lf 1499191)) (node (lf 123709890928797) (lf 1062977062656868447) (lf 123709890928797) (lf 123709890928797)) (lf 1056879)) (node (node (lf 10330428900450345582600) (lf 1080977173353726030) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 4094124077) (lf 14227767368) (lf 4094124077) (lf 4094124077)) (node (lf 6912794663) (lf 1062930883167944724) (lf 6912794663) (lf 6912794663)) (lf 3375385)) (node (node (lf 1564833) (lf 92363808899096) (lf 1564833) (lf 1564833)) (node (lf 57729259986953) (lf 1044909887320743944) (lf 57729259986953) (lf 57729259986953)) (node (lf 1135037413930598572) (lf 120957688315946) (lf 1135037413930598572) (lf 1135037413930598572)) (lf 3457359)))) (node (node (node (node (lf 1204359) (lf 3514795) (lf 1204359) (lf 1204359)) (node (lf 270353) (lf 100060390408216) (lf 270353) (lf 270353)) (node (lf 16040714443) (lf 9932890132) (lf 16040714443) (lf 16040714443)) (node (lf 1657395039200723048) (lf 108864268189756) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 11476787339) (lf 13086818328) (lf 11476787339) (lf 11476787339)) (node (lf 59927477723149) (lf 7822194198753371848744) (lf 59927477723149) (lf 59927477723149)) (node (lf 16711868629) (lf 1004406082942500914) (lf 16711868629) (lf 16711868629)) (lf 2039993)) (node (node (lf 5570453523) (lf 878304194132918326) (lf 5570453523) (lf 5570453523)) (node (lf 3825655849) (lf 119858310889516) (lf 3825655849) (lf 3825655849)) (node (lf 1843421) (lf 828737101985267720) (lf 1843421) (lf 1843421)) (lf 2023615)) (node (node (lf 33537050976269) (lf 1117024662070427760) (lf 33537050976269) (lf 33537050976269)) (node (lf 1135011022429847708) (lf 123159127523406) (lf 1135011022429847708) (lf 1135011022429847708)) (node (lf 136905372803301) (lf 7748542319452104507412) (lf 136905372803301) (lf 136905372803301)) (lf 3424553))) (node (node (node (lf 4630618117) (lf 3506545) (lf 4630618117) (lf 4630618117)) (node (lf 88859811084653856798556166) (lf 16107044888) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 50033618231379) (lf 1044916484390510612) (lf 50033618231379) (lf 50033618231379)) (node (lf 16577880275) (lf 127556905664586) (lf 16577880275) (lf 16577880275))) (node (node (lf 95118293049483) (lf 878301993364799516) (lf 95118293049483) (lf 95118293049483)) (node (lf 1360112928808026126) (lf 102265856147496) (lf 1360112928808026126) (lf 1360112928808026126)) (node (lf 138003542139035) (lf 909828286174543928) (lf 138003542139035) (lf 138003542139035)) (lf 16846315707)) (node (node (lf 46730922074117) (lf 1116994973108994106) (lf 46730922074117) (lf 46730922074117)) (node (lf 136351858475176) (lf 11677532206) (lf 136351858475176) (lf 136351858475176)) (node (lf 1925351) (lf 7231970428395444469768) (lf 1925351) (lf 1925351)) (lf 17249050865)) (node (node (lf 121506840682645) (lf 8264916043329066860560) (lf 121506840682645) (lf 121506840682645)) (node (lf 1630403) (lf 136354475212896) (lf 1630403) (lf 1630403)) (node (lf 15906726091) (lf 15838576676) (lf 15906726091) (lf 15906726091)) (lf 3391803))) (node (node (node (lf 10134560903) (lf 3383707) (lf 10134560903) (lf 10134560903)) (node (lf 15570763945) (lf 6715389547731715719196) (lf 15570763945) (lf 15570763945)) (node (lf 8929206034056095482002) (lf 129757338239012) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 138554707312852) (lf 8560172056890246201400) (lf 138554707312852) (lf 138554707312852))) (node (node (lf 5301985295) (lf 92369916067880) (lf 5301985295) (lf 5301985295)) (node (lf 1089973376418857106) (lf 123156577386536) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 68725987057693) (lf 1062958370959122502) (lf 68725987057693) (lf 68725987057693)) (lf 139105067180221)) (node (node (lf 12282159251) (lf 14631067738) (lf 12282159251) (lf 12282159251)) (node (lf 138001260109979) (lf 123157516910646) (lf 138001260109979) (lf 138001260109979)) (node (lf 6778560549) (lf 103363488743436) (lf 6778560549) (lf 6778560549)) (lf 3178765)) (node (node (lf 270351) (lf 138548129792016) (lf 270351) (lf 270351)) (node (lf 98531217821732469624815622) (lf 666607518017028104) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 13429788193594314358828) (lf 846777889042399270) (lf 13429788193594314358828) (lf 13429788193594314358828)) (lf 3293509))) (node (node (node (lf 756683911430455428) (lf 954870333050617872) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 129204227498123) (lf 116558702215196) (lf 129204227498123) (lf 129204227498123)) (node (lf 1745045) (lf 13154902084) (lf 1745045) (lf 1745045)) (lf 2039929)) (node (node (lf 1224988445433233416) (lf 837764099630121004) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 65424633159703) (lf 100067101294636) (lf 65424633159703) (lf 65424633159703)) (node (lf 1008927827197329564) (lf 8559919828922833928200) (lf 1008927827197329564) (lf 1008927827197329564)) (lf 1007711)) (node (node (lf 3959644179) (lf 981902379597906006) (lf 3959644179) (lf 3959644179)) (node (lf 68723570860061) (lf 16107044936) (lf 68723570860061) (lf 68723570860061)) (node (lf 16040911047) (lf 103364025614356) (lf 16040911047) (lf 16040911047)) (lf 3490073)) (node (node (lf 1564827) (lf 981877083783626776) (lf 1564827) (lf 1564827)) (node (lf 12175256455500754599946) (lf 105012755988492) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 7584210991) (lf 8707691958588081111082) (lf 7584210991) (lf 7584210991)) (lf 3227987)))) (node (node (node (node (lf 1335435) (lf 3211625) (lf 1335435) (lf 1335435)) (node (lf 15100813469) (lf 1135007169977434136) (lf 15100813469) (lf 15100813469)) (node (lf 16040714383) (lf 860288693830090772) (lf 16040714383) (lf 16040714383)) (node (lf 141303419347177) (lf 127555966140476) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 13624500363) (lf 1597464) (lf 13624500363) (lf 13624500363)) (node (lf 130304812884139) (lf 9297933724652820332584) (lf 130304812884139) (lf 130304812884139)) (node (lf 15034138836) (lf 1004413779524010034) (lf 15034138836) (lf 15034138836)) (lf 16712016057)) (node (node (lf 14161191059) (lf 981884785264377910) (lf 14161191059) (lf 14161191059)) (node (lf 466985) (lf 138550008840236) (lf 466985) (lf 466985)) (node (lf 843877) (lf 97865662087176) (lf 843877) (lf 843877)) (lf 2105473)) (node (node (lf 85835946946058649289785356) (lf 9663873040) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 1564855) (lf 123159530176596) (lf 1564855) (lf 1564855)) (node (lf 1117024664621465828) (lf 11408850980) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3391789))) (node (node (node (lf 9463472261) (lf 3424633) (lf 9463472261) (lf 9463472261)) (node (lf 22542605918217) (lf 1135020364117164056) (lf 22542605918217) (lf 22542605918217)) (node (lf 102158438020455122562727954) (lf 12818104356) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16309182643) (lf 127558113624156) (lf 16309182643) (lf 16309182643))) (node (node (lf 95118293049477) (lf 13087506460) (lf 95118293049477) (lf 95118293049477)) (node (lf 104465350082702) (lf 927833887450136616) (lf 104465350082702) (lf 104465350082702)) (node (lf 8191345281055680184474) (lf 891816086688284732) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 9298289549712696230074)) (node (node (lf 117108525670547) (lf 116559171977288) (lf 117108525670547) (lf 117108525670547)) (node (lf 32439015923739) (lf 116559910174766) (lf 32439015923739) (lf 32439015923739)) (node (lf 1990891) (lf 8117450172732132589576) (lf 1990891) (lf 1990891)) (lf 17248952545)) (node (node (lf 103914386137229) (lf 954842291477479440) (lf 103914386137229) (lf 103914386137229)) (node (lf 11953868501719538221060) (lf 138555109113976) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 16846250187) (lf 1062950674377408548) (lf 16846250187) (lf 16846250187)) (lf 3350935))) (node (node (node (lf 891795199122014343) (lf 89619861536784) (lf 891795199122014343) (lf 891795199122014343)) (node (lf 127555698237576) (lf 7822194192156302082076) (lf 127555698237576) (lf 127555698237576)) (node (lf 46734814781461) (lf 127550328922150) (lf 46734814781461) (lf 46734814781461)) (node (lf 8121147447) (lf 8560172059089269456956) (lf 8121147447) (lf 8121147447))) (node (node (lf 13892722831) (lf 11274838056) (lf 13892722831) (lf 13892722831)) (node (lf 4094058533) (lf 7822347321140702724136) (lf 4094058533) (lf 4094058533)) (node (lf 12839492374438441861148) (lf 1062960569982378058) (lf 12839492374438441861148) (lf 12839492374438441861148)) (lf 141304224653533)) (node (node (lf 14429905047) (lf 16107462768) (lf 14429905047) (lf 14429905047)) (node (lf 9224227824150620029082) (lf 12482838586) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1941733) (lf 120955675049996) (lf 1941733) (lf 1941733)) (lf 3326221)) (node (node (lf 778267) (lf 9298275985030361579536) (lf 778267) (lf 778267)) (node (lf 127007486173319) (lf 801715506838388744) (lf 127007486173319) (lf 127007486173319)) (node (lf 139104396091621) (lf 1044942872669356070) (lf 139104396091621) (lf 139104396091621)) (lf 3293511))) (node (node (node (lf 92368641532038) (lf 1008895936393117712) (lf 92368641532038) (lf 92368641532038)) (node (lf 8633913990596238000266) (lf 131951865233436) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 65426780905495) (lf 13557555274) (lf 65426780905495) (lf 65426780905495)) (lf 13872528070710259417144)) (node (node (lf 79724190736521) (lf 981879287706239020) (lf 79724190736521) (lf 79724190736521)) (node (lf 135802102669491) (lf 102266124582956) (lf 135802102669491) (lf 135802102669491)) (node (lf 1826911) (lf 7305577260705321746440) (lf 1826911) (lf 1826911)) (lf 14093889000144529899614)) (node (node (lf 12550643867) (lf 1135024766928781398) (lf 12550643867) (lf 12550643867)) (node (lf 4094009373) (lf 963886874261880904) (lf 4094009373) (lf 4094009373)) (node (lf 62129454243913) (lf 115458653700116) (lf 62129454243913) (lf 62129454243913)) (lf 3522845)) (node (node (lf 1826967) (lf 783720896249823256) (lf 1826967) (lf 1826967)) (node (lf 120410416439435) (lf 9396019212) (lf 120410416439435) (lf 120410416439435)) (node (lf 16175194319) (lf 107764085456946) (lf 16175194319) (lf 16175194319)) (lf 3473751))))))
set_option maxRecDepth 524288 in
private def p28005 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x206c29541e78f0a079a3c0c78303cd1d2e3c081e680131d2c00447498e9200223a1c7430011120628284808907141424144138a0e104a208c50708210fde1d883f687f70ec41fd43f587620fd221fc3b3087d144e28085129eab086c7aa4f4d873a3d320a3c50b028d2ace1168ab29e770e7479d4f4387763d0a76cc7331db13bce1dc8ef29def18fc77b4edf87723b7a75dc0591d753a9e1178ea69dd30ee47744ecd875e3b321e5c3b5079505361d0814c9ed3011c7464e99873a3a62741c4eb1d050b061d082c08843143c2104279845a09e213ec22d04f909ee116827a897b142c25e43c9876a0f221e3c3b5078d10261dc840888070ee4201440187721002183c39f060d0c2e1cf830a861b0e7c186444f8776113a1b1c39d06c50d761ce835c86b70e741ad427f845a09fa168c22f05a10b5611782d488af0eec22b4451877611421f3c3b707cd124e2868492860b0e7c1824309873e0c2216cc22f05b10b4e11782d285af08bc16b4281845a0a021f4c3b707d10f961db83e487c30edc1f043e3876e0f8a202c3b90809101e1dc840688ab0eec22a44c58a161312260c50b098112fe28584be8987142c2614e75877239d279fc3bb1e7d3cbe1168f2e9d9f08bc7674eb1873e3ac223dc04708f50f3602483cc9ecf156c3284f6590221dce42087729ec700ec1e14f6188ee194a7afc5390ca11e5e42087969003205c40047b190821ec27aec6010c4d3d6e0338d209eb317642ef85489eaf0394070802687870eb41e14f558a021ccc2894f539b0238740cb8d5e9e6f3cdc4f7831915593cde1948f369ea30e8406e814c9e9f05cc0d0477f8f9a1dfa7a2c21b1e893d36359835c8a2b140428a4f4b8bfa17ec2a44f49902220fe420883e9e8f0cac4f6c32d063627b250ec0bd039d27ee50e89fa9e8b140439985131dba0ea2559c3b90b8615221afc39d06bd1e763df879c943b0ca418c8ab293f7287418b89fa9e87047c22a4f418026006c03b4f3f8a1614342274f3d852e351a229c3bb023e114a79dc6b306bd3b4e39b8ed29e730eec2294f37862e285a410c8210ea7202c3a94f35876e15d41f2462b81a60aea2b6c56d0c560bd429582390e9e206a1b0c39d06c13cce1ce86b306c13cc60bf81cc9e5f170c04f827e9e5b1c8436542c587420b1278ecf1d1e453cae6a78d57051a358a794c54f0b1d3c9e1608f258c1218142a443bf875a0efa791c229010e09a2790c9bd14de029c5834799851e1e6278fc3f10a9e0f0a78ec7f90ead3c6e39186ca9e330e74318863506c53c5e01b8f158aa60f123ccc5530b5e0eb41148087006e09a43cc83c48faf202c3eb4f138d2e0cea788c55f0dca1942787c46f0ca53c363ec876d8f7e1db2785c5370a721afa784c52f0a621afa783c13b03410b1e388870d0e160c340fd82c69e0b17dc06982b8905f2134427882e9e071c9410d8f0187020ea277fc727074d3bf61d6855307811a6e77587350e391a2e345869b0e393bee58c85cb17713be62a486410bcd3bde09484568ea31d443e84ef580620f02779c09508053bc628685f1004e05ec1024eef8f821e8642b87a09ddb203c3bcc84f0ef13bae35786ad0a91032e52e84cd162d031e063800d01953ba604a84049dcf16fc2028401003e1ad42a44ee583ba03e2771c6b109d61ba2770c5f70c2d3b7e04a84069dbb1f2440ac81710293b6e18b8ed984360eaa76bc6ab02f20d0a76ac39d0d763b4e2fd871c9da3142c1ce86bd0e390f2e02483ca9d9f18fc09482d483a318bc2a486650ca9073e0e781e903a13b362b7805307ad3b2e04d853d0a7614dc1408183004d3b26112806f10931e243a8c8490ea13b1e359871c9d8b174c761c8250f153b063fd88570edd3afe12682249d7b1d143e74ebb8a6614b41f24eb98b5a174275bc5af051e174275ac34d04093ace3e9882590762092757c1b9020a03023ccceaf0f313ac6339815f06111f8e3f18eaf908e1f3a756c7e3108e1e1a755c015001a3aa608380789d4f18f435e82d69d4b1f8c4238756816306640584ea382da19fc750c777102e210a74dc4770101053630082c4828f1ac42604081829a003c0a3407f8102002c03f46998d121a6438e45d787723a6a2e9c5d70a42174a74fce9502853a762d685d49d37170c04f84049d331aec1ae4e978a4a163274ac11b0232081240fc58f0f23207c3c842c387420b0a73cc50f0c1610823cac22f1cf11d3e3a787948fbf202c3ef4e939d261e62416c6ff0c2e215442b882c8fb7211c3f147458e8a1f6a40fc84710391fe642387988e9b1d343fc47478e8e207a3eec7470fb90f361da83cc9d27211c41143cd8ac60f3223dc3b50aba0f2a1e6c47b07990afe1d082be9d230ed41e64e8f908e1e42746c3b507953a2e4098767906a1d9a744c21d017207222f8c15902ba009a2f6c5f10a5e17b2743c15b02ae009a742c50b01be036c0138449098212fc2df84049d071ac40c084c09d03034c07d4e7f83ba1aa41a286cd0f6a215c425465980e601d401346538cb214c43294e7d86460c441908a1c9cf7353c14a8df2960b351c6db828f1b3d2c0e1bc836716062c142648b009cf3047431a82d49cef07ac0f981cc9ceb05f40c08406846707b40fa81cc844b08941194e7392b210dc4aa4e71808a052a737c297051a353a736c28d0526367a735c21b074d) (ReplayFast.packedGroup 6 0x24c13c43d787de15a402883d6a14f121422950a58c5a045c21e50a3823e0522850c5632135427e1ce839f213b18d4169509b80863a3284cc6e507253d0e3198f42a12f17dc30a509586fa3bfa849c6a90f0542463d787c09f531cc410b8fa89f7f3efc112444d8a720f94226508f845a0b02226c44d092518f639d859d0c4d18e631e8638a11b158c7b4508b8c8a193479250898cba19e27f2c0d71fc9421e38187130c4d3b9e26586a70e4a083c42d83871dcd42160c586bd0981420e06c80db004d3e1e7c383aaa1030e2c799507f8ce20c3283ec73320f7086428a42fb8cc2055417d50798f621ee2718ce3107da38aa83bc2491b6941d62658bb0a0e73484708824d1b4d1dee419877aa0cb0c748325071863a054432f82faa0df358414a8db4a0db355414a8da69df73bec5da4ae38b0a2b8a835c15f092541a610a816ca0cf197433d506582a24172091c12702460812831c44309494186210842aa0bf003400a807ca0bb1cac7e3c2151f8d416e005801501914166109837d0e4e0c841d35057873a05fc1024ff780d23fda82ac2871885414e6d48d57050e3792812c155204941461b482631f45413e0da8e94a09b024c8255017a02e0f02825c5b904f93fce1c68ff29f07086c7c1504982fe3cea823c6350ca94116278821f1e613c1e10b8f050e621e843e083aa8b5305d42678f068b4f169c29685a89dcb082c3b4877d1dc9410e6c081bf1abd410607282c49d5f14040a98eaf0a2940d681a818505a140fe2af8650a07b013c11c503b885e409e3059026a07301a40b650359d9e40d416950378b8209fa366c6a70d9940d631e84c0a067010403c50318fde204a817c2cb1dad40b60aa902c9dcf3b9c365502d8a0a198416582f90f661bfa425c26310953bd63928ef4a0573d5c162502987760ee425f502781d20b12812c66105f106563b3819501e93f2e00b81428fdb3f2c3f65023830a08120d1c77f03451e063b98780a0431ed43a58343029e0b24184501f846a0c4c6e7501d84da3cf60748f3ca03702b480cc75f0fb1405e2c790158e8e1f42809c0610afa0972808c7110dd1403e74a8148a01b01047428026a017010c1e450098ee6401e3e283aaa00b04740a450038a5e14fc32a4ffd84e63ff2800c3a903463ffe3be87c89ffb0b3c0134ffb82f605f432c4ef181723bc27eac1731fa93fe60bd817d004d3f561bb8fd49fef05440b64f158b1201ac78a4ff59f8203ea7f9c17f1e653d9628a8f6502dd3fc6381870b0dd13fbe2ea88298ebe20a27f6c7390d661ba27f5c11f08d205227f4c2631bc93f9e335871c9fcb17e420746398c721c727f1c5f905713f863a387889fbf00dc0574fdd80b201e27edc6b109c61ba27ecc3830e4e0ea27ebc0d301f13f5635483449fa716e413d4fd184361ccc28a4fcf8e4e0ea43668fcd90561f0a7e5c7fd09053e4603480fa83bb03340ee8f909f9308640348fc78a2a3d940b64fc5808e0f227d2c7311f493f0e15f82c50c0a09fa7e0c7730ec93efe3c787d89f7b0e9c7b9816c9f773a1c1854fb981ae10427dbc6bd09893ed62f085489f6702ec05a80269f630f443308faf82aa120a7d6c0d508220fbc30b4fab81a63ea61d48f8701f13e9e2fb8fa59f1e3ddc30a477f8efe214a7d1c1790d560d127d0c28105513e7e13082a89dcb3b940d141d383a60d127cec561078d3e6e0c084c29f3317d42074f9780d603ea7bacec30ba939fe7ba861490971aa43668e7f10961e8415c4f9583161af42614f93826a06827c8c34504c20b0a7c7c20d1f113e367c18f8b8f92205428a4f898e620ea27c3c7690f913e1606e82c29f071ccc1d44f8181ba3d1a7bfc55b0b493df641986169ef71ac42614f798bea0f442084f778f9620e27bacf6f0a293dce3bb87c89ee33a1403d4f6f902a20da7b6c76b01f53dae06e826d1e8f18041614f3d8c160b0a793c5f905753c7e2ae83c69e2b03ec3b586169df31d343ea4ef58a261b34773c82b101d3b6e1238db49da71f2440a8f548f33384c6f18e070f323552757c74b10193a1602a8057040916862ac85a09d03079c40d49fb81f218543b5c76b1071217606a80fa90b71c9426b85129033180416047bd8f7a206242cc1290c7e0b5a42bc0d91d0921562af8ef88adb089c2b6484f87423c9a058c033016121360188f1e908f1abc769484185263cf241dcf4713f520d61d68f14902f0eb477a480b8e663b6a3f8c03f1d5d1f361dc8ee684d308a4134426b845209aa133c22904cd0ff61d883fc87a7085c74043af875e0f4a1ebc3af07ad08e61138238846f089c11b43f987620fe21e0c3ad07810f161d683c4887b0ecc21e43d5875e0f521ecc3af07b110e61d9843888830ecc220443b876610ea207c507081d1f2e3e687ca8f7b1f343de47b38f9a1eca3b5c7cd0ed5079e40b81e68efb205c3be47bf902e1fc23b4c8170ed11dde40b87768f1f1efc3c7475f8f7e1d7a3aac7bf0ea91d76405875c906720d441947ef906a1fba3d3c8350f4d1eb642087ac8ffb21043fe482b909e21323dbc84f0f6d1eae42787aa8f3f213c3cf478390ae1e0a3a5c8570e951fee42b87fa8fd7215c3f547b590ae1ed23d7c8570f5d201e4158806900b20ec402475990761d623a1c8470e851fce42387f28dff217437f481b90b61bfa3c2c8590dfd1e0e42a86fe8a57)) (q (ReplayFast.packedGroup 6 0xe4c1cd920182fe0d8a8d1c54f2345099e04385af04cd3f0e7e18278a3ff01040a451fd8ae215cc38e51f789d247da8fdc65f05f147e6049808f058547de22191f2a3eb007400781090376030a8f9c181098147c60218078a3df01741f151ed83e607ac0e4444d802e056422651eb8b6615642a451e98aee0f928f3c05b04094796030907320ef093c83b51e387463bbc31551e1843a036c1024de187e20fb46f051df987e08fc5ee51dd83f207dc8edc63905ad476628780df040941ae1098168914b119c83548a3914622942a4499b841a085c109899a8fef20143fb4d99886e133c6cc51d785960bb27d6c5f501aa1f243e387690f7e20cc7d680faa3ab180c2a451d38b961c8c30a51d1812609fa811c50b2045473e39590669ec70fac7b151cd8a1a142c2668ba6a397143453c44578a1a142c3198456a3930d940e351c78c6a19428aec46f09ed448e255915d224543be01690eea38b1e3411251c38c920e6a8e0c53f0a6217ba8dfc09304f946f608e91bb837e46e623b8e70a36f06fc73851b58eaa1f828acc45b22b1301e01e83c097f72fec8c28c06a3671d1476651b188ee463a8d7c1bf073546b619091ab82d246a67b983a699d345f46424ce199c212ac67451a788ce3cfa80ad0151e5131ae14a828718d5469680c80aea3470fc440b4ebf8aa23afa8d0c551044944261f89108a33f16e413f4ed384361ccc76983aaa33b2a042668bb6a337153c1f8824d0b1d00261d88c95022e00228ccc5090a16133c26a8bae992b12ac64a5197852a303a8cac6352327047416b5191851e42e480c88348f0b20fc3c240098e9a00228c7c5090a1a127a8c6cf490cfd462e0b4877310221452883c52d220d46262b08f68a30f14fc22b51858a16143c04f85c308113c3631a82d6876700cc08983b308be3c3478b51838a16143c2018401001a14bc7485181907e19fa7e6cfcd0d9145fe1a38392a2fb14342858ef6a2f713345195179807a3efc1e25177861a0cd223ac04908ea05228bac4cb14753f8e06b8fe2975b14342858ba709962eb2786cf0d027945ce1c786e8a2e33df41d54f6f9ede185a3acd01922951d263ac8748a2df1cc41d24f7d9efa1f1a8b6c21b0e661a9c265837d212a45ae7e686ca98070b8c6014f3f8c663cfa77bc3bb1ded45a6285850f22cf16dc200516580b20f8a8b1c5ad0ba3154c2e84ec78e6e3b1a8b0d0150b19442e091910aa2bf18842f351238112448a8aec529087d456e35884bca2b312ac5ce51578b720a7c2f751558b7217aa8a9c5b7080945462e18406a29f0e3c157514d8a2e10aa8a5c089015902160428742a293129c8a0873b0e39451e27a818109f9451627a84fd228706042625141894e44ee333849ea2730d1c16b43f9811216b41fc512d8b5e0a3c79150458ad640f2800c56907de163a655c47d093d328e339906a99330e34822414b808a052c632c01d0191300660082db18c9324e77c83c498cb42bc6024c258e5a30861d391310cf5307e41e867e98370e7484c4bf39886427c5f98c9905c63092609c01d01892fce6108c43213e304c60082e317e5304e6098c1f1836118489c8ca29873156c31986930ca9307e17190af05b6307a61ac20d2001304e61c8c35182630e41718c6498730a7485e4c358aae00f41ce8c9318360f143ec878f186a0a0c14483930dca30e2649cc9305c60e748968caa994f1b94151913a992b045c64a4c358aae00f461f839f044a0b6c11d8241183e0ccc34a8c3499270a241718557007a30fc1cf83c50fb21e3c11282e90476090464983330d2a329a89cc39d038a1b9c1ca4c958c5a10fa610cc43213e44e464a82e3184144fe371913d8abe195a89ccc43213e44e289dc55f0b6e17ba89cc2df05d6306a89bc5af0ba944d634b8652a2671cb433d83ab22631f2c422512f8e5a0eaa896c6e505460e4a895c0150189435e01f90d6a253003c00e80c28ba30f1475985d0a21f15648874ea9807e3aa2893c03f020e3f72892c2950449448e25583faa2430fac63d4ec39d86174288fc06f1042163288ec5690b19446e413875d21d11e6e3cd875d217144663198f38a22f0e741d09110a22b1a4c2cf511388de42fa3a8c03107861d440375111855e0a942dc8280a21f18842cf510d8d2642fa885c4671e71442612780310fb21f443aa874700e20c7479451078a6e17ba882c0310eaa1f641e047ff8a6e179a3f7c7ef0ffd440e2af864f0a7e179a880c15320ce43fe7508168a1fb16dc77450fb8abe1b8c32750f9873e0cc287bc39f066943d629f8650a1e718cc08f846d1e7143c60058017029143be028816300e143b614082a6a1d7024c14050e9810e02b2873c517086943963a3858ca1c708943c687d7078143861ce83a121bf170c04f8280a1bb14dc20248499092089286dc50701ae079a86cc5b71dbd435e03c90d5802a030a869c0890f1a1d7405750d1882a175a1d7c569075d433e2588edea19b1214865c05907cd432604685b107f5431e2b183c6a18b145c24f50c38c66193a860c5b70bcd15762ae909aa17f145c25345cf904a173a85ec39d074242a262cc39d07423f4a61fcc59187d42ee41480aea173021c05750b788f2070404050b5803a052262dc7590f15316684f8c5905b642bc62d50b38c6642c62ad8654a15f0e7c856c697066942ae0e08e70a153) (ReplayFast.packedGroup 6 0x4c4a991d2310dd14c860af84a4a63f0b2c5ab531d8a7a150c306531b8e5a0e9a98cd31915060db45335319a5460dac5b343e98aee0fa298bc63505a946063969180a62b036c02f4ec9805e3b2292bc72d24ad4c4e2de8280a623156c966530f843a02f4086530d8aee0f827aac1eb1ea94c2e06d930982b6017a97fc52d25fd4c1e1918321147109ce13983948f571eac3e14a6d86ce0dec1be8a6c96d30d9c5b4838714d14c1615482af07120a02981c22d05514c062ac92cca5ff14bc30652fd87da154c9154fff841a0dec96f8fff033d4bee2dd8404a5f3037c21552f78122023c1024eb58e361c6497492c11d694bd6092834905a1016e02d83e4a51719741e8928b09054bce2de827c841f026c10241a5841e0692978c1a701914bbe09d89e8a5db16ec77447ef87a21fbc92152dda5ba1dba975c14f06191dfe35384d102ea1dfa961c72b25854ba62de827a9ddb0dfc09a84cf1dd94b2e19392caa5cf19142534f49863a3d22972c37b0b514b8e399918aa0631b9432b451587a214548188fb8a5c300641f252df841a0dec1d352b789a64ada96ec1750e954b6e29c853f0c193bb61048eed074d3cb609a82130706136477f8eed8f8a1f243b9877d1dd91dfe0d0877f1e594b660a8865f21fd4aae0b482e123f529661bd836714b12bd61b68af494af4a8c52b522d830e09f27a4c21525563d2491652d780c20592916c72b24594afe26c92bea5ab08bc18352d38b7a46fa776ceed02d14b0e9618512a5a30f9465152cf8a2e362a966c5710b3d4b262d985eaa3ab181c8ea52af84224aba939d2730f914a4e0af92c9194546ae19091aa94bf297c94951ab842646aa965c13921fd4b2631f830ca51b0c4494652c78c16180421951ab82660dec8d552c5865e0972916d065202648b2448c88f11221522481c901120615226e4c03f00f9307e6e483ed1b89297e32e87fb183d278e11692248d03297c504813b13c519f634086ed0cf903ae0758204a5872044407883f105619ec3798f2ca583025c13e4a51898a07cc24947ed827229420aac0d702aa1fb295fc6cb0efe068295ec1531f794aee1c0923ea55320fc41592a88fdb0f4433087ec8fdf1fbc20852b988c61312221c4a50886129a95bc37d1cd54ad63e590589bbf37846ef446588ca124a959c38314c1110e2218ca2a56313ac7cd52af80d24a923a4c749015d43fe87f867aa55b17fc21652ab8e5614520d2c3870349297e0998a5ea36b01441eb91b500dd4aa636486f30cf51fb63f68410a54f08748ec52a582a64a4c760cec102d94a8e26b83831cd54a8618d922ca53f0cd412b529d861e095a949c15325254a6e0f9830ca53305448fd5297898612f40c28f38a52b0de491f529387a2197424152918e5e1452947c4e309854a361bd923ea51707842084dc387e20fbc6e15289807a0f12943c05110424472942c06104b14a0e32f831d0cfd4a062be82568f031e040b451a98e663f1a0b5c21302660dec8d4816a9d47197c0a88ea2a4ff1cbc7e3527d86420c445005063a0c6129a93dc56f07b149e600b8078a4ef1c343829275871a1ba2871c03d21c5173e2e7878aa4e71efc2085253824a494a938c20d07063bfa926d24d0219316e01a90e918b608920d1c17503461b32756c13302c9075675683fa82df00e4112416b82de07540b54eed83b606820d2c4d710b63bb40d240e587ca039415f526f94460cb45bc526d88fa1292935c4a7094a118c249526983061962933c72d1f7b084c7de52478122491a932c0950189498e02b8492a4c32294252525f8b962dea92ec18b06c5496e2e58adca4b3013c91547918f221632838c72d042641c292bc21323010e660c581810731495602e848d07cd494e1a482d6a4a3085432f872b0a2a2044927c83f0cf54936110842aa4971c8433d52498e56085428a4afb86460c4457d5247835a0302766c1511f8d1f7e00592468f271e4c3ef8ecca48f02440d680c8a43b182c2175091801a4872838d07121220e9a922c34d04fd4636395918ca3030e9c8c087c4a47b084c91e524387a2120a920c16903b6067a91fc21b24793d560fd810c9cd73d5476e8e6aa47b1ccc7c58e6a90432084037523b820e09528c6d18d0a2948e60af830a94bf04e452f5237882e175a91ac75d229548ce1b38afea46311bc253522f8d2e129a916c65f0cfd48ae018922a8eb300dc3ac8f16a457441403752299e921452913c83f1061489606e82bea4471a7c2d35221953e0db4547521f81260312004c0890011487600a8078a43707a40fa810ca4332c7c1b98afea42f048416a5215820e00fc0625213882e3ba2908c37d153d483e02c83e4a2c345841e0520d8a2e13e28d3c0dd10af0874086422b83ea215a004c22b0011442e8d3910aa4173c941624f65842a3d92757c2151d5d48262dd8406a3c7085c8f14c01a13e3002837d06f1c853fde1088ff69f4f1cc47d34fab842e3eaa8f5c57123d5477609291dca24b00d48924f638a9e3d8a763c39d1d8d481e01b83c49d3b154c74e5205842e3f5a603c557180d099e1478266914b19cc45250a786fe3e3a75fc02f1d7d4116123904488d311a48534fd9841a3f6242dc20f10b53c5e1d68f16909b0eb44264e6b8e6639aa826c2a120993d0e2368f429d07142c7414939a40a24e41b588caa40b0db41c188b8a407))) (q (q (ReplayFast.packedGroup 6 0x140c2d683f4875f141c28283ae87ef02241fb4ef99df24f7a3fbc19927be1fdc26e53e1833213729efc5030a0a044c21d53dd87ee1f6c40153db823e009a1ebc74507ad05de02883d481171fe4045826902ee1d0a884c56b009e1f3c8848e8f20794546320864723a93ed61cf86690e39374e2ed8fb49b871cc46e94d11813e4542687c5970b221522609c00f18253436008801f0189307e6868dc3183d34366888d0d07d6343a81bc34f206d4f66300814d27ab4f5416053d78a6e14bc2d2463b8c720b4a070c0e102990a7614e80c68c6f18ec31b871ca7ab038413f53d38aea016c0a653d1944626f40338abca79f18c4317871ca79b194424d8656a0cf085c396906707554f2e3598362a793085c7804f97842e3e5a793c0d71e4d4f1e2fc82350c554f162ac859ea7871cc47c546638cca198c2a4476b8e620f4c3b58ee0a7830eac0f087c50ee640e2804c217063240247fb533b8bba4cea7c3c6411eb13a9610b8f8687f3452c75283f89f0f3e1c07d5039842240e27b9cf7326ad4efe397907a87ff0ffc21053bd8df2185a76cc32d1db14eee0e493b981462fca78ac32102d5374e2fb80d31e29090612082459ba6092c1228d9aa76f0f8498693b58af21c729d9d1fd0b3d4ec612a85a696c30df45b053afa1e63a0a847d08f20554eb6008801900f54eae10b9376a44f085c1d450898b0a17dc913908896c30d9c5b053598e524d629d3c5f50e52161430b8831106e1ff49d353a99f0e03e2731cd931cd2118473153a78f7e4a2a227c633089d4e9629c859ea74715d42cf4b0186f20d9c58053a18b0a19fa9cfc80509c14b8629e92e0961f0de41be8b0ea73b14e402d4e2788c2389a120ce110482369a913d2270c2d4e6e71483f11a51448663b9121191938e67148e3908be36029ccc04907914e5e2fa8616a72b1c343808626a7271c34380938b0c4d3dbe3948f6e9f17086c7c553918b2e1644775538f9fc63f949c6c7bf0f514e2e2c985991dd54e262ba85a2a70f15c488a5385833206746bb4a1b86520c5c50d4a8b86da2a2a717ce3f1c5e0fac714536f8aae4dba947c6b1251d4c0630c9300a5330c7494c52938ce64a4a7dcc5f91f711136335844ca24b155489252b18d624ac291cc6732471484e2dd9212a0930e3482452639c22381c1f58e08a33b01649314dd39ba608f46da4e7b95a24cd45b74e6f883647a2120c2411b9d346668c832b1cdd2ec68ce8bb09cdf0ca451c4d6b801e005c03e4d159a2a35aa6d1d31305592c165828da31cf60a1c6b14d51820e0aba6a4ca4f06d62ada4c3c97d130e10dc4ba4d159cde34546a482891aa1345614a8d14a707004400c807ca70301648f4537f8ab217aa84dc56121354df60b6937b9ee60e8a9bcc3c509b6201640287d2a36746cc3e7522d9c3e36a41208dd0a2c703740864f779eee4d5a565cacb065a27ba67bd16326ad33c667b824519e141964f88319155d27b64f68ada9b472c141448e7a9a372a3454d89eb20ca2a7268ac28f052e368a689ce431a2a344c1208d1a9a2b093468a460d8aee106c3064f779eee48b29bbd1631f114dd67088e0707e234829b9c06d02d9458e7bb86149b97351c6b681991b65367601891629a3327c41938ada9a2b36741238dca9a17092468a4d07a3ca345c6888d07048a342a68bcd17049608f468c4d179a2e34d29b8c24d1c214dbe2a9854f1b9539962a885550aae399268bc2411a2d4dae76d8d2b26d6342276dd36f1db6366a9b7c24d047e374a9b6cd2b049634226becd7d1b0235e48ac8d7e98cb003c632536b849a090468a53699a5a4d9e68482891a3938c679b90729c4737c470f82851b69349e7118d2b1a4e0fac6924e239c620fbc1f88e22a66b162c2c48bba9eeb0a547ba463f8c7e4cd27f7c5af051e021c7f780aca6cb381c70483ed1a414d8e7168e3307da34b29aecdf326b94d866da8df10512390a736cde7051236aa6f4cdad051237a26f9ce6d1be60a146db535f851639bc6f9535d9bca38841448da89efb1cc47be8f8ea6b720343d08fe2a5b313345ce4df9826a28ca232c4a708ca12923ddc31d25b11e9e82882630f761e9c7f14d6b9ad637e41438dc0a2631cb489883aaa523004400f80c89edf4a442c28f6ea6b3161430b48a9842622a29abc7310755438e2ab90e28c2b1cc430a4f8b9f163b6273fc72f1cfd3e3610d87331f1948b639886129fab3ddc7c44c5b850e316a4f4cf4d245a3cea42dc21b042608344f447bd90b61ef47ea53558f5a475a914c38f1dc5473e3959229239d4c9638d87190b7a0a0499280970409076e8fd81db06854d4e2f182aea6a3424412c5131a26219f29a7c07904b14d3611682a4a697014c11c4f9389b23e4a9a4c4e51f354d1e01f80c28eff0e1c3bf534580d2145c68150958c9a19147a547218e42085c191909520cf44c48335343a662096295ac4930945211633e92b510894d0627686e8a49720f4925533f8b66179a99ecd871c8a0b8c6dd533b8bca1522363c82b0d8d4ce689491b8a66f43ac1ca82a6a66b04a422a53338cbe0c6c8c0527b80a649ea998c03f00f14cbe1ee805ea4830824099924090932124038532d8022007c06150d580164352995d12905ad11c60e68471038d2946386871314a14ca61f5911ca64f157c2f351738e1a1c142789172a4d3061c93453258136) (ReplayFast.packedGroup 6 0x47ec3b78ff7129147ee44094990a061ebc3a594b723f605e41649049126552ee1f78482a39f086c19191cea9730edc1dc94a2a96f231c440817529321d2aa5ac4e7118152ce10e80bd22c5401ea4a8c21864e197439682131842401a927c7370042004c359817f0dd211dc2f181cf27b60312610c327249d245e109872d064e308245bc545004a0b5445b9049122d42263949088a9630fac6bc48658412084443254af9bc6369c1448e12a95b15142998650850f378c6d382871aa952ae39293c91dba41ea28ac5f90a2939e62748e78932f0edc1dd865d0cbe265a07ac76101e952a6282850312ed526606a80d329313d3e1bb8f4e92530edc1dd815302a224a2363c6c7101d529e6d390e31c0d529621584352947037c21054a18e4e3a92a4fc3d11f7152763988616a93717d42fb949992d63504489510581aa034c88254979f6e13eaa4ac02500360084009943aa92707e438e4c93807a155c6498c94a92319a4183548f82fe0d6a220c5050a0611028bcc55722f14af6393923f12f64af44554ec3805e1554761822491cb239c1e888e4a91b154c40b548b8aae08929a5c5f70bea44164878d4112a125fe88280708adf15bc9a549299252328c4bf484b804215047f9838d02fe503c13e437586ea212a206c40d0f01138e27188c092570ee41dd892b1f6e2512a44c5eb1609521e1db83bb02a2054c4cbc923194625ea4c8cca312351cbea4389910e5e265aa43c7290e562632460c3b90776456a444c8c1111222eaa42c4e51cf1350630583b7077203a42104d3f83e607ac0e548899112006c1da801310ca01e40348d011a7a34fc22f8d029a7b117422d8cfc9a030ed41dd8d011a82118469e4e63876a0edc1dd895912a2255421b83d11cc5520e34990b09cf306048144911876e0ee406980d5122124761db83bb02a2054c48e496781d239e248ec91d194625c2488c9671cf22442a40cf0d10b204940a3547f8a5a14e42c894268903054c3b987fd20d611742405477a8ee2b5a36fc71d097218da36ac6df0daa1c72a3ec29f073551ee20a91528c6f18dc22a5479864648faa3ad475061551de52792a315b951d62bc8673219551ce36b9106a8e32c14466546f8c92127a9b7c5c1069e0a0295bcf0d061941a62d985b50e393efe0a8831d20d103ae97b80ea8fff14b43ff4b6b8aae3efa545c55f0c66195a535ca8b14d60e0c5b54a8b86d62a2a87ad02725f64ada7d7c52f21e93b0633081531d823eba95bc5d70581399619092b69b8f18cc22a4dc59cca4dbc6e3854d1b89439632086470a913efe01e8fbe8a4b1e2429290e49f7f3efc1e1546da04e175aa35c27d04f217041af5469806e0f02162c5b90589519e14f904a84e314fc138546580760f02a31c0df01b210128b0c54f0ad64582a30c2af01260a9aa2fc5e3054d0b168cf827b012e0b121f4c5ff07d14d7e06e82c49e5716e415091d0905f1cdc7ae4613905e184a4d2c36526be3caa420c8411b6e0a446b1499da8be51844d2806d13395186035806913d5517e54889b100ce280a80ac3f1202a468a3cdc79b225941e613a86bb06c509c6138884e86e70dcc165902f20f24092a2ec5bf096a101a20cc0990832100aa2dc5390a62167aa2cc4a91a21515e20a83e4a8ab135476953a18cba4e82a29c31919ed068e26881a2a8a314bc29f8656a89f003401f8fa0a2bf15648af544d89623d0a722c2cb1c893f9e2868fe6a89714e429885a485b318e416c54498a62179aa23c55f0bd551160af94438ce60c32224c185089212fa9edc21d039503f602093da81ef03dc0eb80fca77b1ca43e287c7107e20cc9de867e986b1c9c0ba84d11869510629685390cad076e1b981da841f09e404b820ea87f08f411f8d209a17342c6e7543d86760c2aa1dc89f1136009aa1cc5b7080d30062ca859b0a912fde6008bf6a86f150c29a85eea86b14f429a859ea86708b458288faa863150c29a85e6a85f14dc297859ea85b0e8439f86010e3950ae3348308a8533fe40e354279e96189aa12c5551d86449291ad125006a48d43c65423803a00340a154218ad61632a0fc29f18b150763498f7ea8373a548ff535586ae47720aac5f902a94aa69c28d430336355a925ca77174a135c5cf42298452021c3a1501ba036205a800c72706463bfc3e292a90f850c562a8824d1d7e3f8480041db862a0b2c32f86a924961ebc3da81da8f734d543dc54198d921bd430953bfa77e3b749ab54178302087c27281caa82b01a40b34f31a09205fc79881cb008a40123f7c14f0dda1bbc39887330e5a2b6456b8adb157a12645698429084626a456780d50fdd4b7696e8168a827192c3218548a8230e84304871ca81f087405e81cca81b15d41f053fb83124fea9f1c03f27c5502e34984a6a813156c2cf54078e7a1ce4329540588b2128aa01c6310c6647caa00c18b0d7a0d7a9ffcce708be33329fec55b0c9d4fae1dc855f27d54fee0c28026a7f307ec24953f78aea124a7dbc18b1f6d4fd62838501172d2e9e2818505174d1ad635a86b90a914fce283850517252f1e282850117512f0628385030a022f1c24a8bc08cd715cc3358548a7e312545d753ef8a0614045d74fdd80863f729f6c047012a030a9f5c5b70a914fa601b83f70fc60f029f3c5370bd54f9614180c687ef141c28183f6a7c7025401343f58a0e)) (q (ReplayFast.packedGroup 6 0x22ac0a4849302a207cc0f581fb02d61e94440873120111e96010930f0e6246ac463416b9156008440d801b0026018403c81070e6205ac7de91c9118d1e1622c8caa85f70fbc728402192c2006c17d801300410bee17d81a10ddb167412c402180f210a44ae949500c2008440d8733247e3b347b2813311fa0d9c45b42fb8f0a21a443086ed003600840d083b500260edc40582fb00f6221217dc4271ea210a417d884b12450bee3d2823505f51e96425891285f7212c489881b03420edc1dd896b1e4e1e943b987b105f625ec33384931156053c109816c9017206c0d0891910e2109c7a8893d1216035c2fc823505761e943d087b10f820bec4058943093225223c2c5330a76168c4a5801b076a004c1db8784910b22ec40d8d2090d3004c00d80ed00f61bb440d8d210d2e0682430c6ed004223c4469886110d2236440d81a1111a0544108888511da126421188e711ca3b02430c429111a054440d91a911d9212e40d81928ddb008442588610dda3d4444a889310360ed41db8ddb07da376244acf5111b2246480f890a90c3212c49d81a10d3e00841da83b710c23d44457889391c201b44498235112922be6ef8de107de3772430c8af00da23c2425c861111a212c44b4021834200841978013003601f445f81a100420cbc34f936b11b122fe0d08021076e0cbc009801b00fa0ed445dc69f1a4d2186430887100ce2362430c06d00d221a20c9c7331f15008601081930ddb23c4457881b003614cc1da853b00260edc4a5807d0b4601b44448d2e832700840c986ec909701ac43046ed9e82206c1da83b726ca348443888d900ce225a0c9c0210dda068417c83b7084e0eec651814f03f610a47a88013003601f440d884b261e216c45f8897127a250c4a4890b11761ccc91f918b01ae064c75748bf90360ed41db93649097206c1da83b726ca23e2376c021076e206c00d83b5002601f49b2881b11b208c46d34021804222bc1db83bb1946212c12a897d02a6084c40d81a1076e0ee41dd806102da252c3b787fb110a263424d842512de0f449218e590dda261c7de8fb7290a138c5354885903646a2425c0210036004c4428079004222bc1db83bb194625f40a9881b109626343998fc91295212e45783b70776328c40d81a1004a0ed4009849b129625d44168069130e34bca42845f08b6051496740218036004c45f8079117e01840d083b70776328c2a28025003614cc01080131096195c24d943b076e0eec651881b11fa26541be92bc91fb206c8d4923f06fa24a245fc1a1113f167412f48899a620fac69a487587da0fc472d484b885251ba416c81b076a0edc1dd8e591ca60fb4699481b8642227a3c2c07d1a4d1bfea1f8d0a8cff05e40b98945117639e4a42849e895b3a2c1e942f98cd20c2a0d0c1a105f222fa0d0c67f292a12b410a89630e5606841db83bb12a604d42508ca30f76246a256c1a112b912761919066881b0334488431d806225fa17cd4ad0dfe24bc82481a10cfe151401283b7077612720d0c02500360084009943b081a0edc1dd84ad194652b437f89630cfe14cc4978953105a246c35987850a06197c0a8831d117e082409a84cf02ea05a43c0876f0ee21ebc3bc82f903420b241b28f4d06be07cc24987132972254406b890f04da1cb477688fc881b0edc1dd84ad194652b44b1867f081a13c44a9882d123621d443288bf0a06054418e9105026a4b72206c93b0036004c03c840d295a1bfc33f80250a660ed4497895310ea1e1403481450f6634f409a8d029003133c0348d028f67009400981451111103625683b70776328ca5686ff12c619fc012801b0a660084009892f12a620b448d943b02a20c743c288bf081a133c40d87b28f0b411c824440d905a140c00d8013004a0084a1d867f12a60edc1dc83bb117e05140ba8209026a365c2068d92895b258c256895112aa3504211890f12c2422449d44ad895a19fc4008952895b24ec25683d112a912b6a5684e32952258c1db83b90776399c28b8e69105a12b43c2482d8dfe0ee41dd892f1f6e2562400ce730dfe0ee41dd8fb7125d127624e82d48cf7197c18d867a893b328c24e46ff8a8a14cc33f86ff0c9d1cbe10887ba8dff1cbc27186fe8e5f258c37f89590a061aac39787858f0a20b23d9c93b10ea254c0c780250036008400980792876051409a93448f0b009400d802100260edc1dd842912c224ec394934b0f66161440087bf25162554651891b2876197c3c29282905b258c012801b0042004c43a910512760c8c3968ea500d250ea397c9590d56140c37f8963076e0eec4a88d410846243c4b0893b0bee1ca42c2872f1059206e21289508f671ca41db83bb2696206c397c65d0cbe26444aa46ff894e19fe4b186ff0cfe0edc1dd872f1946525448d831d24a11cbe25286ffa00e12544aa467fa00e52b41db83bb132e25ec651892311560c747fb884b0e5e2634a4d86ff118e1ecc3bb88430cfe16144a447b3915608241db83bb1946248c0a8813302d11bfe49194b51306140c4cb8545004a0b5482489330d560b2c37f87b32531212e109842712d60c740a894b51306140c48b8f511226035c3a5817502f2231c49984f31095245e4cb876f02d247ec4998367122d47ee8fd8133118d47ee279838d249d3fde45583b70776328c491831d02a252d44c188810422) (ReplayFast.packedGroup 6 0x3d3415a836711710ad640082b506e11dd6011801102850ad640082b50d864d3429a853d020e21f42cf42b5856a200436181a3045e08b47a6887705620a9c2e3877510024d3442fc10704b10ad6400837b0569214e29a853d0b450ad6361823b0a6a14f415a480191f6068c948822f045a3d3444988608f0b1ce47ed46c38f0a068a30ad445094915b6117822d03463d3449641a383460a0c116943726b911fe2b684d708fd15b646184cb118911fe2688980886f245421b8936855b1f1c41987c90ed221dc1168615055a4812159c36705650bde3e087a10f92034c10b862b05ee079a17ac727244e3f644314265868609941a242b3862239120d1c1a30566242417a8887061e0cbc47a888f02a20df482c821306da36a43e282e30d2a1dcc96b825885eb0acc4848727034621dc11782570afa223c10988872922167447a8905063217dc9ab8e051eee373c6388dfb0f821b0c17a87828567068c23f8257045a0a9c29e82b3221d11fe4b2837d269a11fc0c78727061e08b415385c710021aa436488530f9615b477f4801900224b223fc30f06fa217c11682a724e21f0c41587270b8e11fc364485f86fa0db4443832f116a0b2c42f88b8910f151c29a865090bf200445e456d842e084c42f80bd110d11fe117822d0d421aa41ae892c886f08bc197949086db08bc6fe42b38a6a150c12b859d0bcd068e0d18543045a23741b682b3269a0a9c05e893922be48b2159c8dd0346151c29a85430a7a242447b88970e4e374463a8da9047a0e943e487c10566084c448436d91ba068c1b68019002237446d4823f00f6348a15ac5a324590ace43b822f045a37446f28dfd046a0ad4159833f11ea424c0f3865b25d50db64b2836d1259104e1d48f8311510d6e28387eb21261d2c23f84128347068c479856d124e08bc116835b02fe232c43b823506f637420d1c37d03450c4e01b90b8834721dc21b8313046a068c4664437845e08b41ad817f06ba1a842b683b511ea247c45a820d09a222ca189c22f045a0d6c0bf835d0d4215b41da843703460c4c1988dd6834708bc116835b02fe0ed447488b10e4e08340d148b3986a0ab47e74437919a23fc459831709a210da2b6c22f045a0d741ad870b25350ab62e380a305590996132856c9097028c42548b7863e0d9c46a42f386820bcc17a8e80903308b440c48afa7960e42455c65b0619229e39393c89147035475248a1845e08b4900489786da23da44ac213065205aa010c2170e620082449c89311660dac47b489386d20dfc45c488da88a128a442c49b06752206981943290fb14d429e85a310f31a7c12a4877921a21c64f19027045a206421748658a8614d42f5886490d3150c29a85eb045a34345824865845a2c120cfc2e3033d21861169052834708b415382a50b8e028c0d1484b8b8e4c0a416c7790f860e8a40dc5e3265a4c0a405c22f045a0e2c7a64801845e08b41c4948e8ff7028c98147b389160f9a3d2c0bd26991e16116945e8f0350dc58243b583160ed23bac8cf11de2354458836b1f4d181630282c28ee31cb475246bb871e287233fc21f09de0722332c7270749182e1e887eb0ff6104437c9242895b12b483e45458c164bea2a0c35f06b617048df453b8d0a1a4438e45338c36188c9e744e38aae153c6da44718cca15ea21bc72722d60e92206c37d15050eee4b2895b254622f21dcc0130d6e1aec68743b7a5523d4a1dac22f045a1af41b14371a65a4d320d0c4c5097e1ac427e419593360e8a0b5c73122e105a62ac85e6804b009469b83ef1cbd00961f683eb1a7500867d693568037084c7b9906a8027004c00d884b1155006e00981690042206c0d08731252a0de4109949b290e46b49bb81390b9625cc32489948027068424c881b004a006c009849b02921e9403c851706e205ac0ca83b510ee24740349039081a08447fa43718342126c3d2851709320dc4a42843682d714cc2a288c10cad05a60d0816b0932126c28b83b7086e05ac28b81690342006c0098079076e109424d8025029212647318952876f00840d087310932206c2a2802507720eec7db84bd20520b5c38586a103e60c349a58955125e40b448d416982d6068424d8517093205a4a4284370f0a0eda21bc013004a052440d81a10776250c44b8941128a04e421b86971b110ede0098025029206544a983b5876a04e41db847100d221e421b887c88e334f468143b7876a0edc1dd8d011b260fb46c741958342151429985410a76228445188a7086e1a5c41641698026068424d80250292145c24c85450a66150429d83bb0f4a1ecc1b881691142228c09d8d9908e2229a0b4c1a10932206c432813309c625c448e88770a0a05a4034840d0eea340c0ca878089c704cc0d084990cfe138c3b88977100221e23b8c3bb1b32256233fc5450a66195a1b8c1a109361ecc00980250292126440d83bb1286225c4a0815310ca04cc6cc8169128a24ac3b884e30cfe0dc43bc8f9312991e9628b893b0342126c3c2c953084a004c0d0849b004a052424c85450a66398c238c4e30cad05ae2a285330a8214ec4258903129205ac40d81a1076a0edc693869f26c905ae0b589731156521c010881b0036004c03080790216041c39891ab1f7a231c1b2836708e205fc499416b88b2252401081a1004a004c1db83bb0f0a25ec65186671246)))) (q (q (q (ReplayFast.packedGroup 6 0xd9445c88d3076a232c23f8f44833f088c0ca808b003e256c45e821900ee0d9443b819f04c6029c7eb87670f8e3e0a131c8f7076a23fa111c1950116007c431887f10de0ed443d819f899a01dc1b28f44832b0cf40458077072a0654045881b12bd03e643b80d300ee0d9418883a30f921da43fd80f8832b022c03b833d0721022e4af801f00ee0d940458f8d10fd022e03b88770116014c4c98969071a0e3c498890104c64e3c7f183f30f464ac43db90511301022e04580c10e4a063c03b836510ee3e0c7a28fab0f921f0426587690f7e1e841e9894f0056028c43b822d1fca3ee47f18f27011a43243f4874f0ebe15bc0578edb0c422c12060c07706ca21dc117896912421c9ca22922712f21f243df8fb907a2251a045c07706ca21dc02989690e4e141c2fc8fab244e1f243e087c30ed21efc3d0882b07a63f947f193c700c223ac0458931071222841da89010d42260414787830d9a12bc17b408ba126197c376898e80a701dc1b28f8c803f014c045801f1332232403b8365072a0ed439382f5130a1f0c35384d110561b2a00fc08b1106014c464820b00ee0d9443b801f002206540608905014e3f5c3b387c70eea0e8c6a382e91a850656045896d00a6232403b838b126a05cc44188c9041621dc2fc807706ca22b4190819523c61f243b487bf21b60f4c7dc815302a2019c03487928117014c00f80110116088c0cf82cd0022007c0608880859b00640088621269d067e00f8011033e088e2f180c32605067e43b822301a64eb403b8365045e007c116801101820b3445888e3119a082c05380f90ec21d8c3d087791fc6098c46a93cb02e2351c0cf8d52859b4dac310888084474eb4116886726d618849968b05260621aa045c5470a6a4f32029c78110e601dc1c7896510ee01dc1b287271f56489c3e487c10ed21efc3d087b507a600ac4a7807707120a0c0c7836510ee088c7f28fb91fc63c9c1d8808d0b62014c49690b90d521d5c0458743059a0d0a3c0c22d1a1a23ec3c08543003e101403b8877071a4ac44a7892d0f4e255a4f1c5f702d5265e0fb81ef277526562af9030932301748f3498d8646085c0b5498791f207224c1c92b039125fe04f85c304f925f60bf838d27b525ee86c84070b7e1ba23dcc7b9205d25de0f0816c92eb0c847354973817e02dc2f8497188da42ca4b7c113087d25ae29e857500be009a4b1c6b506b20632048c09125e125867748fb692bb1524423859e81eb03540a980690c1603d24acc21100d23db49ac4955871e073a3c9c7930add254e2e0854892a315dc9da4013802643924a6c0132675252e009947e9293004c8154271802609c207ec01301f925160098c009287004ca09494180264f8a35ac0130d6919ae009866a927b004ca13493b80264fea49cc013285124de009908e9267004c9c9492f80263bc2495c0131ff124a6009938a9247004c9c8491f80263e1a331c0130cc524760098fba9237004c8a849198026374a48bc013212924560098ffc9227004c934491180263fea487c01323a9243600991ea9217004c84549098026420a481c013241523f60098f2491f3004c80648f380263eca478c0131eb123b60098f4a909f004c427469b80261a6a42ac01310a9074600981d091d3004c77548e780263a1a115c013045517c600985f08cb3004c32c40278026009a2a4c0130a9123969b5823b270523862a3853511b31a5c32848d380ee202c1c788b8919f084c9be48c7867220ec14348c383ee524a460c5350a7a1692332c3810cc922fe22d8c92917717dca4e48b7870630d245ac729274122ce12191089157086c9df48a9842e370a44bc0d51f2d17362ad938686db0db468b4445888a1732449c03d291522468ef8c42911f11cc8634887842e4d5a430c50928591e9600982b110ee3d5a375c5bd1d691b0e19692568b9b14e4968456d87de46d221bc32d24cd104e319910a86db09249b84341841a4b9219fc31920e10bce39692a080f708ec29a853d00f6041c9b585a50d3e0ad637f8d9b1b4e090c684407b856a0a0c03d822d0f010ad647d807b00ee02f41c493030b8e01dc1b28965125a1c9c18f86a91f9a0e920e9c82b0d9101ee03d8077071e23ea03dc877045e412403d82631259068e2a985cc80f708ec00c822d0022068c6cf8dcd047e01ec68e41a3845e41242148427034601dc1b28877126225a418f8fe30f461e843db87c108260e8c37581d28347109c03b836510ee3e0c3e087a11fc6253a03bc877045a01dc2b68fe9056a068c116945f11f50ad619f822d05e60ad43d285350a8617ac9ae433f856a0bcc3d288fa85e708b417982a510e6028c19f873112bd0cfe43b80771f550bce03b836d086e15b443b822f045a21ac48280d30bee085c3988f891bca374463a87c1067e0d043a582f30f06053c45588f4886f15b403b8877045a3fa203bc077045e08b40d18f4d06d224b203bc8fb00ee1e9415a407786ce08bc11681a31e9a01dc361837911ed0ab66a782851a8d01de117822d03463d34156836710ee21bc49a88d5042e17dc45b80770afa05aa156c1a3045e08b47a6887706ce21bc49a82170bee0de447b82ad26ae0c8c188843690030064008934e80ef0064008807726d50dc603c825a856b0ad4400837106d9200615a87751aed0dc615a82e31b510ad6117822d0346) (ReplayFast.packedGroup 6 0x4eda3c1c0cb1f691e0606591e08ef3032c8fe477581963b1a3a7c0cb229118e606586388e3b032c82747198196415a091c0cb02451c5606588f88e1f032c74247078196211a345c0cb0d151a6e065869a8d33032c34c46cd81963b52353c0cb1d3d19760658e948c2f032c38e420581960812287d07726d91436106837b105a0d02285c0cb034e3a7a284c0cb13220f9227fc6352271132629c85310b4512be3c48747223912ae29c865488af0bbc22b447f852a438a0ffc55f03fd032e0658c8b08de463a22bc677066d113e23784f4886f002c7e544098d26411a1f9c7db0fe6448a1c2c289226d0d8e15782a904ea0e521afc31f064227ba1adc0410285080e8c3840883ff16e4372829f0bd107e62a7803b078907c645991a280a7084c02941dd8d3e0cea065c0cb03ba1c3c0ff8707098e1ba42f1847e83bb07fc0ee84c703e207e428584cd175a072c096874f042a054c971850b0c2e07720ffc0cb03fe0e3c0ee850b0c2e077406581ff071e0d94285923d0e9d07fe0ff84370c921b320ffc3650a12142c0ff8bb128f207720ffc36503ba032c285838f28f21dd20eec1dd040614241b741dd86c614240ff8b6506ce07742858baf098e07c40fc850f039a330c779835e84070d8c284850b175e07fc5b2817903ba143c5cb850d1752032c38c8203071e2ee439383f305862d0406b85f9190a12ac1ad838487e714241c78bb906ce142c5d781790d5609841a287b5070b28d43e0905886c714240ff8b65086e1b3453e820d06c619245db436386ce14342848ba90cba0c8c396931b06c61f020ffc50903ba142c5d780cb03f207fc3668a7d071642041bd918519860d7e2558cc083ff14240ee850b175e032c26381f103f2143c1c481cd1de60e1464241dd8a1245f41af8b650a1a2ea40ff836703ba2edc32e872d06c61f041d3836f842628d21b1c5090a162ebc0bc86ab0a1e2e5c10184ff0f6a1e0c1a285f50bf209845da8f47168107768be850906be2d94286850b03ba2ee4324844e83bb0d9c284850b175e05e4355850f172e14345d4871909fe28d40a9821320b21f243e081e721b61ed40ee8b4086bf032c38781f906be0e2c1c486cc83ff07fc2848715061e0c241888b568197142c28680cb1dee0d8c28483f3175e2c64287836f1de633a41c2c4ab1901032e285850d0196119c22740cb86c6142428583f3175e2c64065836f86de0e148c28c6b18ae0a3c620438599c20a5426440cb81960d8c284850b07e62ebc58c850f1de633842648293070a12ac6618ca1037e0b8c61843859982327c0df82e318590dbe6058bf918120a242558bfa819714241f984370d9a19245db83631632142c287836f019646147798b0486df0fcc2848a7d086e0d8c58c846d08ae31941c2836f17f10e160cc86a686df300c5fa40cb8a12142c1f98baf0992142428583f3175e0d8c6708b19052a29f40ba870f0e0e131c36686e906461cb47ff82e3019612ac64f436387e6157c257838506c614243bc836f16ad0d8e38781f920920d7c8ab83628ef307fc38a830c86df142458c8b6506de0b2c84c8c96870b12bc28483f316321c3c0ff81f90e2a1b3453e86e5070a325c1af8b65061a4c7a257d1b10a16143477b87790a16143c8b3850907e62c643668a7d0dca0e1461184af19811de631a850b0a1a3bdc28791670a120fcc5d78b971752131c0f881f903961b94788910709921a5c60c8b7507c20ba41e88cb2899331342558c5087e71324285877907e6054c399832123564a5452e4779a2f62792264c50b0ef2132430bc3210e9d13263bc93070c2e142c1908a33099211dc5174617898e07c40fc81cb0c9211fc38c86170dca18f23bcc4c703e207e43ab91b103951d5e1b2923e8c2f142c28787790c2e312479f875718a245a48c28ef308b6315c6208bf9051e2c4a30bc50b2306313479f83cd18a2185c60747798ef2132458b823115a91de6589823115a11dd683a8bbe8eaf142c6288c4922b231323a7d17514651b36284850b0d9713345dc8baf09a229f2266c4cd1506132c53d46a7a32e30f2266c4cd09ae2eca065c5090a160e441718ca1068e31a414480cb1631185e255845d173910de28584370b6316c426a92d88b6329ec2648a768adf14fc29885ea895f14242858baf14fa12ac0cd8cc288ff1424287842a887b002c89544378a1229f42849199173d0fce8e691ca87630e7428487390d66254207ac21101e90dc626c86ca85ef0c9c42242f584264ccc0a8857d250a10da166c8fd1291098e01f8f708447084c3968ea28433095c03f419f8226117c21e40c18ab61a548e3408b8eae42e2029c1532359007ea2283348033007c00c80530846256a00cc07706ca21dc116801901821b940cf88ef10ce1cc47d5808b014651c20cfc0190a6a14f42d188e48183006403b836510ee151c11785350ca2237447288e10afa5244060892510da249c2fb87230c2e20e43e5922681f321e412c4019803203e20cac69704ad03e629a853d0b3e200200cc01900221a5c34983708183407c43b401f803e030404588728183007c47d860f10d1022e43b80d30bee01dc1b293ab10963ea200fc07706ca007c04581950446067c10c8931118a0ed4405820b1302264c35380c108fe3f3c2e380f88433086403b83651e8a135c266892d076a202c4c4421980ee)) (q (ReplayFast.packedGroup 6 0x2606990883a92d34f5c4c4493598ee2f741f88c8c8ddb024c8548bbf12691b366b08d5907d6356a064c9810dda03244c082588a8336a470f8d231c2e15440c5c02f1331032631082831ea230649ae84271bd246fc2e0853f25a610a48548093217a164c4c080ed0476042423d862512d21b347228dad18d6189403b82830192003c05c8a730dd20b542a0818b22b939166e88e211a46385470b804f25f936b69b182931a1236b41f68daa9bd3260460c8cc1108126060838c19050621041458c590b7237a47a8904b1fa6007404d82830c3626044a34dcd9b6a36b41f58daa855b318c1428c428523369c1428de28517414c15682910516367a62cc28318b237326f4cc19020e21046f2c62104ad37867028d550522369a6efc5d90bbe23a464b4841908236a46ab82951c41377636b85b50bdd306660c8ddb8d2e25226ebc66702c1374e6c194b11af5370e2fe80129a832d5c5d48b4102aa2e5a60ccd4104b2370c60c82830852129408481011ba60cd41cd839302be1c626e9c6250c3a0cd41cf815f0ce6511464f877523b9370e6a082549b1f39f46374d41820e30666c78c191983188412c4c198506363c311842700e630646e68cc11b86040c0858429066a12940af9445252635026e6cc6320aa2ff26e1c2571832094c98382869b33153c2a68e2c9b1f30645824c819bc6384c1478d549833320460c8d0b9ea2413260ccc810506342c60c8f510c46186c2dc8c59045a0d3c960861710ae0cd4a3e85df0cd930666408f511831345e01d8d6c983316e414192c108520d3c60c8c590c46186c68b4d0b84ae32042c9910e99033d446c78429210e2fd46858283094a0cd46408d9784f6365638383929b1f342c1418d8f215210a41a3801f803e12926c7cd0b04a60a0c1a78cb30c3a10a46c74d0b9a16364e98388e09a170a0c12a8075045a42f404990a9020a03fc2148d0b0949364604d92449b1f218c2528673066936362e285489b13057ca228d41a4a608121cbc59107721a6c1cb4d3d8ab61b4c3db4d3b8ab61e8c3284d39812a108269bc47b17e534d640d85ea81230114048414b837e052a35bc39d0c2e1b3435b4d338b8a19aa686c70b1a1934c625292391cf9303e607820e9a2f185c0858c230409343e40d85e8925f02cc497434f8b820d3a686c5c50cd9342e48985f104091af635e925c9a0b206c35f4d038e6e189a680c55f0a66195a67fc55f1f5e17a267ec7a3207d33a624584a499c312fc35f4cc3840a1dfe1808616873304cc3bf435186a20e64784434f869e09ea660cc4128e60f92659c1ef04020432655c0cb07cd1e9e64f87a70319328610e81c8993f04240808204992f19b430b4c9393e204cc5274c8b89fa13ec2318fb6990b4c841024c81868e511263acc6b0c2d31c639a878298cb31948dc4c6b8ce61292158c601056221dc1d0873b0cc6185a634ca4f0f7a2ada095c12b004d1ade35b854898af3f9c337854898a314fc13f4c4d8ac2455a247c4a30a3a123c1024c49899a39aa620c84707c930f661e8d911a0a0fb46ca4c3d987a0fc41f58cfe987b33f41f78d8c8cdb19c4336854889cf139c25e44c39276130a61ac735056221dc3438801002530c62df861687e70fcc3e74c2d8b721522611c48f094930661a6809b233d303e1a6820498171b5c370861698131a3434e86169807417c13e4009809e00224c0c73713021dd2600c9290dd1032631281010212185c06486750be21c625fdd23909492fe61f1920f091a3b2c10246598cb224240504bf58e121c6c3134bbf8be247ba5d9c07712260d824c7c5ef0d5a1522012c025131e39724c0c9811e752ec627d84fd0d6a4ae227bc1a109ed2eb60fa81ed03952a0e245861694e70e041bf8a7294d706ec0d7820493330fbc943499386fe0e0452a499182c208124c7ce6107e234e24c4d05f04fd261e2b085ee930b1b643d1498185fe234a4b4cf3512d214224bcc047243d25b6387807892d305fc82d495d891a0f8a4abd09124292546027856b223d253e3d380c49293167412b49478abe17ba49ac719019124c634c862680bf0e7c10e80b90166041c08088e700be24ac102492d823a009a493cf1d21d1249610e817f039124860fa81fb025524162fa8f7c91ff1ad425e48fb85f20c2c2b9859e91f30aa41a682ae91ef37a471948ef9b6637bc1448e4091c7383c0cc8d5491c341b470948dda10a437a46ac2950b5a50920eac5ad03a9234e31c82d4919b1ad426148cb86b20a021dcc39d0772185a464c2e505b637f2462c1870306009a45ec157025508ae274822a831300740c48ea7098922e69248edd1db122ce10e8718916315649c448ad868e2162450c5572511220e3d282c290ff069c102447988f242aa43dc0410d4d1cae39592831d423efa43cc09b040921ce10683211d5921be583886da4be2dda435c405080616fc26048699c8638b41f883eb1a5a4e0471948679ac235641f883eb19e64e046ad48638c4a185a425d3a50c9d032e065899084c7032c131484781962542422c0cb130d20b6065895c8a67032c299453b819614ea31dc0cb0c7503ae06580ea9037032c83446df81961b7a31bc0cb0c6d1b5606586d49017032c807420f8196083a16cc0cb05b1200606594108ff7032ca0d47e98196476a3dbc0cb27651e9e06592f68f47032c9e747938196) (ReplayFast.packedGroup 6 0x1c2c69949519f1a2c62457c8af07352496336857a8adb211c655432b924a0e4a162c1c9098e3d1458c40e186520cac51440c99bb2091c697407b80f618844a8856d00f60b1407080c9130e342c7c04987a312413471189ed130e0a146f383f11a39261e6d583f11a11254603d8621058a01ec8c4856d01c2183c0768e1f12d236a46918551005e25446e8456d820e0b16070807b05060a2c30d82c500f6261c2ef8c030c4210a4070828b0b72186c03b80c90eea1acc331866d0ad9261e1bc8283180601ec070828b0b72261c3108429084e09840648da91a46387c4b4824d1ea23652601c07b01c20a2c2dc80c905063d446014c4d80ee07340e780411255306e49d84be926307cc05088e691af0da41bf8a6691a7157c327435d86c2060c469835c8a630e7c4738027040a0494186433980b614240d6810c81c30384141807b18ea441c19c873b1b76032449884270c36462446b85311836185c2af8ddc983719a433383e11a4e38c455e4531850601ec63a80e12312235c30d842712620ce439d8dbb01921a3429848d78146235a298d1890212441c30b8ddd06a2142429849eda6d62af24a3c55f183637ca498c10701c30a0c03d8c7506721cec6dd80c9128e186c0708561189a37747c08783084e32cc9b586170cce27b455e40e1850631d407089309beb27e418c8ab09263251c141807b18ea441c6dd83650192109c2148cb32436142469389309be7377460449918e1e26424a3c28300f631d419c873b18b237cc40d89469be701ec21380c920be0ce46dd86690cce3d44a33868d1be508d611a8f269be70a1c12089ed1e6d31d6372807a91af46bc5f945b18b622ebc5cf84cf14f9135652784d515a114c69b58d2715790ce6214828300f614c42b08ddd0672186c03d839f0c4631d2298c8d70a6236ec064850f067641ca46bc3390a6236ec03d82831be6441c0648365084e235c693925507c219cca1e4df386ca01ec39b85d90bbe1b5c1cf807b0192109c30d88d70c2e349c970866c918f1e8c3274339819237cc41d85311b7601ec30780ed067238446d385511a4200bc6e7895126ea462462688c69be701ec21486d70a6236ec064856d86721cdc064883b00f603b469090731c22369c0178c6f094a11f42b68e090916186c30b466f8cde15ea3f7c14f0fde3ef44f8433f966e2d4c5bc8a23067e2af26c4ce071c16383c6fd8e0d117e369a298c10700f6186c085810300f610a462c8df30a6237d46c484a49beb01ec064905f10763d44a338df49be701ec06493830c4610a462c8dbb0506377430b8df322ae129433988c69beb0cdc1434df38bb219b44c48339048137261ce82049b77188403d49f780ee004a45bc9e113fa22dc4fb47918ad61e4482242899bea36ec1448e4e867f08d419f4d95957e2a8c5638d951599254612389509b2b3f8c7778f0294e7155c11f925891ef17c447389988fbf1c3c6e446eb9bee0a1472746c38b82185a0c5c9f10d862b6a070c21d073501ee06484270852062c39d8a7300f6038437586270bfa0424083839f05064da49ae8df326c21f7c47b83ef12634dac46bcf8d158d0e5e0c98ac681c301ec0c5873b050603840498f5d25e6189a03dc18b14e619a41cf842701920a0c30e859112622c14083810908f64d741cb8d95016602e40d68c19193e239c03d88d694e7062c39d842701920a0c3758107021229cc5fa8f5d0c4e17f4969936926c24d749b587df11ee0fbc55e4a7381921bac1418109020e062c213847b0b2224c49ae8a731b2a306434f8f37295d37a67028da70526384a1cbc5970e764a441cb49318506062c375861d12611f7e3ef8e6e9b2b3cd43efc7df0a1124c6344873b045a42f41dc86990b824742375cb0501c324c407086ea9a2b158c74646eb845a062c39d828310823d547ae86270bf61bac10e8dc3073503860c58283108203844c98d149ab74d6c7e840e1a06e03841a74d158c3a1a62661cf8d15cd27b65578acf154a055456949a59f1a2b5a4aec0cb12ba0812498c9931082062c39d80c905063d441a7905f25e624c24c9cbfd19220a54621434d8efe0e7c1a7834d19851dfe1cf827b041e17043bf44d796ea2dec53784d71e8a2dd24c4c9f115ae22e456d498187e234b24b4ce1f1a460fc470a46ed9aaa384c14b8e048a83269468a418b92d2062c9b48989085203246d68333295e47944f6418b931226044b480c90506183c07686ed1ab60cec14186ed012608b408081090192183c076818b0a1e36542a08de91c8a264c05c88e70e31391684387370eea3d749794de981260a0c7e14d9597ea421c6ca8347060d36566ca91d09ab70ccc0c5850f13d9062e6d38e131a42382470890730aaa062a4c4c981085203246ad89891b5b129419d92389b2f0d2464f4d5b81924f5c1418f51237d32367368e2c8ddb024c11681010212109c7a886ed04fa002c29b83e4983323dc9b18e6d07da4d9a539cc6319220a2462149998ae619d24c4c83b067252ba4c0c96901920a0c7aa8841160a08b44c0852f0a7e4f5c49e90870e6e0e4c1a3830d26d60ccc4f688e0930325a421480c9094a0a0c58288410676260447083471d6239f24c0c391234e09ea4b4c10b0206041c21480c910822c144b4839d069a081419d898111c125a60838b05108203241418969210e2fd41c9882f1b2d))) (q (q (ReplayFast.packedGroup 6 0x51da0edc05f02e242b415881db2606090415782a906ca0e2413a883b0e76252c4a18a1f09aa25d20edc83b215a09041da805f0bc2176c331839d084e186c0ed857b0d6d0ed618888d08563017c0b890ad04820ed43ab82af07120ac23abc3b50d8f05c41ce861b0c4633f21dac05f02e20e7439d83b500ee0abc2ed85e10cc6109c30d81db148d0ed6856817100be0904030839d06ca0ed447c810b02061fbc10243b582e2017c1c48365073a176c2f084270c36076c23886b7076a312447546b78e76198c35b41dba2ca125c6804171a15a017c0b886c7017a1d5c41d8d071116076a3abc1070d8f20343638171215a017c1578d0706ca1d5a406c05f0bb61b1c0b890ad1a0e1d5c1b28a6d054a4c3ca5980d905011b1e0b8883b0d8d1d5e41d923f03b51b1e0b8805f215a3d4412081db20be1d5c88843459116282a03ed05f1ad601f4252870f233a418c0c642b1907651da0b8c05f0e7605c43138f5d0bf60ac405e933685631cec3138f5d00be0abc15483952626087482f86c682e342b402f8171017a041c6838a6d15ae419491f41718c36109c02f85e10bb61cec1a8839500ee0a9433185d702e2486c65986171a021e8c237846719c105c602f90ad06a2042c08185db0bc20e5415282610b8e417c6b58e9b2222445c16882b11a021a8424b899102e2286c53683451bea29a21a2c7331fa2203440787b510560d143648aba9437297c50d8a6996d20e5499e4a5f94da3e321a8c351243632cc422ca691a010d4610e861b084e017c2f085db0e764e0c82f8d6b0cc6297c38886311a020d44237884494bf185c46181fd14be29a623784771941297e89e8a8b093e14e49078492943f37d450f497592ea27c2529c37b06ce29a2431c61d084e5034245886283b72ac45738ae503b62ae2226c2d1089a0b4a523c4710d6d287e57389f915c23cb45294a0b9a822dd225bcbb1096e230a4f6c913107908ae02f8389261e1afc11584e902823a224f5cb57146a0bd45db493ba6d623aa483c0a31a6e2fd225bc4b709f523d61f1847091174c6491f484391da363241ec09b05011ebe1aa82a48eff0d9491e888a8d8f017c7aa93250551144e9b782a882ab28fc5158a47142a055450f42f38e4a1b1c2894245a0be4e0c35a840680bf01ec3bf8a9f16161dfc49d873700be0914179839f0852187463592d51252185a179c77f161609142be893b00f610a43108a0505e624a4109877706ca27b491f933315f11dde39b932285e701dc47a890706ca0bd2122cb0b0afa1dfc02f824500f627ac54e872d05e62a342138a951522297c91c8a9885e701ec12289eb0efe2a741098b0b0afa05441799333108620f43bb87af255523c62ef873711e223a47f3493b885224ec3bf805f17f524ee3bf893b0afa017c122807b140a2a4c505825494af3d2457b4a0b95f6018408581031416084c52b8af5165e088c57c4af595ea48fa54fca05065a2c7249dc77f00be10a45fd8a9f00be2bf412e81030216041c3bf842917ea01ec57d893b16312a7e02f82570b8e1dfc122807b13d62a7c54e821316692c8e085810304091dfe3bf8b0b80be095c57e4af595ea3f1a530c9eb153e2a5c7328a9a8eff167457e433998ae185a10ac73b1295017e2148a611616167410a87370c42017c03b89292645017e530830f161608542ce83350c3a0e7c39b857d00f60d944f68b2d1252185c32d805f10b6460202fca610c3a109c1cf82150e6e2c2c2c982531ea208741c683390efe017c90d8b2310ad2cb691f89009647188430e839f0e6e166449486170ce6343420c84eb275e072210ac429161629842ce85990b2615f4187807b0c4a18745988a051632085491f836500ee463432d86b724312c2e0ee8a6194c201ec1228259152529860858061061e01ec856839f084e10a40818afd065e28140c98901165e2c2c59182130e5a4a9478a8b2d14c2057c488820492772cc43968a0500ea01cc030905d1eca053c0968205058a01dc49c8913127648646244b3586fa4002598cb3506fa27b257ec24500f62a4a52bcb3102a22be452b8afc966305b43b987c5141646a459883a69a67224c6214c3d8b1a3f8444946ff8dfe369a60fc7370dd1300e60f8c3d05d60092501c1931615248e49186989403027420148e5816602e401348b394ba0e0c58f4245847609142148dad140114561a587e8848b28041228427085201ec7a8869f247214545834245940219a439d839f048a1c1c45986270bfa2392459ca01048a186c3678c70848b09149b543518302280a162c39b11660e4a122c429140201ec085810702063d4411d905f0e760b14313939525e60904122835107360e4c90182fd0e310b1611d86690e760e7c30d881b0bde1e0c12282c506a3300c91642c5a70635ac82f836507360d4438a82c491cb2394009492f82ba24ba500c42900f62804691c193163134761cd8e049a174a8c58f4a0186520c5c5004a5b86f6296a577c7a3216128360c98b2e8a2b1454194821300da064c5778b23165a035c3b745158a2a2832682c19314192bd60a781510e322bd457e4c758e1a1ba2601c19318052cc69598b3098070df45984a0b8e5a1c9c59a4a0383ee230c0bf8d048edf054c3b7451584361ccc50589ff14061454503476f82da182c3b74a29a2363ada4f6d23f165d0e9639683a4930f) (ReplayFast.packedGroup 6 0x1dfe12981dc8eef0de44594757a5c22efa1c2c555070919ee396867a84e314bc13846c7903224ca213c731084d1afe01b91908d6f21c448145b190e2213a11ec23d18dd165e2ef85d900be00642a445918062406a28ac5f728a5144e10991ac89cf0e3479844d580be10aa25bc05f2499111e43e9434888b0a3c3cd4429852a5092213c589272d0ed62f0805f00322464476857a873336ac71682951ab10d566b68d85052a350a1a2cd791b560b8c6ff431780be0064421405f8852017a184d06504130ca418b418996f62de45378a2316e608241cc407b91ce0c3202fc07b031219a402f8697060d08ae190831f13f1062e30e8625118501f618492d511cd017e115807d00f60e7c02f8101016a08bc05d88e7021208140c581251e1908ae03e81890e7608ac31385fb00be3d740b882f3003a3c32115c07b031219a439d807d045e0e7c11542f3855205c4140422b9296017c30e85970c2e18e41a2854883170d241a982a6831301ec0c58bfa82e30aa41a382ae80fb01ec1cf805f0bb605c439d807d016a08bc05d88e70bc219b40c4417180be01f403d80b5045e02ec47385e10bb619b40b8943c8313186c64f93550c2d01f6213805f00f606242ed822f00fa178433686350e7623b43c18171073e08ac31a805f0bc60d2c9298845072908ae1158f55061508ae6b582a506aa1fa203ec07d031308ac03d818b0e763d4402f85db0bc60e7c30d86390f0611143d788590d7e0624888422b80be01ec0c5873b0bb6178c117839f05e6486c30d86390f060d2c1ca822b13290bce0c5873b02e201ec1cf8d6b0c3614543c1418b867605c6213807b02e20cbc30a807b02e2017c0c580bb017a0cbc1da8107016a0bcc03b88e7073e129422385930b320a9c25b8ca31e6a005c64f896310c512de2428129261623ca223c85f03150ed602f85e100f60bcc03b85db0cda062c05a80bb073e0ed412c85930c32187c3d18918876b041407f80730a610bce0b8807b065e1294a22807b031605c419784a50ce6041c1cf822f04b2164c2cc82f30c6a20b2179c18b00be05c403d832f094a057c05e839f1b2e0e520c5c44700ea01cc0b8807b065e3d4402f84a5288a08bc0c582a5122a444400e8427076a0b5a0c5c07b073e111c0b8832f094a057c02f82f30bc65114117818b1645111e66082f2888b454c8b3801d1d4d0bce03d8171065e0e7c02f930305e6421c222807300ea042c08182a90a62026c642444585e609621dac4a5088a129a179c05f260601ec0b8832f073e164c2cc861d0552189430a82ff0c72254c30b41719bca0bcc083817086a34b5448e42f380f6017c981807d0e7618f44a585fb128648e424f4171913e01f65fd807b80f642b412a810700f601f402f8171055e0d9417989ea82e318840b842f39cfa48fa0c5c91112260e520b8c07b215a095a0aac3110642285a03ec07b215a252203dc07b1076055403d869300be178c39b90ad0c4e17ec2fe801304820ed203dc07d02e2062c460807b00be02ec05a810104ea50720c5c69302e101f6083807b80fa01ec0b8857d00be05542f190ad055e1bfc1b2818b15b6197c55742b187160a0203ec07b02e21874659805f02aa178c981892280f705c402f81550bc61b04856807b0c1e03b42ae8f510c3a042c34993d705621dd4179944f20be01f4140838f05550bce65d8c77180a00dc2a985d31fde209c633875d21c2452c65a42b18ae63dfa0b8c05f02aa178c39b90ad0c4e2fd484393950bf617f40b8810720e60ac426a92130212017c05d80b5017a178c3bb84a7094a0e2c2f882f31cde121400b84e70f4d0ac64fb82b1002505c60aa873700be178c7ae86270bfa17ec9ca90872606004c0b88f550bc61ddc1c582f31cde005498982a885e712942538467092505c60aa873700be178c31385fb0bfa4c0c009908717ea3d74085935307160e3ca27807c82ab05c40aa883a84eb15cc2ba84a7094a17c4249844712d5076e092820482ab1a4c0aa417184ea076c85686ff02e2017a13ac10703b709d441d815503b61884856805f0dfe0abc1b281a484eb017c0aa81db0c424c0c312861d0d120ee413a82f31f0252cc1308351065237d46348adc86a328d45108a3b0f7a2792179c15500be1884157815503b61874659862500be1884981868907721a641ca930f01b2144a13acf5102aa165c0ed84270b22187465986990f9a017c31093030d6a189434483b9215a09d498780d905e60d162e082a885e73e8402f4275896e0d1424b85b11c1d076e02f827503b60aba13ac2f304ea20ea18bc317143109d60aa81db05e6017c15486891ea21cec30e827520ca08f661f823d18850bce85681db00be0aa40aa8f510c4a18741798c6f1a750bce3448c6f04eb185c82f936e83b718840aa41a5a47e2b5a0c1c183193d05560aa810700be02f405190ad1a0e2b5c6498add034a293a0b8c0bd28ed055602f8155055e05c402f838902aa076c21390ad1a0e0aa42eb8c8b1f2a293c56b8add1dce2b520aac275107609d40ed90ad1a0e188c30d805f0bc2176c2e3842702e23dac1ce815500ee198c76886170d420d446fa885b099a0bcc55a928d14a9055631185e10bb6171c1ce836507120ed43318ed10c2e340435084971bea216c2668ef50642055226ac07705631dfc49d42758d8e076c8568d0706a2)) (q (ReplayFast.packedGroup 6 0x57424c805f08465034690936527a10fa602f80191801088e12a83e90afa017c15a89a915b627c455e84a300d248e41118aae8997088c57b43e9a60e057421182b504aa017c4d48adb13e22af45678495255e2b4a1a8c73b069f017c1a5d2ad0c4d05760ae834f0e76017c00c825d15360e7ca4882f90cd248e40f581fb0c6a132c1a885e312320ed4423849f08ee11bc565834b1a7e1bfc1af840d12d10d461a7815d1536132c14194910e7619a431a82f903f648e41cf81eb0826056c12e805f0032183c313893d0bf617fc5a983e91596192c6938d0702e223ac05183512672484c4b0822b156a133445b8d7d02c634a2265d4910e7618d417c81fb029a07ac91c825d00be006426589230abe23b42a481bd220d132e39d8635073e104c02f80190c4e24f42fd85ff16a62b2c3258d07166a298450f91bf12c252bc27a822b099623ba54dc15d04ba183c1848e111c0e34846e7907326ea2a6a5b3c6d30a752d4e02f80190bf6370a59ac37924212cc61ed849e87731cec02f801907721fa20aec693069d039e0ae80e6950735841f88cf2869f34c41a74a57811e34e20d1c1a310690d3e1a79375069e09748398abc869f18841a749ab80be26f2475ce071b9e38446d384e30ad630f2395c09f11d50d3e1a786ff84ba41cc376d375072d0d3e12a834e81cf039c997434f869e129c22c828300be183c376842d26ca10547038d211c26367470546ed894a48e42be805f0e550d3e4d586ed0c3a189437f8e0718de373c7098d55094e12941a7845908fa409c9e98f1726ca46cc70446ed8dfe1bb44d5c9ab094a48e452b49ab80be26764ce8d208dff095437f46c3a17a1b0c8e846ff80be4f5c25286ff247226aca5791bf204e4f4c9b2839694af2c7458c8a5714090d3e23e8c81069e2a0c7038d211b9e384c9b28e09236652324dbc193136d0bee72b82fb1a5d17462d785d08e574f445a98b7914461cac5ba49ab933a346a498c1fb1261132e66184cb295626aa2cbc9850d9e211c2cb4a9b80624582375cf8d15350a361b38ab683473acc0d142898dd60a341444b2f8c8a19342a44351817e02dc1a84b2da9220c2243ec87d1c0d09de061809504ee1712585c601126d12b603484ac8b9f173c1124afd8dc617b2148c2911c092a3e0ed82d4951b2a341598a8e95f3017c2164af58aea32aa573c7790a9119b6336830a95c748e41f091ef0af20c2a121cae319e2093c1218d4c8ceb185c423867495cb34b4684829519e50a3614682931b412b8e6b48cf5048e352a375c6eb1b7d2b86109935695ab17dc73f4acb83b60b5a55cd25b15b12ad623784fc95630d9c1be8b66953b2dec1c18a6e95332b8c5724187830e14c254ac37d17492a2e09d813913c929a617e83490409061e00e8187040910361bd840c837b1b643678912836306f40d88204816301fc08380b094bf1b4c3bc4a558d6a13024a9c1b9035a0812481c7131a19227e2968f5e90fb2dac6d341db8242076a42fc80f0bd91ef635987788f4f243c21046438abe206c36785e88b7f0aa44a982ae8163417c0584187861a061c78643378b761002058c0b11ad6091602084770291044e40c8e108163428405882450d2e044a122c245016201fc0858103073e1a5c3499239093e104c212851722ca1ef419b887d10be38e417484439af2116c6bf43379206498c5b743258482227a122c07f0162125c24d86970d261a44221864b0c92190c9c181030f7a10ac0898337121e0e7c29d84210b7e0c9412244438c96192408187bd08561ffc860933f21961082192cd6b2706044c48994911d4e3c2c49c8a1f06960c9458f837d1c090cde3de806128ea09040a78ad713e22b64190927e822735ac98b8309142d02c6089900b02261ef42d3807f01da129c28b8337103238ac6c18e3f08c202c219bc55f0caa18d440c87a6822742840898d6b262e0cdc1f9cd19142d044e22c87bd0b4e01fc076846f02262064058cdc5006638ac6b0906f1b0638fc1e290190161044e233846f006611643de85a700fe110c40c8e2b1ac236d46c18e371c7e38ec2ab83c502260fca523d3170c6a247609281211b920b4a221c91d2872110c8a9481990324cd456c858515b5101e2dd840694370bac50d46bf8d7e378a50fcb05068e210250dc2e31bf9285e6d38d7505c637ea505d2db0f4516ee2dd8c3091830a0c4604033806627e601d80371a85249e2d7892693d704cc6c04995a6de0aba4c8c69712eb3ebc9934963a8a24c9a4a9c26d07290d6e08f835a929705c416b432595260c94502493b8b8216f4604493982e23c32499c6e319fd248e1cf86691035110e2128442923b105486e920e922b418c0a34913873e325a475d0f511d5240e215849b145e0ca45684827807a209a47cc0591cdd23ae688940121bd234658e8a0511722c62460c97f160922ce3a08ed0913f2a9456c89f10a2a2aba445c6850d22206c993487d9c0e35d422f8e0c90c716e4993485f9b5636c422f8d6c909f16e40b4484583de071a421cc5918160a2a2d1c5590b4614dc9bf40339ab200cc6bc4827806e351a40ccabd16f2161c5bb40e181c22b2a407c55f0db234d2406c52d27cd1fbe33683508f9b14fca2447bd80be01fa3d7c72711451e9e6c18db505c638021dcc73b0771088e196822286e30e1c1b84515842614523cdc0771271) (ReplayFast.packedGroup 6 0x522095c92b025504660a490a302312486529946891070b0c490888292c71b8c4b1488b9116440a59acdbd21c63952556c39f1559142e0fb850a8d17435434546ff8d261bfa337c6070cdd264e3938f0090e331644c942158a7a0852138c87104e10af62de82bc925b08bc4964ac9845a30b24c5c01900be262a4afc01900be257a13ac53d04e909963798264891f123c8a0465980ea19624c3c713130d2ab639b8dde95471b7469e450b83d2142a4bdc09512f506762fa8b46833729640ce819b1a8904fe0a0813f004d29666c38e4d0332359208cc1190925235e46b8a5893d316e44f48fd2857b0af49604a8f83262f4a48ec7031239294e01b91a493232a3c925494183b60b422b0c56107962cd2050c17d0141247e48a82d286bb16d41ce8e9906ba24561cf82ff10352236a4b83948eb7494c0e4472b99f6360c1f78d7a802b00543bf80a98152264236ac88d066906d60da81a90e1d1a7699284208d1b003c93c44e1a33a128a17acba3145e0bd45aa44978e560a92137d1791c5504161378c4881531a5c34e8497002a02c403980750bca1a3438980ed020a1b041418335122a144411086d5020e040c212851710ce4b6c98e8e2f0a62020c372865508ee4e1422c803301521d6c40384e08d3b125c00a80b100e639bc346c6970d39125e34b849700321a3224bc697003232aa082c697020906163fd81c6820b005434e87130162061401f82a300ee247c05a810501fe01cc24b491f854601dc346c5dd0bca10bc3038b2f180a0cd20c2c015016206143468073066a245411085170dca313474d8b5e922b4984253468d861e1a3490e869c8dab0374438807500e6489419a826f0a611a76372807719551a2e00c91291281061634b8015030a02c434e801500b243dc737807526be1a2a34ec01511f2005402c830f18624cc4346caa31801061600a80b1002a0164737843526be10d400a8aa303091a2e39c80590d161b5c2128c408d17088402c8425020e040c5fc82a4892f14c419a418d8db2247a0c2c0591cde4d7c08385dd00ee0a944f690f7164605a624684a4802b2b2400a855902d206343ff85e7267e1a349e285b50d1505a665d8169044200540c6869f030a02d405d81010ab2111c34f859f0ae6125a346cc7717ba0fb463d4185996631a20b4c01502d20054346869f03091a3600a855919763d5436a842b01be063434f859f260212942b9842109260a9404f906328710636660801599762b246938bbf0d3a24d43468221084a126432583e10f26005400b80db01961ffc1d886b1261e0632346cac9126a2efc34e868d1a4e32ec1878a5305420a8c05e80e512d209649b58aad122a51da529ca5304b20d949b589a495072a0c6ac4a5399762b244b48a530856037c42b840c94db322c5364a53997632cc5648bbf0d1a349c187842b01be106c42b8c0b181225a448ac6b314a5060e1ce81828dab32ec2ac82a319661b5c3708c66892f325c19a4185997604042ac80bb016a167c2ba9301190a43640c290f70ab2167c2b993010daa24520d0c4970341330e1ed84a4998315d434f93c4997732d434f8cbb192632d265dccb50d3e177465a855900324c040de8334996b09647894cab866a17742f281bc81cb3cf407245b1a73638fa072c5b10a5a0392564cac90d3e324c564869f159242bc6344c97a61214c20b4c1690d3e50ba649d42f02d13216080906098d315644b5c6cf0db21eda0c2c1f3030a25aa633c69f0f6d315ea3690de98931e9415f4aa386ca171c1c78aa2987b0bbc19a4c01854a09846004c31a04e4d7c2174c0f9c7211747134c058d2e128c8239444980326f45bb8f07166d2fd6018803b19f12efe12c833a97631f343ff855f27d64cfc21042e185c2286c6d2411b82364ce2505ca0b0ca9046e08d8b6b8232327a5b4c0dd096d16c679e85b1273a0afa5afc3b714dd2cd6279895495934dac12c8abc86af0bf417f8357118608121c3ca4f070e2b72556c81b0c1a185a553c90f085d0b660ed82d894a7064c5294aa396ee29bc7d38b368cbf197c899466f87b619ba54dc5f70bea2a9a0dbc499067506ae0db81ab040927be00690b48b431de42d0436b94de0dac5af4357840a0d5c5654515955a27bc564851515452a3e52784d915b929860a8801a94bf060425f494f929e258616992db0c75253e1b0835d03ea4b6c547491f8c8a1b3c423894c923b1c2c38987170671246648e82d491df211c2a444d7953a135a475c1b3129d22260dd81af01d521e635a84c48fd31cdc1a5447f9c26381c6d3847f1aa91bfe23b90b08bc3107428445db94be5072266c73707d10ee658e89b3093a2c5204bc09710f10ed69608c0e844704743f4415d80be00640ae873f04460ee426688890bb609742f086ff0cc6108c30d8309073e2b8c3d183b4911313341dc822302ba017c00c86ff0846186c12e8889123e11c445bcae30611222611184cd04ba0574211873f0dfe12641dc910707c2157c34285ef1246206c8908f3686930d2418246ff8446097437f487586122b8c69344cd84460974266464b89320f8a266c15d084613341dc82230e7e189c3258d268dff34641dc464ba61a2b8c24c883a899b088c12e835f0773088c683825d26ea2af217dc2fb10ea2222111c2230d12133430e859d06120e7ca4882f902ae0ee2266c2230b3a))))) (q (q (q (q (ReplayFast.packedGroup 6 0x150c29a85eb1101016e19a839f0676017c02d8279046601d40a091631a7909e623b89ee80b70cd41cf833b00b608cc06c84b70ff6081202dc39f001e01d40a0810d094618dc02d4233873e3fac47382050f0204fc251805b8956016c651402380ee08cc02280b3066a0e7c4738022846701dc212851d09e207341198919096d088e34b801080a7004434b805300220cd40af84770945014e23b805281232c1c58a8b1d1636422457540538022014c34b91950da9014e1ce88eb19310046008805f0032014c2ef85d90c36147439c84f1012211dc37286cf03a2230c0e6409188ee3122008c053002211dc616401180a61b9424d851d09e2139c4f7919f00220f3439c8685012207dc0e68c49020e1a4c683825b188631cc49a8c63050a2a42048c55f1036203c30d8d6a80a714742788223093600444f784e7232a1a14323827900a61c240488e770a8250ac57f82b315ed02460488a5316d6312213cc27f04f214dc2de83a10d35014e278822305121b4c0df83650c82191c24d851d09ce4654878849900a6108c5a988f5062d014e096805319020c46190831129222862144c6930445014e58a8a0500a62c6a111d2b1025a088c1b281bf0512125498388e1163a2c546ad8a04851306fc1c68365025a27bc98381791902400c13f4179a60e2c745028b1715fe1cb4109850302f21aac3dc83a70a26309457b87c103c2196c8104223879a4ac439c84f10dd21c1438484771e861acc357822309463ac44f78e7d04fe33e41449232925f01dc4978e769b1b1c4c38d880f0e09360601a90d31a190af681b82bd0c2d35fe9cf83c49ad711dc36783390a76128a6b2cd65062535a634b90469acb20a489b4d5b82a61cb42894a019de628040e44d5185160edc52e4d4da436246648880b086af0d5c48c49858e6e156c36785d90c32261457348c78ab6185c49488c69a973b3c842903499f339247258e4d22b2391a57cc71919f11e0e3c18dd688572be42154d4598b2221a6a0c3290755256606985f712b134c60a9937298eb0844034872d065a4f04752460b81aa21743058760981716dca2348f784fa22ba285c0730161008e080850b193d0046008802302911fee08581fd020611dc3fd48b3863e0c844f8484b965a3462335cfd51175132e8138a1086df086c1b742538d26094a139c2a904e6518224bd435285e15649e2866b27ed0fe670391791b4d094e02f943528b650bc26580b100ea094c42581070206042c2158c7507f215649e293010bce15cc2ba94a3092e31bc60543f998ea02c402f84cb0856409c0858103020e212c141855d286a516c039807504a6354415483f9082e027c68890e1004e408c47b88b287f3102c0768e131c0e369c6aa8e0b007a0fe224bc497054a027c3f7891898eb132c05882531a61212e058805f0996041ca17937f04a6234469888e08997017c349942f099615642f387390162094c42586cf0f6d212e1cf8d8e89971a4c26545d78ab6212a265c05f0b4e094c0838d93020e017c2d382530aba08ec07684cb0bae128c91c8e7d1c26382c6aa92351b4d175e02f85a7047611642eb945b18ea1b047b34c75a60e382c6aa8da70b5a33c22ebce2d22f236da265c05f0b4e094c2be8061020e10942eb82a900be319c58e8a052472132a382c70518e934f697f8a0a9a73187469bc69915dd34d602f92ac9a5f15d4a2b4d2988b6228268dc61705fe18ea270c4e100f1343601a8224909300bc4244ac58a2e2be48a647bd8a921ef48e8405d891a0172560c5e3002923c60cc8e2e8f6710f42af842f0bda203440792c90f661082337c66f11e12ae633786b4949b360c1268cfa899f2b1456084cf14992a4e55c8a9280a71cc40294981930238b22e0c5c104f9340637c918c87630ec41f2405d80ba0582628c2fd18a133fea22815f18a3314410248b3a1be34441c588b299fb17c424f4cf995960c32674cc0919d133ce10e8642953316eca3148219042163a547c69311950e5e5478a99072d33c62aa8f752249211e42383e699c314e4929907e9197516c858488b954a2b3c6ad8ad6834b34640d248558d221a1440d88551116181c367853a8137026c46185c111952a665478a9889ab037c26a467d8b0a19f2660ce1b1c3a38548ac8e1899772c6457b928d14b919d636786d90ce90d661ac88c28d871b6c36888c286b30d643614cab813a1012255c52d0955325e48d8b6699171ac494b4c5181360d4c6288aca990b24742494c7ba56e11bc7f847098e12404252dc37914b521f6a57887c97133e3477d46b98a6e4952161c0150551080e1618f3d2619049e09382028c87017c5c444bb8e161c043214203813a12ec10144bda10a3cbc13f86b909792a3e0c98a8e98b316149de4b89a5f20432547cb8918b22a3a5c4c58b0b0e2e22634c8f31ea92a660c98a9898cf2c5458e8b0716364e9c5884c598b122e2a0c3c39f030d2aee479810c8f571eac1d1436986d20e0455d4aad9da6274a271c4e31b56154471549258bbe17644928aac855b0ab463942df85be35ca616c55f185931266098a52943735dc50d8da88c573c9c31589ca91d7031c02288ea91df206c4774c2d8ade1952602c55f238219424dac0d301ae26d2600c67110012fe62af88c6978b1404282850717892f4e4f7840496bf3c641ca4b478026198c4004a53808a) (ReplayFast.packedGroup 6 0x13c428e80eb039207dc0e7804d084a006464b801109e2147407581c902f606040e78c99009a10940488495200600d473a8dc71e7a35f46078155145d024600884f10a3a03ac0e4817d03ea255464c804d0046046498381490d5e3f0c0484161937a2dc48338b788123180c0fa85c50c0a2304048414988b20044278851d01d607240e78c9923da013421280190046063c01a8053066a33845974119802213c407581cf12aa326402684250046400c1dc8035160903ae02684250032008c008851d0e7213c4447814901d648a41c79173017e072c374897b03ea24ac357842107be0f740098b2f094503ae01184f101d63fc43828739002214740e58359009a505c4bd81f50842046424a820309360244008851d09e203ac0e580231fe21ce4382835926b90466026842518260044075941709e21ce401186e90d5a11544bd888f0022147427881cb02fe505c08c415597422dbc59f8ba312b2273208ccd7d1982303c58040eb809a1094609888f003200441c681ad192e3c340758aa30232105c20d86030c0e4ac45978dc71a4e128c9378ca30479046602684250032325c55181ad01d6304c1c68f0d0da610f444780230022147439c8617031a0734119845908ce19347418155023210644a981610602095c9b5884b1a4e21f20aac01912ce42a4693890302aa08f619a8a1684671b4c39c8617039a01342128019192e128a0e6c7390a3a01340d686d3031a109400c8c97154603ac1b2888f092a121c651848f066a39f4074825f05f60cfa0c6c48b0ad90136447804c806b004428e84f1071e474401a408f86ce2d8a026c42f00221474278804d039605fc0fa873900461c247f887051a7e073c35d810706b2023c18582d926ba0ad412a8a8c811f13c4008851d03961ce401186e90d5a07d47f887091a7e1a5c57c8334809b10bc026808f0292041c34b833b15460962047c02300221474278818d0391013601180110a3a13c402681cd039101360d6814901d6013404782239a0e097c55e408f8d262a8a026c38d071e004428e873909e2013411181c9029208cc11e808f01d62a8c17d40eb8a3a00fc083896c811f2b8c284895d019614e42bb85790aea07ec080808f057a0f8c07582d304b6121401f8882847b169c3ef937484671ce40a4849904660134349926284671b4c3c94223804606b40e6c42f031b07d425b888112310136026842e8293004427889968283126c983404d871a01340bd93071e1a0c42026c0110a3a13c40e48e890202041c0598997193e2574693844711ce095418440359b220722011c6e50022147427881cf039607dc0be8035242a008c30d862123121b3c29d8bbf02b9008e2788011039e013401a851d039636340bd807711ca15bc0be921503ee34fc01187390abe1b3c29d8655092a1e4c98a404d804610ba01ac4f10022008c50e85e3085d008e01192b10022147439c84f10846109400c86e5039e34fc0e5918903ea07dc0bd80350bca2b042ee80bf125601340c686450f4d013600c8dc710aa013421087132569013620d83dd0cda1e8c33a40358022147427886e5039607dc0fa81cf084a108c3d980238022147427885b71cea072465381ca8023004423b80350b6e008c2128bd28047004401a85b71cea1474278802321fa1b940e64023802200d42db8e750a3a13c421180230ade0e3c0e6940321b1008e0088417082a102c00c80350b6e39d41e684770a3a1ce4278814105060e3c01185e5129a07342b290d9012a011474186b1023e114c4898339262e009c23e8c3f18ee08f4621804d11261e1c3a28e8f07b208e465782f1193905060088423181600d61e68011006a046639c8d111dc648a41c68f2e806b11dc096873909e21444360818f02323d0c879811f0c6612142548ee3093206fc32a8971029247fc582854b1a4e00a40a080350782201426f411980221ce42788e83023206fc4bd41199d06004428e873909e204640e687091fe205f420341199d0611dc008812d09e21444360811909c61a4c46590030846100208ccb05031e050401a8827023235fa01acb051ab238b46f38dab226e021c01a90ba82332c1422d8db11aba37b471e8119070905060c78e291c8237bc6b29042823320a418940539c26355435f8e06802311dc008838f00ee050405b82230bca01142ee80230fde178c05e842f00a6147408c88cb04ae20ec6374119808a294c32e84a3083a247408c4223802205041e680b7008a014c011838f25621ce427891730e121ba47f884771e862bbc3d186b3232601f4111801108ee050405e868d23fd088e12d8d071076088a0a0c011071e05041574223851a33e20a0c011071e17942ee83cd0bc64ac4278851d1e8639dc64c8053004601dc3368e7d028211dc8784141839a05f473b8077027e31342518cf9092e096c683828c80b7095c058405389e200441c780530c8e1a14384807722e61a6c28e849b09ce46543498023093643c418384710c961094819825b1a0e2abc1598ab680a7147424d84f109ce4654323869321e200441c78685004601dc39c85e30bba1b3c5a3830700a6016c626825a80b702f4998825e80a7171c349832480471a5c1c7873909e2008c1e68ac122e61c2423b8aef21e240cc5df402380ee503c05e8d4c80234ac439c801100a6088c01181bf0352109402f851d00b6)) (q (ReplayFast.packedGroup 6 0x157c0de450980be005474c8f4d0bd113c605e838f078d133e488921a878f017c157801505490ed68fb89c2872f1cdc1a74097812e09f2150c05f00321cdc322893c853f0e5c70841ffa04e10aa0cdc19b14b2359c0cb8d8a835f16e414f941f0769005600a82530a12426c2784015802a157c2dc822d035e1b3c36c9155054232cc3bc801306ad06be42780158abe45540ff855f0b7208b414182a11966486c00a825f048206bc43186e30d9e1b6405483c703a2020430b92371ef6133c601841b16d21832267c35f099e2cd20d7c01504be07fc150921b1eaa157c2dc85e70542157c2dc86490c8a137c0d740158abe16e400a9327078e19245df45098abe4552278c01500b51386447801485b31c8c16c44df81ba1ada268d423125912be109837b26f621ca24bc72d0e662e2a158c7310e4e2ef212ec2af05620aa210cc21904b9106686784b10a7e106422a91f50245123e20a8ac487af013c018855323460fc4123856b0f9e4584915831d202a3a3c30882110f76411218ac3f10a9e0c520eac089224a07542d682951b0213446784315a456000c2c842638aa628a2017c24d00a200bc42482251d920c5413182110f0e1ca488083d6847308ec0584149807e4992037c2470ad6013c01791a10f0e3a3c11c87890e8e1e343a9855107e2466c037942102921ca4397447194a2450c210870b27f10ce655c8338885b4cc486b805500ae29aa200cde508020e7c32483348803188430d805f08e210b4200805f003219ba200c7370c36165c310861b00be11c42ef85d90032100433184a488e3188430d8de50bbe176402f80190846125423889250802198c19a44018bb215ec2004471a2ca0962226c3211445111e0e78d50881707d40f681c88803017c00c8b2e87d3167425343df839e29721e5c477245e0204008913487733da469343a78d26194a1bac7030e161c4c0e54373847602c44484145828a0e7c184814521f231ba0a2c373215e0dd41b9869308ee42bc2ad8717008a09540a284e1094e0044861437584a609521b9d0af04ad0516022814505121a321b4cdb31abe0a547204367848e207c822435980f60c3405d8f5486af157c4c2896a867f1a3499884a71ce2015c02a821f10fd0c96988855b0c6623b218bcba5173a2d8c5aa837317350c4631c83568617231479942f182661fb216cc5f70b960dd2169c36924410b361bd836714cd0af632d9132856710f444480c6851b16d44c741af8bca01dc3368d190bca178c14185a7035e3a34006800f22224c5c79d428984a6016a142c55b222909e60ae85a684c715441268ebf07de12ba11fc551095e05ba11ec25300fd08ce0cc8d80840706e42f08952839b2164651844c8233156c349846f02324ff20e5c6170a76400c0e840e980221fa421a409b839602f405480e90022026c21a41cb8152453a0e0c05f174106ee0448e9d10523f7a0d7c0b101d709049ba94a68153178c07580e9016e02a412b40eb8162178c00884350022087405e864281d303ac8a7856308e603a20bec8fd262505ee00884a682f319044a240b7802202dc10e80bd04a6190a075c0eb1f3902de05b8161802210d20aac1f71089046636d86d10f462b9a075d1890ac103a605f8e90816f017c008842d0bc60e3c15780eb023213cc78f85ff0e6e028c5f98d3701d604642798f1f01462fcc0dd81af016e17fc2f1838f00ee1acc357945d01d20814210897315e903a607490ec8293013c11f8848823317fc2f1873724520e3c03b86e912aa156c474897b0aea2eb421040eb81d607042f1914e81eb156c25585a481d70e3c39b85e307d2156c07580f503ba057207ac3cb211a2552075c55d0bc61dfc04dc38f01361c6c38280eb055e017c0dd81af04c60572075c38f00ee17ec2fe80130e0a13cc30082a728c20a0482486352162095a04dc737071e01dc01a8627055e0fa449481c1120e13cc69c403580be008e03f815c80231ce4011803500be006400886930c8e190449e404d80d226a2008c04d006a017c04d843d266203d425184f10a3a004408c888f084612ac80183e51dd24ac46e38ca3066a0572026c0f5006a128c278851d0022017c04d8119009a03ac01181cf039247b40fb8181041e3c340a4944306690526983836519022814589813902f103d6278851d002200d402f809b02320134075801900461ce424a89170c8a03d40e781c923da1b4c0fb820f118605244cc862681eb00d402f8495260e013404d8161111e03ac2118023014610f4854933101ea0f8c60c4149806a108c00884f10a3a119c7418a010c9a017c00c8023122e03ac39c89030c2e1b4c69f8c7a8137013401180110a3a1ce4278838f22e6072c7f8809b054d013601a805f0032008c008851d0e7213c4026838f12aa02fc7ae81cb07d2156ca25817b05990136278851d002200d402f81190c021ce41d087a3111e108c07580190c1e008c0268149087a0554363814d10c2310431391f903f61e942b9859921624854014854908b212542d58999060a0c3c0be418d8aaa173a0bec6c102f903d65838b1113662c5407a8a0482fb0d140b081a326c5055601a860101d6008c39c862727ae4f620a4c0350022147427881c903ea053208cc019001e005c6098982809b013460982d681d7008c39c84f101231acc93a404d8eb6073a01ac88f0022) (ReplayFast.packedGroup 6 0x17c5218b8304260afc3e2877304a234c45e5425180be290c10982bf0f8a1e5c5c1806d093239ec118c23104a10afe1d1899306fe2f340088a8883ef017c0478b2b152e282439885970f921f1c40a88331612109c7e88b21084a2ca2047cb3f011e07da14bc3171af907de0fb80dd052e13dc15f83ff0946042c3db429781ba155c15f8015052e0d9491785170796041c1ef42978d2e0bd20c2c21d1222041c0c2410586f60de452e408f967e041414b808e84e317c4862410590422cfc43b810504e107de9af805f04b207dc2ab42718102037415f826d26be18241388013072a35dc18bc22914ed041659f902708562cfc06e82bf017a52cc10e8877099e155c187810526be01d427882050be2207c65087130a6209b42728316904321dc59f84a705ea088406e805f26be041438986090a62502412c453180e601d429842cb859635ca40fc70700820114086481b8e6e1de21abc6e500ee0d5a004cd9b1b62351c6d78da50012342238ec51d0e3917861f183e1002e3c3483f457b9fe215ec2f0480f9a4238441f78e088833083452e406f80de10622edc06f0bb5178603785e08cc701bc331460580de1812168c06f05a10dd60378374867301bc19c480b80de4a9a19fc06f067d0d5e0378356885b01bc21641b580de06d2101c06f04050ace03782b2839701bc0e5411980de0462402c06f13091fee03788c68fdf01bc49747bd80de1ef23f6c06f1a351fa603788468fbf01bc628431180de0c423dcc06f14d11ede0378cfe8f6701bc50547a780de33a23d2c06f12811e8e03788ee8f2701bc5fc45a180de16820c2c06f03091e06037894e835701bc0d5477b80de2d9a3bcc06f15dd159603785648eb701bc535475380de2b2a203c06f080d076e03781da897701bc25d474f80de24ea399c06f12a516ee03785ba866f01bc19b472f80de217a395c06f16451c76037895c8e3701bc551471780de327a38ac06f18811c46037887a819701bc065470f80de20b2299c06f0a6514ee037853a8c7701bc31d470980de206a36fc06f0dbd1c1e037880a841f01bc10746c780de1eda361c06f0f451afe03787788d7701bc3a746ad80de1c72091c06f02451aae03787148d4f01bc387469d80de1c1a34dc06f0d4d185e0378616840b01bc10245d78d26119c2eb46998d3e00d2347c24102ba17b400886ec805f1cac6b68d7b1b0633ec0cb802e8d0745e46b6467584223e42337d3d50d6d18de037880e8bd301bc34c411b80de046a2eecf6f0b0a34022e2c05f043116b61649444820b00340824559845202046bb455784aa13de129825689eb227ca04449f80de3022246cac50c6d041600e8104882722cca3b4229831e04cc5458a2e811708a404543fb9eaa0be21efc841076e0f7a1d0c06f090a104a1ced0df0d390dce11d80b126d50d9ea2c896e869301bc2ac868f0d06165440d80131a1d0ab603785dc838f04cc0e3409780de025a14bc0dd04da0afa133c1f30691082e1088f73207107f62b5836683ef1a5498841efa8c24d1c15741c78642361a0d7ce290aa639020cbc5550aa2390a0aacd350869051609d89e0815f402c12c406f83fa0f3413380a3015e42bc2be8c4310e2016c8578c6f18ee02bc61f8bdd05d201ba057c197035e31dc1ce83a118e6318c86f8c7f015e3f4c85e827b19222ff42d58553052e0dcc6218d81070633c2057c3a1073a437c63f8c77050605540a28bfd006e02242f4818f015e1d743c68c7706e634ca0aacc73073a0b349dc8154832f082c13081af03de07dc5f982ad0146071c152819714b9082e13081af18ee05141b982ad18862ff444980870f1a1d747ef818f0bd1065e0cb8c14835f06bc0fecc15213e31b41718c42835f0e840f781fd041632440d78c63028a2ff463b8c430aae0dcc01b8871044a1e343ae8313031e0e743728394841731dc621855706e605145fe803710e208943c588250f1a1f5c3c387db025a0e741d08f1708b2082c63190df18fe36040ea8e9d011216b41fd818f190e1b04254920c8417155c01b82250f1a1f5c78b878b104a1d743c387f918b6082c18944698a9e405a1edc04f0062153c2b583f11041099e5fb814517e5082e1058eb704ce44b4189913709b21c8c7a7877b1dc10e7e31984688363145c237849f158a107420d848f0a2e11bc242848d09160f6c33784f724621a4c1cf81b1254e14ec03b84350da213d443c855f27290e7e237922f246213dc1d0839f03de0e7438891450dc61b9c04d89f7213a171485e946b13de071a337c6c3228d19b628b846f093d198e2af88ed0a75197624291188c731cc496f460d8476183231bc0bd099e3282308c46f1ad118369e8806b00da267a302c6250c3a34ea300c20d225d17a61ce82cd18e5065e0cb8c7285a3017c16892f512c204848ec45e59c0a36a446482e9232a35da2f1c39f0ce61c1a2e7c517038a173a2f0c54911d2206c37445dd820e10b208dc11b1ce1176e0f981eb03f6076c17e8f3305a1146628c86db09f9173e3738ab4861701dc18541d58aaa07520bec22d02f916f62a793288b2f084c6a0459183e63382100c201153115e60a288ea899b188426643ff865e02c2071c0e307fd005602f801484ef09dc063435d8b660d722b6d4311761159636e85da8ac3210c58245138a7e247a288c22d13d90b861b282e0837b))) (q (q (ReplayFast.packedGroup 6 0x140c280812719b630ac0cc84610fee137440387d503f23c5c66e8cdf0d2618841ab85d6824f06840718bff105200dc1fb87e7100e059c3048127031606ae349862106ae324a0c5c82917fe0fec2a780e319d612dc61b416782be14745ff81a107ee1f6c3e780e31052116416c8c3308b630bc0b38c370a9e468c9f48bd707d606ac61441678342057c1d3869303160d5c202816685b311640d0815f1052140c230845f19c60b6467583a7031600446fc8a7a85b3057c28e81a11052153c8d1946517da0fac66981ab890a459420e83a0831718cc28d855b074e1a4c94786b119161b1c243818a8343145c0af418188be4f7a0afc5030a02057c5d7416781c620a45ff8c2b1876154c9f4415f82ce06c42838501172e256c0b3815f0df607640f186f1034211ac2598b9f09fa14640c0891b176e4b2c51a41818a0214140c08ba883430b642838501172e14145d4815f14a210840fa81a103550b662808507172e059c25884b5082e105429d81ab8a022edc2828ba919462d5c37d81d9063644ca0c0c4870c2d059e0af850114fa038c5ff8c890332305a0afd3f501c6140c0ec81e50de214040af81cf23da0d945d78181101628d44e983a90f921da433a8b7482bf057c371844f02be157c9fa850109d22f1c4b1860f0c4614cc2ff86191316110419c415f82be06c463e415fa7de13a42758bc70a022e7c5ba815f09e20e9c647415f81c620a41de8c3b27fe112c32e83a719ae0fac67740e388ee12e407184c50926140425c80e302be3e545b28477173e04b437b81df03b21bc45dc837702be124c2808507172e12e4071812d03b2078c0f28f9b0e1a28d40d594a313a6059c5ba41ab873e11c20afc4930a02256c2838b9708e218cc23b84530972038c25985bb09fa0b640d5815f0922157c2b688ed08410b6620f853b1e1d057e238863308ee114c24985070a022e5c25c85bb09fa070c5dc84c701c606ac248815f12ce10843ca8b410bfe50045da8b6505b227bc6d18b188b7712e423b80e3098b4ac4040447188ee12e424980e3025a141c2808bc7172e2e7c2dd84710da213140fa81b114a21082238c12d01c6124c25c850108ee2e7c2dd8507172e2f1c27e81b108e116ee7db850116ca1bdc0ef81d90de2456c52f8bb906ef0ddc53e44b98a0614045d7849388ee124c2818b730a0a12e45b8449381c604b42838505080a16ec2128493172516ee096840501c614142dd8493146116ee096840503b2078c0f281670a0a273c25cc0e30927020495884990ca51016283850303b2078c0f28b95146610940b389d081c711dc0718405084a04b40ec81e303ca141474d80110ca612645b88a3102ce273a202c477010211dc071801128a22f4a0acc1590c96194a0acc0110101038e2838501172e2f1c20285030a02105c20a80e302b23d0c6518b5a82b32f1c09686fb03b2078c378850116ae328c75884b90a760c3c5db90ff1469038e20b80e31e8612e409681d90de2140429d85ba81c7105420b8bc7025a0764378850127de038c0ac84930cce16ee5db87bb146905662dd850112b611dc5e38829077a07cc0f581590d56051c1d38d2716e9187e28385030a0a14045e78423178516ee28b8ac5082e16ec096850303b21bc42808baf146a2d5c25a87bb0a762eda1bbc377257d16eea2685bb27e6123c65145bba89a105430f446d8a76194a202c66d232a1e543c9846d080a003480244059e8618d408e879508a619cc20284170dbe146c3489062880b10ac20294070b751e4e2838503210a2e9c5ca8415194519b63ca944d0362187e651866c89e32ffc414803707d613c230cc6e308de187c30c86930f25049e0938c3a8fef140c2808cdb18561fdc66c412799da049c66f4829911e31e2272c45d27bd11062da86e308de14ec46943af89ca060410f81c882ef0ebc0bb8bee822f18b408b8440904316dc1ab915e9027140c28084610076154c9bc479787d6092c7b1471d8b6a17a20bbc5070a0a05da332c7dd0a1d18261fa87e3106914c60c584c08a1f141c282927a824f0224283850327ba12da065c485082a0f8c5e281270a3a032a278c24b1df9133e66583ef17c9132630d92c8896f140c28093e087f70fdc3f1920684973af41d7424984922f641278c548493092c1248bee813b0fac1d74099a8f6105404c809d0e3a10aa1eac0371df90146283850500a20fb41ea416780d219d47e0816684130c24a158d18810f021c0448dea80fb0c3c104823b1a3219a496a80b107f602e4059850f11ce01f410e805f0202132438c875287f708ec68c820901620c3c1fd43ff8e1a484c9a4439d842e4ea217ac96707390afe39f8626846301a4108881110261dcc3b3816d03ef078433a41c192ee3a92047c05f0462023c5098b4d04260ca457087c50f921dcc41f881516723f446988b4b1692126433e8b4e811f409c04781f7016208c406e84b701464c3c0e082bf144a279c51e858906f6241215fc7310652165c3e287c90f8e1dcc3be8833057e0dec92042bf94e2109c5424251948204cc5434231811e2b420fbc08f15a2017c5d0825104620c7c0fb42318436084c52041f7945e2dbc9ab87c50f2e07dc0368589046109460fb808f063e109412882f50426083415f89e7107200443e5866514890bd65b793570f8e20cc2138b90857f28942138a3c84a3) (ReplayFast.packedGroup 6 0x1a4c2cf941d0c3a189402f80190a06140430f848b27e21fea000c00100060014003908d198d001e000800518963354087800307e2001c6148045216e334c7f580c508b63342003c007000200146258cd5021e045c668846700de334c1759135197e1b04372881319ad01be000800508ce18cc003869719aa043c1f88c4b000643ec0378cd7013a333a003c001000a312c0018cb1000e334c85b8070800f00040028cb11896001c038c2e91851001e0008005000e119c658811f00020014625800305ca46dc65f40078002001466a810f07e2312c668811708b603146144005824e032c071810f00c2141c0d8815f000a33ac65c8ce504920ba422d8c3708ee001c66e841504b62b7a003c00319720ba461b8045117e0262002c15f0362049c06580e3021e018428383f1049a0604644824d07e200c428385030a0a320c22d884d0f9e1f643e887db0fe61d543a3843b0872001c00285290a4e01c41fe8f29064e32da0c0c41504b62afa0afc1b1024e032c08780030a0e140c2828c55189e314c1f8811708b63034022847716fa24fc5bf8b8107ba105460d41278196038c08780610a0a049c62a8c45090a0fc4127815e824f043c03080e306da032c071810f00c214140938cb9090a0fc40afc25b1585049e09384670cb9049e08f812905d20b6c60e40cb911e311c0718cad05d2309c065811d05b6326a065c88f184e11dc06540e390521a5c0d883cb01c633ac61b812702ee3392093cc5503021d343ea8d2881c70f2c0d88697021e05dc64181171866116c071410f8002140c280812702be043c5f38bd903620f2c5f68bd708c222843e787d50fe6201c0c084db17d61b04233913482ef119c24284a282cf000463e410f8002043c63e415f8002000c0af8be1224e32c20afc05b17b2000c17482db05ca2f5c5ef91bd17c5049e0008003024e42848938cc6824f000c8468be4822f117c77c884c821f449c00140e38a06141442687cf1d1e1fcc21d8117021e307498b82ef01c503f62ad93a2818b153c01883c30fa21d1c3ea88070fb21e3c3e787f30006028c37e850303b2079437885050a02093475f8c83087610e4002810f0a4e1d448dd91b908f216340c789fb09ba0a4c6624095812a1b94062807712190256a1887ff012903161ab86cf0bd10256486855b278a1c742a440518ab6132440684bb0bd24f12000c0510002119c04a812710520fb4062815f17d20fd43f2866517b50316001803f020e424406280fd0185049e447812718f102560008051012a059c0bb83eb07da2fba0bbc88f099d059e2338c3882bf0144447815f199a2f940d583ef1995057e02883eb07da2fbc0d58bf0812b223c63c8003012a48540008467020e1a2c07e812780a20fac64740018002320a028c00100a2320a04ec3f50fc6301a028c88f18f2119c0018051007e041c848921501860a0c04e80fd816e0e9a04ec09d00a208e462a88930f0e1d142878c5e80a3027402884670c66000c32a86970d2632e40bb8bef0fc21d5412490ef186e0114851409d80a2119c319857d0a9e15a404e8745103a03f432a86770d2e163c1248c4523362f8207ec09d0e8a20742b4805108ce18cc1e78003007e041c11c80190b7a3ca43078677086a10bc8618011121e295c06140518a9614d42ad80510a1e027462f4051800614043a287cf180e205ca328bd9181a3aac1ad80fd034e2dd410f86a68003000c846800100a2309c23b812680a30144000815f27bd0146000800308b2049c028845d1992173c65e82eb188d049e0008127022e057e3fa87dd0a1e3172093c12d1936047406540e3a08a3042065c00314a601460018fc5184d0006000845b08be116402881170fea1f74065405181c601443a287cf2346000c09390b719d632942ad8408824f30dc8868c3281c7049c00180e30006041c3468244824f000c5eb90b717d9038e1568c3281334014654400180021f3c3a287f327be032a000c5030a0a02649ef843b0872000408785230c520f0c1f583ed01c62f5c37f8bee81c7091461b81ab106a30ea04cc7f50fba0264065c09d0a1e000c0658c5f0d26094c6088477067d032e0288bd701962fbc1f58176819711dc2ad86930796411c5ec8be105b62f7a04cc03b0f2e1fd43ee850f18be143c0d5883518c1000e0af851702ce049c5ff88290a061404644800301c6066426e8803100e1fcc3ea84e51e2e07e4065809919aa1a4c41040cb824e335c0658ce681c7057c28d812701c620a4614841525c202640c58c1118762f5c1eb8c370ab61a4c2ba940d0b3e169424a848b027b18743fd400397fe20a409380e30342000c61b8693104230ec78b82d90f9d000e5ff8829006e1bf437b85070a06077c0ec81e303ca1414280819909ba200c40488070ff21d143b6875f0faa01442878f171142481c1df85210a3e0f6400180051fbe02ac09e80fb0eca1d843b187730f421ed43cf903905760b74173834304d60a620c5c15f0a36049c20a80591cde459475d864b0e2a1b0c24a8bc10d62193a0b3c8290316118422f8ce30496334c0b381a119d5059e414818b08c2117c0b38ce28317038c4148c3308b630bc1258c290342062c61b42d98e8a143c608424b8196049a0d0c8290a9e2ffc01b83eb04960f020c5c0e3105230cc22d8c2f02cf18cc22c9482824f06840718bff1052)) (q (ReplayFast.packedGroup 6 0xb5484e921702ee060c0934177a13a0d1c3728b0502ee192484e838b071a2bec20c8af70cbe2c720bbc63505aa003c84e838b003a0e343738d4b1d9e485c3ca92530dca05dc38b8a1f0d0232ec212886b079235f20bbd09d07160e343738d4b02ee297458b8b1324fa14320bbc6e5024e42741a38b0482cf4c1c4f288e31ae9058631a816105ae003c68a41618c6a059c007838b0ac6004c0b091c30791059e1c58347067a049c00986c1160a059c8e184750d0236146a18d6d1ae216bc7918e930709059e31a856302c311cc32a41278026049c1c580c6824f18d4009932a81ff438c6db40e381a60e72065c41b07c102a602f801911d9004e00980cb015201bc00c80111e26038c1b2838d01fe049c219815f12361dea0afcd19053d049e0588d07105e340c9748b531a3252bc37540ff81961594071c0cb1e2602c400980a900de038c68c8de91339038e0658f13016201bc00c80110e6a192432386410d26341c07186b31fe6072c130891b11fa222a071c0cb1e261a4c32080130e6a01bc00c8647127a3b8c32480a90022179458180e30da2072c48d843081c736cc1728e0e80271b9436786d90dc6032c054806f0032049c0e78e7701fe0cc419d89230c9230d400980e3232a41fa07fc6e50dc6049c0e7855f0d9e02a4037801908ee0dd407f86410cc618da07fc6e30dca049c0e780cb015211dc2af806f0032004407f8d190942411c1208de11d6241245464127819602c4054806f0032049c0af80ff1a324624347415f8152157c3678007259214ea093c0cb0abe1b6405483310676248c00385ea81ff1b3c36c88050b41032e06580ff024e06cc02284770e0d049e065815f01221b94054806f0032049c0b08a9f1aea38141758da682c3001c1a48256824f032c0938ff301221b9405481610c6a03a20b0c55f02c2001c200865482c3157c37286d901d2144c2f540ff8196024437286e3015201bc0fd85791759032e03780910dc61b940e7816100221c4c36786d9019611dc07f8256819718bc2af8687019619520b0c01102c21904973416181221b3c36c86170e121b9437181cf02c23fcc8ca8e770abe01bc00c8549121a095c83f90ac82c3024437286e3039e157c36786d9015201bc00c816082bf02442af86e50d9e1b6437180a900de00640af81cf051605862dc81610c6a1e5456481bd0ae230049a892f282c302442dc86e50d9e1b64054806f003241244f4827f02c2185c48589ee82c316e42af87130c5e19ba0afc06f002210d409380910dca001c0af80910bb201bc00c861b0379057e19a8e7d0521049e048855f0d9e1b64054806f0032413479585b9168e412431a8ac90f7a300494f40a19c0636dc1718d848123024405040018002079a08bc0010e95043e36e86d30c2d024608787371a06164c0378019000a049c32480110122059c19a409184aa01bc00c81270c92043c68185930e6e001408b8091099a1164008823b01521dfc2ae868d1e1a057c0b08e7d02cf178c252416191c206fc50b415f953e0fe2093c17b024e045c087806f0e6a02440af86d302c20cbc31d80e882c30064357817904ad057e087853a824f0f2c03790f12066095208fcd8508c2390208bc0110152047c3738116823f043c36d86d109e602a4037843d01fe4d0a087c10f00de004408f861d0861047e0378019021e156c48d85ff2599043e03780190132181c3018b2f002248bc12b409984ae047c93b810f015201bc0088099160a4b1c974411f821e004437380a9022f210404c410f815201bc008810f0dce42dc96392d30566176c074410f84b201bc38281ad037200f63539330807300e468b8daa807300f401c8d7881ff17a43bc40e994360b8416f8d6c816f246c24f40a9815202dc03780e881f313cc80140e39fe627bc82540cb880210d2062c30905f23462050c06f02c1027660784431c7101be05084770142191432480c5013a01bc08080b3017208744be875301960cd4071873300ee3fc403d40e381421924065833b00de0274083805f1a7e1c6c12c40cb80de040410e80a10c8a02744be87530c9248ec1f940c580de040410e80151fe602f402f856f0ea6028404e80110c9219347b4805f017a1cbc635805f18160cd473e84671b11028603780bd00be0044050872f227630b2050c21d00de040440f8107014214d411785470caa03e406283090662285a062c22f0d2e5242050c06f017a027410e84e7020202cc00880a1035a3f0c9ae8098814301bc05c80b3002233f438b409d80de071427980b900ee02cc08082710eb501be10e801100de190a04cca05163201c6190819280df01bc03881c300ee13cc0588103030901c6038885700221352038c21d002202c40398c4d06ca0e3c4a880b100e60874626838f00e201bc10e80b100e631340d481030d5a1aac102838d071e004421590270132005437086d70142105c2b087831845026658288c125d209ec35c94a280e3017c432406f80be00440378ca112aa486c12980b1123208b42a1853504ae0c3ca448193120101be10e80110c8602c403a80730dce1e6a005c0ff04b1001e2af8f690d2e00d43108194800b156c3618548800706b4101400182ce06c400081670ab615d4349859f00be0064310800302ee189430e86c30a92001447f86b51a5e47cc0058276800b00040b3855b0aea) (ReplayFast.packedGroup 6 0x10aa00bc2171849001e01180071d520482003c0070046001402f801721aa18f42ff92ed013203d409380e300ae0154215842d093614741ff813b20161c64096413b89360ffc228412d95623302093c0230243001412c40e3a1aa015c0934023800e038c39d805f0032085431385fb0d2e250c7e2802282230bc44f0813b13e903d639d805f09320d2a073c00504bd038e23d8698818301640734091a3d23cd4313408380aa1082037cb3b01c6271201cc0050b8900261ca81710735001611d8621006a223c09e803901ea044400280090b3a017c00c808322f2116404e832500dd00261aa836910822b9458288e105d2058c6db8d4703320482002c039111e03d4088813d0b3a18842c9805f0032183c060800906aa0da423086250c3a181400286c10b560242004c12d0182044407a8039027a223c01a859d0c4208ec02f80190c1e01bc192809d001104b6060803901ea044409e80350c4208ec307845908ce00268bc89f91b6636dc6b68da51b6220d400485d10c5a1f3c6cf87f306cd04462ce860500be004c9f286c10072020c096823b0c1e3b1444940979aea0b6c6b940838b3a166407a80831b4e35b416e82e71b4a059c6d44083812e00d46848d9b009e089c01c80f517ea35b40608da502220eb40968553027a36cc23083c50f9e1d0c04187f30b3a119c6d88c950c5a067c21f8daf08fa12a42018423094904b607a85990b3a188409681771b0a0ba470941779b7e35bc16e82e71b7237040b3c053238d04b607a86210182028201cc13d111e00d42cc85930476017c00c860f02ee00e40968e291b5634946ac8ec303aa16ac2d78e250a92379c31786310c6614c4688412d911e188471640c1827a030402984cc8073059c4478dab007205e41748e068073223c0b3812d007218847168dab02ee04f411d805f0c1e1b0400984cd031a0a742d78de682f304b4060834482ef059c447862100be0a0c1cc8c8d182636ac71682931c2a04b427f834482cf223c01a8167079605720b3c88f1af104f6237851707d104a60209033036a050a093c0550e6504963418d7882430ecc6d882dd115a369207ac61d08ee1674037409180720d140d180a0806b00d4048862101ea11dc237805f12ae0f7a048c091006b0a0c01a823b01ea11643bf90a107f21a4c9834091a1421dfc07a80350c421a4c02f803d024200642c9849508464244302847708ce11bc349855b0d820244322870f07222664133886b1b26059a090c6930efe2fec349805f007a39f4090403d807e424492387f10079048601a8621047603d422c877f214203f647083f8806b42843bf803481eb1a4c07a8097a816017c00c855b06ea1cfc02f80190d2604f2037c81b0ca5007634985cd285e516c08c400b845e002c296855b0c8e193419a833b177e0bfc17e807300ea00740c38221245d007603a822f01be242490782cf039a128a005c635045e002c0f481eb03da088403786b311d20b5c007801d0e561a5c13a8bbe80df025c02980fd001607a40f5872b0442017c31a873500de0cd207ec6110dd1025e00581eb03d2014c37186cf002a0d848ca80fc8017014c02f8635045e137c00586d90d9e005409487810bb60bfc48a87a3012e0d848ca80150dc603f638b83c7088d025e00a805f045e07d4092875301fa486c98588f30bd5002e31a80530016291c3a982fd0d6608141a980fd012d039e073842a81fb2ecc058409780a6025c3088704812f002c52386350ea61acc02f831118e21ce4037c33b0caa096407e9260801718d426f805300be08bc06d8097024223cc1538697066a0cec037942f0015048604b8053078d025e0fa817700a6025c799801314ba083418782c90241025e06c81fb02ee18d426f8053012e17043a78655024e23420bbc63509be014c141935d02c207ec0808a1f041d05863ef8a46825308bc48780df0621049e39c934082430b340bc406f803a0b3c1404053824e017c0bb863524a60d940298717020e0424080812105fa056c1818255056a1d4c27f810f244a269421283b125fe2af42e683b880a7223c093806f1d3603b40bb863524a61b9c36e86e5045e1b0401981610252051c04e8d1102f60c5c3268649030205f454089e5064e014c17f810f121e0cda0c0cd111ac635646a78553106a16bc3e98825160a17520bec199035e37bc7f78e4082f700cc6c28d711a8635e42a98fee82530584093806f02ee18d492986dd0dca0d94094885908ce3ce4244838b0ce608040bd41618c6a494c3738f7b02c2119c31f41618c6a494c3738f7b024e01bc74d86e5045e02740c2864902c2003c78684ff067a4c1c3cc833b0cb2012a0b0c12700de05dc31a92530dca0d94117816107160d1c1678931121205ee0bd820704090586373812700de3a6c31a92531ef61b940c2864902ee1b040be82ff02c105f61c8828302cd058631a864d021e0b5c00e817d0dca049c03782a90721049e0bb86e70dba1b9436986350026049c0b081810716465442c82d7290200740c182ff0fda101c0c2864d02fa0aa20c2c09d052d060e372818107161b9ca408859232a0a0c0b0812700261b041548d11013a059c324829682cf059c9838d751c0e35547098e0b026606ea0c0c6e5024e004c1b28391133605ee50f817b064228120bdc2c9143e05e652e8a0502661eac17641778c6a)))) (q (q (q (ReplayFast.packedGroup 6 0x126c05b409780e202040c6401782da28dc00b809b00e20dec7c78097133e08343988a231f5a28b426581178f8e20cc3e487690e623b8480983d2816f4f0c51a409782da28dc00b809b00e202dc1bd8f8f0f9220547e88a35093605e404082291ada014c04b40b7a60e02dc51a8a39002e026c038820d02da066c51b40b7802e026c51c8071041a05b451b8425145a288c2fa8585260e05aa00bc16d146e0c3c0e2801100e218e43e38833016e28e400b8425145a288c2fa9358802f02dc19a899f016e28e40b68a37061e071400880710c721f143d6837b022e005c114849d05da16b45184117838a0044038837b133e05cc0b68a37061e18e43e087851466143451784ed022d05ce4478ac0822f1ed40088071041a1ce47f887850dd23fb45198a2102ea3e8c76b826105920b1c1868a11029e034c08b4017816e05b40e2801100e20dec4cf8a39146e0c3c31c87c10f6a1e843e48769041a08ec1c58a2102e6073c00b810e839f1934322899f02da28dc44e889b0be6242c48793ab131a2844315854d07a6013c1329132816f071419781cf0936288c187816d146e267c0108a2d002201c431c87c90efa226c517834114661ac405b41cf802201c41bd8a190e72126c1108179010208a41c58a21039e0b2a0e2ca35061e064a0cdc5dd144505e62ac807082db05e451a816d032505e602f899f042e05e451c819b13e2346489787c90ed207120cdc19b00be267c06a817914721cb40908061260e3a920bcc05f084628b40bc8ddb133e035451189f1009a225c75287610dde1fac20883d1040b1264518417982f20c3c4a441c59446225c0cdc423145906361148d74830f004c37283b700e103ae1db8186810f0e4c009839080930c841918a4a8083041c86b400f80be066a006c3cb0082095402082b5008a003402480eb001e038423f400f801a01140078939010e0104024884b26e903ae043800d00820124022800f01d64dd449c8b2c81d70114024800d06be11fa043c0410d260632006c04100920034043869304f1021e020825480532b8c41d400d8092010414180eb1a0e097c1028049008200a40068d24805300a402484e3008207c4112878d0fae01145418087240e116416d82e5038a347a043c049008200360068d2728f601145418029010e01320e2c9690abe07120f8cdab1a120fc46da408789c60054043875d238a07c2102c041044507c66cd8dab1a1207c46da4203929614fc17942018e6a1b4c3238b4683331a540cc8335113e002c83f41e98e76108c1a541e78102087438341e584ba23da0d0c1a105f1006e0a9801a83c700e405841df8e4a077c19081e283bf0c849e181de83c708c483d41df9636017c4d940178cb6005a0ecc89f0331073e16880dd0f49072e4d0806d139106662ad81988107016404141c58c6a014c32b41bf8d264ec20ddc29522f106063678180835f1ddc68e40ad8162094c12b80ad0d2e06bc46841b980262c3a0d7c697015a06e4083810302162c1419a87b7094902b61448697035e0a24056800b0da902b60568289044206e4058807304a601d402f8425020e040c38881af0e7213b424d8495066a459468a800b0c8a193435b81bb072206fc4578881118906fe129805f069a028403881b518ce372c14a8866837701dc6c6857a835f02b40dc81070736210452e822102061c443bb81ba815b041c0098103037e02b428b81ae837f004c2778289079606ba0ddcd77026628120dcc0b109ee02c403a805f0bda004c0dd81bf0dca06e20dfc22102061a6a0dcc1b9002a017c4998107088d06ee02f85ed0376192402f85ed0206042c144856f002a0cd437280b100e601d418587530c2906ee05882530376095a0dec6690e5d06ee25381b980be1a1c3974095812a516c32087cc836b288c5bc8c2116e101369e8860d009a27c20d9c5370a5e06620d8c6bf033106be19581ce835b0abc1ef41ab8d3e001419d411d823a11d20d4c2f5085d069e05988e70e65068e24d8fc483434c2c0cfc15718d1066e00985ec83331694002859e831b0f3413c418b8aaa0a546c04187839e01c20c1c57502f9060636c861682fb0a14002941c82f7066c0384003a4aa000a0b6c30f02da095c0bcc0b1061e05de447815c82db0014459416782a60844034860a827b0014200864d054101c609e805f134629bc0388c7513c904f603889e5065a1cb410983ab14de316453f407193ca01c45408a7d027a279402f89a314de01a4108849914f2054c02f89a30846182c53a413d950229f453f81670e6227942cb87c50ee60ca41098a6f1a6204f20b3ca8114fa279453f8a4f02ce29bc0b6830f065e2b8453287c50ffa126453c8fb102f505b609e8177059229bc53f89e502f205b4a488a6482db054c10983190cc22b843e287730ffa52ec0b6417982ee0b244f28a7f04265244532831902d617cc2fb817882f7109453a417793ca0c8453f89e504262b843e287c70ee620cc0bb8a65093229e40a9816d00c205ec2be92c482f705ac45d85f302f34d7c531417793ca2b843e287b1204a04f20b3ca7d150229fc4d18a6f13ca126453c81530642082a09ec49914f104ee391883110a25062096c0151f09049e0588d2a81eb00dc2a9878d0f161d743eb8825062620d426c9136815b020410e881e8133017c2e6408781da021c0564023882e) (ReplayFast.packedGroup 6 0x94c0ca4147858602b2098c13100be005c4ba413180be005c052c55f0bce4cfc2da853a802f005c32080a50206042c324913f026102960858103020e02c403a807300261c4400b86490c8e19041e480ad00264c0c35b83c705520e2c36986e721be130c0c281231b8d005e05881030216004c38880750476029422c864d015a0a0c7468125002e050609980708263004c3888107030d02960588253014a009412b40a58956004c0588073015a129c25190bf084a02941f281cd260e1b5404b4119813a023a06fcf5d1079025609c92ee806b003434d401d806a025402f81d704a605f429e8183215a066498581eb03f6055c55d801c812b075c01a805f012a1a4c0be85710a7a06cc29c8119113e1bfc06f80111fda01c403282cd038d037e349818302fa15c429e81b30a72046401a805f03ae2a3c44f84670dfe156ca5284a5114a321473e81f30262051c76f817a806b075c01a80df018606fa06fc69301be146c0be8035085e02542ad801d0362227a06fc435006b06ac01a8176814b0e2c7f64025804a017c00c80df0bbe176478984010c36029206fc0250a661a5c81f40a583a2060203bcf951f360e42012c077004a10d203bc4e10abe009421580df181612ec39792c902e61082028c56b08d100962af805109c217b439c888f0352002c28492c902823c4c0e28425025a01dc406828d0c2e004446b87b3066a125418085e1015a00940da405189c217ac2db85ed00221ce496491550352031c05288d71aae3c84217805115fa081c041903302e906a627081a8841701643f441418976127a047cb6f041a2e8404789cd0e620194034820b00e2083c1878ea503c20502107c06504160c8404b420b841e00445d2808f139a08345d08321013d023e047820f084a2e4411180d70415088e54a820f00220dec038420b841e10945c880650426023c1068ba11f1219ac3e485850f7e2e8c7bc820a841f0194190820e841b0194190805f139a019463a8ba3041a083a10ac58913c5083e0c98b9e841b108c5c88167041712645cd4207911e25a20e2c005012906a637285ef0b661b944a38c048337261c4818998818708f4129842f0336146c813817d04a6424406180950a6e165435f81a9132a0aa20d4c27d160a053a061c0950336094c01f89572122030c10f93310d4e015c02c805501c605fc1538c57035104fe10e81f501b2036c09f81c883630abc15381b303621acc81390ea829f071403241298d1a04a2072cfdd08c9005602f8ad90b8e005407283cf00ca084c0a7842515362b8c1848cf6829f01940a78213155617dc1158cf6829f084c7e888b915aa064c73f881115b60c6437c87fd15420be491c814f09062aa20a2c2f1028908162fb937684031a743ba85fd13ed079e36884f883af1a4c0be889f0ae615c408741d391ba34420e7c69f039e06ac38d84f4839f06ac00ec5cd00a230c403b801d07961a7c0d981cf237e0f7a0e7c69f03a6073c98882c083a71a7c27a41cfa6ba0c3c2be869f002629740e78639041a4ef40b585f715e1073e0098a5d0d3e15f41878b33041a44c20e2cb1b13662c1c5758959163903d614780f48337094c21a4159848e0f6a01bc03702b104c60f58130801f02f400740e38a16038a065c57701950636398859682eb0a9422341738e261e9a0acc28f04c5050619084ae82770c3c425413183f61fba05bc28f124d02962dc835c813f01a4a50808b83c2082a03ec437001a1342032c063146a027c7c64063944605b451b801714761c8c44e80b7145e04ec141807d133e085c052814102b228442fb837d244e19ac7d593ab0f8a1f243e081170b0a1eb43b487a1061e28e41e98f0500c60cbc03284450116286409891d682b305b403e903a828305b403e8a37133e10bc4f888a9099502960b6807d133e10bc09d80b7145e005c51d838309b205b451b8fd90f923b9405287c310561c8c1b8801714763f643e087a1070605b451b82831132227437a86a90d4a1a8c7d28f7d144217242bf901d0a5628443ce82691e0901f621280b7145e005c51d816d146e28b42fa814100e213647ec83830f8601f47be882b13e215f42c28a390e7a0964039900b1e361a8438a8ac51c5d05065168221027602dc44d80bd0282056403a810300e6079c562898282b3005c05b813b145a050444d930f01b612349cc86530d260564693414182da28dc2fa8017147627c41be807d8b12109c7be883900e21f2c03e916e8277005c51d816d146e28142e587230702050451c8585027620fc33c86f30df2184c3644141940a05044cf8425145a005c51d838102da28dc2e585f523a64ddc41b81d70f7e3de41024141802e28ec502838102da28dc2e58723114e4eac3e186f503a502de0a0849b016d018e03180d11d4902de05b899f02da28dc6a28a38816f05b451b8425145a126c51c93a702e5027e00b837d1475005e00b8a0502da28dc1bc80b7002201c47c787c5107e027c3248a39260e19f4511409f82da28dc00b8a0506f202dc00880711f1e1f243be820d113628bc04082290b5235dc51986e700a60e447ca86bd12fe027c2e185450402043c51c9307057902de00b8a0506f23e3451a4017944605b451b8017016e346419d809b00e218e43e2883f041a025c51c85dd116a28d40b9c495146102de00b88b302da28dc34b809b012e)) (q (ReplayFast.packedGroup 6 0x50c22c84490d9638d47148e410eb2357a02ec071001e0194014805d1f2a025203ec0150016005c03e400980ee00540058035002e002403ed30f29660364982400980fa005c2ad8259006a002c00a807d001e0f1c00480170192156c981809706b20cc204bc015001e002c1e38009002e3d54447802904820824707899108b203f203ec035001e025c29c86570216026403e830908b2005c00a888f056a03f203ec539001e194400b80351eaa002c00a830500fa046a04cc00f0a72236204bc077002a002c01a9303002e486c00785490c6629546888b5f055501ee2978537002a002c98180172436003c01488cd012e41e4558807b261e04fca28407b872a01ea02ec00f0016005c02e4097802a005c005853f001e05c48c9805d8166017204ac6cb13d501de01a807680f71b2c70e4077801e002c00a8029002e33cc1b1405d872a03aa01ac00b001e02f4014805d061e42b41dd800f001602f401a83950202042405a80bb0f7201ea02ec00b017a003c0148017003a097c1208412806b01740058101017a042401a81071aed017600580bd081a003e02e8029094e002c007805d07960cec009823b0506223c22c81070249017634b800f801e155c0a38d1900ba11dc6ba405d8016026c083400f8052002c04d864900ba01dc38985570016005c18492d5001d02361848713060d01760c9805c80ef1a14005809b0c92020439a80150052043c30b82a70d5e1ac435981e726be43ac075400f818a056c0cf400b80ca0c840078089002601c4324808f0052025ca2a800b0d0e04142868179175e1b4c3738391021e01dc91b86bc81134c1c014805f032605040328b75011a2eda02ec0811aea025412840318c92023a007c065064200a400783791a45003e02e8015111e005c07680991c26381c69081af1c0a00c42a9818f043a003c1c98135021a355419e87d901ba02dc3af8de3015625fc0448e0a81330054014809901d20e4c0bf81130796348c05c822f12be25942e580a0817302e408081a72159044e014836f002e017c7aa8857101603747c68bb51df6044a074c0150246388204cc065002a00a402f839b00e238840998efb1aee31944208d0a80bb223c014801700ba3d5432181ed043a0b140d78777039e25a202ec02900ba019458f81df1631017600a805d1c260de4091405d8212040400a888f002e0f2c04c836507260b1409180a126c6076c3dc805c81334d740b080e8802b00540128556802b0054012888f002e017c13c8853116204b404c81a1061104b600a805f0b45026600a805f1162223c00b802526ca005404c812d00be22c4429888f002e009413c85c703420ad428a4015804a005c12f8241002a056455e401582be055c05d82a3002e009412f8241017a0404084869b111e0d7c00a8c0282af009400b8f5502ae03140ab816482b30dcc0ac415f804a005c12f80250052017c0b2815f037a0c220b2c017004a059444780290dd90596012824082b300944478017002a0bea0abc025002e097a0a3c029094d05060c98bb4826b0f5440b8cf4801f004c00781231c2504c610e80290c85048e014805f1711046e7aa80b3055e0024a154113840a06749bb410782820192064c0b504e502ce10e930f017a07d40e4408d98b22b82014c107002e0954459802880db16142c48ada805300a408380b3084a017c0328213011a2b645a18b9900da035c3b78bab01921e843e0912f09322eea064c23524722d62046c21315c21f243e387bf106602345678aa5293e22ec56984991031023610a8427167900a608380b30052109400b805f00ca2cdc5b68b7701ae084c08d828302462af4089835f031a161c2be858310321f143e487c10932223c3b987bf0f422dc47cc8f271fc608d40a981fd011a436c064824302ca0644490412382360a0c014810701662cdc2128b6d0bf20194109805f16ee005c076823b111e11340b58e071aaa0c54690411b8052041c0598b37084a2db42fc811b00be2ddc583886f002201c485387c10f423f8c130844d050d046e02f8b7700ca084c2268cf6820f005c0838f128227017c0328abd166e2ddc2fb889481c30ebc1ca40b38052088400b9162805300a4085805f2446005c01480b302260384091811b00c9048e012805f002202f44378d12823701c407080170166044c014810b110a046c5b78135149a35b2070c0170166044c0858abc816700a4187810b084a017c1b98ad9016602f409189e113e6038431c4123884a042c02f837315b200a41878ae1159e03863e3883302160dcc02f8ad9157a17d49ac8adb0d2e00a2059c42506e600a4012810b0202088402f80e1002202e40598a930eae1ccc38c82d31c41038621280290216416c0db83e2805300a4070857d034619dc0858425002e03b40918d211c0e05646e74123916e0d7c089d08d1a4d03860858425002e0074708835f111e21d2014c05f0216169c2128017211a00a407081128053349c01493748217005c083c01d04b1040e0098080815b0e943e2883f0cf501ce0398a0280eb009402d4073a6ae31645064017a142041c129805f00b6051c0ab8173002e194c058807300ea041c085822d015a11dc4c140ad815a040c0858711045a094c02d8157066a005c7d78131016201cc03a8107078e09cc2df8009004e144409188bc82e7005c78781578162) (ReplayFast.packedGroup 6 0x244d740cd801226e2064c0091341031600489c8817f00244d340bd8012276205dc009139502e600489d2816f00244ea40b3801226b2055c0091375028e00489de813b00244ee409b801210ba04bc009136501fe00489da80eb00244eb401980120062006c095001201fc11d90a1003a145c03a8097014602ac47c809d079606b43298459092a026c059800f084637343668869052a06ec00640b380ca0d94187800900c20ac47de81e102a63a944e7409b812e025405585171f5e1c3404d80092122482420b8cab098102ae0518097013601d428b851b003a428404a80090c4e02ac21780832066046424a889f219610840fa840b097e01c405981888157146c03a801d0c4e026c28b8009212202ac05b82c1097a344205bc0090a3601d400e86270156410481980a3012e0abc1548d1104da0382055c0a3013601d428b8095001202aa05ace3f1c5636d47218df11ac203d444940ab9182074c154814e8147026c03a851700121a3401f8ea90146484c0a4893701c6074c15340a3803a01d428e8ea90d4e015402b91270a36002486b895701c61c6415382f5085e0afc2fd80de812f00248488013268e02741e5809b0a2e428408c864d0a2e002403f813d0c8a125422c809d0796004c03a851b003a428404a823b21220cd40d680530da6082c05180ab0e26025c55982a9160a29741a291791b95025e004842f012e01c4059cdd311e21b32055c019154e185a051c0130a6e19c42c8880103c9027600e805a8137002434684671b8e01d428b851b003a025403f825701361ac437480530da9026e23380950ca501d600e80748133002c15f4097808e00240308421019a26f4398929d1d490256004807f012300740ca408183aa38da02fc00b0c79012e00490e6808f003c5bb402f803a012c0178423158900be005802f0e0a0074681402f805e00e404b402f812e001400387370016017c3698013027a340c89490d5018e4ce480185ff25da02040238091005d011e0058097000a340c2ff92ed00be004c14e8047012900be141830f00160054002805f003201c4047809d0c661154261944f045200ba04bc097000e0cea04bc0b100be004c14e815d008e4fb404ac73700be006400583c90ac6192448b8645127a066c087408180160e2c3598c1e809b002c1a74035941a26dc63a8d04802f005c5ba8035061e003c2118089012a02242118009012e266c01a830f001e0264334809b07461f243b4804d0101026e1b2820106d50266007833b0069025e0078017012e2b1c00489c5144e019c01a830f00262e34a50837d03c2233a04bc00f006a0c3c211801101120256004804d16da1ebc5bd4089801226f2040c85d16d900d600489bd03c6003c0b68abd06523d6a00bc00f06be064a007c00b006a003c00a873f09ae002c01a80150e7e003c6ed926f0102376c5bc800b006a005439f87011bb649bc02f8017011203340a64089801600d400a871f1bb649bc10b83ab0f921da4002928501f5005e4e286c1239e005c8b683b5138100d602f8ddb24de00d41b280ab13562cdc3e4876907a60184090406f827a431a01ac00b00de001470f8089006a36a47108ddb24de381415382830476183c1e58d77047e05bc70b878b21a2209475c8e1880df002c01a82af054e00149ca8ddb24de017c04a8097153a02fc0bf806f177e039a037c0a300f21a9c10f849700dd025e002800b272a340c60f85ff158902566ed90eb06d602645b04035812e002c04d803526b902262a8854d1b8100d602f8ddb24de02ac3e1879f0136001470f80950146098401a829b0a9a26f4130805f1bb649bc05587c10f421f243b480051c3e028c11d860f042e2cdc06980f301120ada01acddb24de00d404d40ab874a0e8c10b89c6813702540518ddb00be26c45868ae90e5a3eaa04bcb0f0026296a04ac0950372017c00580970a8226c410b8ddb24de2c3489787c10f422ba406980050476183c70f8da90aa2355c68687890e8e1634a1085670575025600580970a82296c6d4800514b6387c11d860f0aa2355c6868789012a1d1c74b809a812f001411d860f012e296c70f8da90aa2355c04a91250a4a026e30784288133002c07c8c1e812f063c0098b0f1b522c3c4bf823b1aae02540c58e18812b002c7104089987a1e42040c193171901be0c9806e80fb002c843407b83c605da03bc009086901760bf867e8007000c693404b80160e5a01ac00b1bd100a600583508047002c2f64017938e27144e489bf06fa086c26992c2802b00147ae400f80160014417400d9ba61b347178e2509c608cc6d5400b801602c4002805f004a0862005c02502ed0026004800b0d120222005c01704b20024389870b0a76003c00580170012008c12083870052216c32d8d19184a2b6a005c00d00121c4c381800b002a223c0148017017a4c3ca598f5526060f1c15480d901b60d941c490df05020dcc03d81c3009604ac31d866903490036007800908ce0032011c687177d0036389870b08d9002600b803502620024007888f0052005c02f800d004613ec24784b50c2e1d0402e85e91a4d0176014800f09ad00360048035001e002c1418015111e00a4076800d0012003c01484fc801b1164231840d111a38547108d570eb23862004c035001e002c1418015111e00a40768077001201f402e800d0102))) (q (q (ReplayFast.packedGroup 6 0x8408b8a3f204e2852023c32100c5011603280950d2e0c846904027802602c402380270096011418f8d208097004c56e4027808e004c1878027008227f4059873100d2022c75240278026011c02281dd024e1624013404780262dea022c06b0211010e0368040800b00145bb4041800a2b6201dc005163500e60028a92806f001440c4035800a23ea017c00510d900b600285a68057001404e4029800a2922013c0051779007e0028bd4802b001403b4009800a012a000c0011a5a002400e800b81620f2c12b4001801236dc00f8e131baa000416d811d1c05000671680151ac600740308d131b6e390c005800114e5007e1e58008802b00740308d130016423400480451b6e03fc14183cb08ee052c70990051191003e4208283143e021a005c00b1c5a0f34004400b87e2002a004c009001700747214009801215f46898d85001234b4016888f1b32260471694650f9e3a3c2be800b1baa096401a80508017361470982e91b6d002600280c3016208ec6c28db700121f643c7810d05d60284710863500150026850800880170a0c076803d143e0b5a004c0051c5a361401d801d1c8636648d181f9078234b422c811f08be0fac71e8e33219a145c598914c800315ac07780f10056013c11380611b3238b44c083ad08d2205c8b0831d0e521f3c7479045046e054484b8831106e1ec40009299022a0212002c07b000a3c4a003c0d101f5001601c800504b20024044803f00160f2c001800501c20ab407680c5175a34fc58580290012003c00384a6801f0024007803f002a03840138b0b00aa015c0f1800500160104062801f0053026410f87192625007e0058009001e005407081e3018a010401f8027000e0014071842b01fa129404191f71a210056076800f80124234004802f000a039c00a8003001e349c4b4848f0a2e29b40048007000a003c2158d27083a05a43ad401581ce0c3c0048037000a002c00180150846003c4c085b112d20194362819301010056002800f0856349c04c849501950026004801503fd0026004830f008e0014007804d0e76064c05c8bb718ea0192004c0e703c60c3c0078029003e011c004809b00ca4aec03c80428053011c0028028803f078c005804700de03b4070820300be007a037c5ff0856011e002807d0016011c0378039011a096407a80e101da015c1019176811b126c057406f808e001400780990be6108c11d800b0c1e21a44338097011a029c0548b3d01aa019433a87610fd61044037840e8153034c15c87a90ed20f4a053c00b1f3d025e005800508460264007886710d2011c11d860f019a02ec7cf80d7016e4e3c037c3cf11aa3732023c005001e0264211800b01b201bc4348867008e02ec04b80d7051e0a5405b83cf1b99011e00284230132003c562800b10d217cc069808d014e0a3c15c87a9008e018a053c0a701a652841878038811b023400740a7800a108c588800f013217cc01b823b0016183c58f85d3002600643828823014e0d94747872d0b0202b454f91e3207a228a037c00b01822c14054806f163d02a600580c1160a025c36080050846036400580c1160a03cc01c830f001e02642f98037042e02d406e80a929420eac1f7927281bb0c3c07980e4816b281c03480b481b3003c211800b01ba030401c8b05061e2bb406c89ff01aa039603494a081bb003c211800b00720c3c0608b0515da03644ff8af301aa19d400980190ece297457887c70c010306002809925e6038412c40b78bf23ee49c682b8816b52843b88b2700322c92054c727141d026e03280a901023e341bf8071002601d42568b44810302e45dc801900f331d45db40478ed219d2021c097257602e201bc88f000a010c05b860f008e00e4187823b00ca34ac6938e2b00d201e42d8809b150600dc6f88db521a2020204dc02f0006026c03a4079898e145c07c40438072001411d800b01c601f4006842b01fa041425286bb08b2010c03c803f20de09bc6da4079894a010c07080fd00f203740608083233a49ac8318d1126c202d4062c0c52429010e070804301ba039205bc0050016390a054caeb163212b404b405d873601741c9409b8d8a387a00ac73f00290236034806480330074342808d016e00640c0408d812a1a5c12f8d070152026c32480130e6a03a4374853b00a604440468d7481d3025434b825f1a0e02a4018864900261b4c3598d49028a35da054c6490205026e3208647020202a4074809a82031b4429d401580160052071c00b27290296052800b12e9029600580a4816f002c04d40a780e22c7405380b6818f002c03b40ad863602b2062c003054d019e5158acd00ce0312044c0c70006009408040178026031a001c089000e005c00e8089000e4234087802501c6000c69385fd057e330c21540178c1e005c023833281130224071c0e31d51022634b810f00ee007484680130ca6227c24a800316e22dec044872116f1043e00e8041196904360cb816e81ff03fc716403588ae4112004c0090069042e004812881cb002407241098012072a082c00903d100f6004803c820300240f740fd8012055207cc009155903d600491f081e700244da40ed80121a32075c00912f1006600c891a81d3006448740e18012424206fc01911cd037600c85f0818f00240634079801201e2013c019004d036e00489a881b3) (ReplayFast.packedGroup 5 0x50148bc400b8d2e000e0858001142e0b6c1748d728003042c0768239000a014c98b8001061e0cbc329800300a6008c007893900ba0dbc005400181da4c5c02980e104720014000803f00b6037c0ec859b0069000607684ff1e1a0cf4029810b004600cc49c839b0002063c0088de3088a3552008c2e91ae211146a1400d85ca005a005c0730075001e1b9800580ca010400782130026004406d800b031e126c002800d1f12010455e808f11b6237c003400d86fa00160098005001701c406d800d008201941098f890f921da43e2877300162af2006c00d070d0046032800d15b6006405980bf00220bda00ccadb00ca31d455e401380ca0c8402080db11562b5a006c065001a004c190807113122b5ca2a8030800f1f243b487c50ee6085c00c8007013d002e034867503c221ca003c163025e04dc07d80f7000e007a004c01d0796016c00e83cb1a0e097c55e8009079a00746938043002a12640104009803a002c004801d1c7e003c6da83cb1a0e0f3471590e322f2349c22d839f1c75008e063800d0149008624d800d21e251041f3401f819e1d2200cc21103ee5052008c6770021005e1748d768023162c021400d8022003400c93071d36005a006c01d003200345df401b801a096200bc1071ae9003e14180170046006c007935d01260a0c90a801d00364d7400780010506007c0758969052607c200fc0210001006e0078003003e003c846801d0002005c120801b0162010469093750b96019a00dc00f295e024c141801a803f0074187801f001e0a0c01e825e803f007418782410002005c14180388037485412f400f802e007c7b08355004a223c1cc88270002003c329801b08b2119c41a87cf0fe60b8c6d890a5001a49b2012c02506aa005c00f8f60804b2b94000801700ca058c836802f15ca223c1cc828307e2073c8374021802e00ba00fc019003a1a5c1418841160a23848bf82570275006e6d282951aa5005e00b8013020d005e00d80171aea35b416d82e51ae6014c6bb4017804a0f2c1aa8283002d006e0098e9a800b004c002801b0042028c00f8b8f0e6201a4013801f01462e3c034830f06520c6456d8b5d00522f248138b5125021daa014c0a302ce48e45e8402784260eac3e287730381008600980750026006c63a8b7a8037004c0028049002600a451580c9000a3514525400580260084515849b170a001400d8499170d006e09c83210035008624d8013008a0084522806901790086022802700260084187832f00ca01a401580ab02722982010c04500c2009c0098047004201a40158ae10932145c3e2807f1c1e12041e7801d101d008601480c9110e)) (q (ReplayFast.packedGroup 2 0x45df4003803a000412f8d070009000600490a10002002c00e86971d52016488980110006004400782391ba638bc230917880030004006800a802300046bc82eb1c2900360118697222606b2005c001001a35d41758e04800342840004003801e08e487140018016000c0008335288a042c0078239068a) (ReplayFast.packedGroup 1 0x3000a00b401b8000800b007400d8014800700740488006800336d40018697003a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28005 : (runProg 6 (evenMask 217) (s28005,get4 s28005 0) p28005).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2529 := (m.upC 48 1 [49, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2533 := (m.upC 48 1 [50, 16] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4085 := (m.poolC true [11, 37] [16] 0 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4217 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [19, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5979 := (m.poolC false [3, 24] [46] 0 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6187 := (m.poolC false [17, 27] [46] 0 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6355 := (m.poolC false [23, 27] [46] 0 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6359 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6463 := (m.poolC false [27, 36] [46] 0 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [20, 23, 40] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [27, 34, 40] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  intro h24 h26 h32 h38 h76 h82 h83 h88 h90 h96 h100 h102 h104 h108 h122
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u83 := negOk (f:=f) (i:=83) (fun eq => h83 ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u40 := (R u104 Z2030 104)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u58 := (R u122 Z2965 122)
  have u63 := Z3230
  have u127 := Z3231
  have u31 := (R u63 (R u32 (R u15 Z1563 15) 32) 63)
  have good : Claims4 f s28005 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3722,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u79 Z754 79),(R Z4939 u76 76),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R Z1918 u102 102),Z6050,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u127 Z2841 127),(R (R Z7498 u24 24) u88 88),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R (R Z193 u76 76) u100 100),Z4036,(R (R Z193 u76 76) u100 100),(R (R Z193 u76 76) u100 100)⟩,⟨Z1075,(R (R Z5163 u38 38) u102 102),Z1075,Z1075⟩,⟨(R Z2211 u44 44),(R (R Z6372 u24 24) u88 88),(R Z2211 u44 44),(R Z2211 u44 44)⟩,(R (R Z3097 u44 44) u58 58)⟩,⟨⟨(R u104 Z383 104),Z4298,(R u104 Z383 104),(R u104 Z383 104)⟩,⟨Z1377,Z5356,Z1377,Z1377⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6742,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,(R u127 Z3248 127)⟩,⟨⟨(R u79 Z648 79),Z4694,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u32 Z1515 32),(R Z5769 u100 100),(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨Z2655,(R (R Z7091 u24 24) u88 88),Z2655,Z2655⟩,Z3460⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3799,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u79 Z793 79),(R (R (R Z4993 u38 38) u76 76) u102 102),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z2029,Z6126,Z2029,Z2029⟩,⟨(R u104 Z2897 104),(R (R Z7520 u24 24) u88 88),(R u104 Z2897 104),(R u104 Z2897 104)⟩⟩,⟨⟨Z244,(R Z4096 u76 76),Z244,Z244⟩,⟨Z1112,Z5209,Z1112,Z1112⟩,⟨(R u108 (R Z2291 u76 76) 108),Z6428,(R u108 (R Z2291 u76 76) 108),(R u108 (R Z2291 u76 76) 108)⟩,Z3124⟩,⟨⟨(R u65 Z446 65),Z4454,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u32 (R u26 Z1406 26) 32),Z5390,(R u32 (R u26 Z1406 26) 32),(R u32 (R u26 Z1406 26) 32)⟩,⟨(R u49 Z2510 49),(R (R Z6794 u24 24) u88 88),(R u49 Z2510 49),(R u49 Z2510 49)⟩,(R u63 Z3265 63)⟩,⟨⟨Z694,(R Z4750 u76 76),Z694,Z694⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z5799 u38 38) u102 102),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2695,(R Z7190 u82 82),Z2695,Z2695⟩,Z3536⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3861,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z974,(R Z5038 u76 76),Z974,Z974⟩,⟨Z2109,(R Z6176 u82 82),Z2109,Z2109⟩,⟨(R u122 Z2992 122),(R (R Z7562 u24 24) u88 88),(R u122 Z2992 122),(R u122 Z2992 122)⟩⟩,⟨⟨Z294,Z4164,Z294,Z294⟩,⟨(R (R Z1177 u83 83) u88 88),(R Z5270 u100 100),(R (R Z1177 u83 83) u88 88),(R (R Z1177 u83 83) u88 88)⟩,⟨Z2344,Z6504,Z2344,Z2344⟩,Z3177⟩,⟨⟨Z503,(R Z4564 u100 100),Z503,Z503⟩,⟨Z1465,(R (R Z5477 u38 38) u102 102),Z1465,Z1465⟩,⟨(R u113 Z2535 113),Z6870,(R u113 Z2535 113),(R u113 Z2535 113)⟩,(R Z3316 u96 96)⟩,⟨⟨Z715,(R Z4862 u100 100),Z715,Z715⟩,⟨(R Z1735 u38 38),Z5818,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u113 Z2744 113),(R Z7246 u82 82),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3614⟩⟩,⟨⟨⟨Z141,(R Z3976 u76 76),Z141,Z141⟩,⟨Z1023,Z5084,Z1023,Z1023⟩,⟨Z2154,(R Z6287 u83 83),Z2154,Z2154⟩,⟨(R u63 Z3037 63),Z7702,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 Z340 79),(R (R Z4220 u38 38) u102 102),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u26 Z1294 26),Z5294,(R u26 Z1294 26),(R u26 Z1294 26)⟩,⟨(R Z2374 u38 38),Z6624,(R Z2374 u38 38),(R Z2374 u38 38)⟩,Z3218⟩,⟨⟨(R Z562 u76 76),(R (R Z4612 u38 38) u102 102),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1497,(R Z5671 u100 100),Z1497,Z1497⟩,⟨(R u113 Z2573 113),(R (R Z6956 u24 24) u88 88),(R u113 Z2573 113),(R u113 Z2573 113)⟩,Z3392⟩,⟨⟨(R u15 Z735 15),(R Z4904 u76 76),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R Z1812 u100 100),Z5983,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨Z2792,(R Z7367 u83 83),Z2792,Z2792⟩,Z3651⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3749,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u15 Z759 15),(R Z4945 u76 76),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1923,Z6080,Z1923,Z1923⟩,⟨(R u127 Z2850 127),(R (R Z7503 u24 24) u88 88),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u1 Z201 1),(R Z4052 u76 76),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1083,Z5175,Z1083,Z1083⟩,⟨(R u108 Z2219 108),(R (R Z6387 u24 24) u88 88),(R u108 Z2219 108),(R u108 Z2219 108)⟩,(R u108 Z3105 108)⟩,⟨⟨(R u104 Z394 104),Z4310,(R u104 Z394 104),(R u104 Z394 104)⟩,⟨Z1390,(R Z5375 u100 100),Z1390,Z1390⟩,⟨(R u127 (R u79 Z2437 79) 127),(R (R (R Z6750 u24 24) u82 82) u88 88),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,(R u127 Z3252 127)⟩,⟨⟨(R u79 Z659 79),Z4706,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1534,(R Z5783 u100 100),Z1534,Z1534⟩,⟨Z2666,Z7112,Z2666,Z2666⟩,Z3489⟩⟩,⟨⟨⟨Z35,Z3817,Z35,Z35⟩,⟨(R u49 (R u1 Z830 1) 49),(R (R Z5019 u76 76) u100 100),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u104 Z2076 104),Z6135,(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨Z2912,(R (R Z7527 u24 24) u88 88),Z2912,Z2912⟩⟩,⟨⟨Z268,(R Z4106 u76 76),Z268,Z268⟩,⟨(R (R Z1125 u82 82) u88 88),Z5216,(R (R Z1125 u82 82) u88 88),(R (R Z1125 u82 82) u88 88)⟩,⟨Z2295,Z6439,Z2295,Z2295⟩,(R u63 Z3128 63)⟩,⟨⟨(R u65 Z452 65),Z4468,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u32 Z1411 32),Z5399,(R u32 Z1411 32),(R u32 Z1411 32)⟩,⟨(R u49 Z2518 49),(R (R Z6802 u24 24) u88 88),(R u49 Z2518 49),(R u49 Z2518 49)⟩,(R u63 Z3269 63)⟩,⟨⟨Z703,(R (R Z4775 u38 38) u102 102),Z703,Z703⟩,⟨(R u32 (R (R Z1630 u24 24) u31 31) 32),(R (R Z5803 u38 38) u102 102),(R u32 (R (R Z1630 u24 24) u31 31) 32),(R u32 (R (R Z1630 u24 24) u31 31) 32)⟩,⟨(R Z2699 u100 100),(R (R (R Z7204 u24 24) u82 82) u88 88),(R Z2699 u100 100),(R Z2699 u100 100)⟩,Z3542⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3868,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z984,(R Z5055 u76 76),Z984,Z984⟩,⟨Z2116,(R Z6196 u82 82),Z2116,Z2116⟩,⟨(R u122 Z3003 122),Z7635,(R u122 Z3003 122),(R u122 Z3003 122)⟩⟩,⟨⟨(R Z298 u102 102),Z4178,(R Z298 u102 102),(R Z298 u102 102)⟩,⟨Z1235,(R Z5274 u100 100),Z1235,Z1235⟩,⟨Z2349,Z6555,Z2349,Z2349⟩,(R Z3199 u58 58)⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R Z4576 u100 100),(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨Z1479,Z5488,Z1479,Z1479⟩,⟨(R u113 Z2540 113),(R Z6906 u82 82),(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3321⟩,⟨⟨Z719,(R Z4867 u100 100),Z719,Z719⟩,⟨(R (R Z1760 u100 100) u102 102),Z5837,(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨Z2764,(R Z7262 u82 82),Z2764,Z2764⟩,Z3618⟩⟩,⟨⟨⟨Z159,Z3984,Z159,Z159⟩,⟨Z1048,Z5134,Z1048,Z1048⟩,⟨(R u108 Z2166 108),Z6328,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R u127 Z3051 127),Z7783,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u79 Z346 79),Z4234,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u26 Z1302 26),(R Z5317 u100 100),(R u26 Z1302 26),(R u26 Z1302 26)⟩,⟨Z2381,Z6668,Z2381,Z2381⟩,Z3227⟩,⟨⟨(R Z588 u44 44),Z4634,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u32 Z1502 32),Z5704,(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨(R u49 Z2597 49),Z6979,(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3397⟩,⟨⟨(R u79 Z742 79),(R Z4917 u76 76),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1817,Z5999,Z1817,Z1817⟩,⟨Z2801,(R (R Z7402 u24 24) u88 88),Z2801,Z2801⟩,Z3670⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3760,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u15 Z763 15),(R (R (R Z4957 u38 38) u76 76) u102 102),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R Z2002 u40 40),(R Z6107 u83 83),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨Z2870,(R (R Z7509 u24 24) u88 88),Z2870,Z2870⟩⟩,⟨⟨(R u65 Z225 65),(R Z4060 u76 76),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1093,(R Z5198 u100 100),Z1093,Z1093⟩,⟨Z2230,(R (R Z6394 u24 24) u88 88),Z2230,Z2230⟩,(R u122 (R u108 Z3109 108) 122)⟩,⟨⟨(R u1 Z414 1),Z4344,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u32 (R u26 Z1395 26) 32),(R (R Z5382 u38 38) u102 102),(R u32 (R u26 Z1395 26) 32),(R u32 (R u26 Z1395 26) 32)⟩,⟨Z2454,(R Z6761 u82 82),Z2454,Z2454⟩,(R u127 Z3256 127)⟩,⟨⟨Z676,Z4716,Z676,Z676⟩,⟨(R (R Z1547 u90 90) u96 96),(R (R Z5789 u38 38) u102 102),(R (R Z1547 u90 90) u96 96),(R (R Z1547 u90 90) u96 96)⟩,⟨Z2678,Z7134,Z2678,Z2678⟩,Z3498⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3828,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u26 Z875 26),(R (R (R Z5023 u38 38) u76 76) u102 102),(R u26 Z875 26),(R u26 Z875 26)⟩,⟨(R u104 (R Z2080 u102 102) 104),Z6148,(R u104 (R Z2080 u102 102) 104),(R u104 (R Z2080 u102 102) 104)⟩,⟨(R u122 (R u113 Z2943 113) 122),(R (R Z7536 u24 24) u88 88),(R u122 (R u113 Z2943 113) 122),(R u122 (R u113 Z2943 113) 122)⟩⟩,⟨⟨(R Z273 u38 38),Z4122,(R Z273 u38 38),(R Z273 u38 38)⟩,⟨Z1129,Z5243,Z1129,Z1129⟩,⟨Z2326,Z6459,Z2326,Z2326⟩,(R u127 Z3153 127)⟩,⟨⟨(R u26 Z469 26),Z4498,(R u26 Z469 26),(R u26 Z469 26)⟩,⟨(R (R (R Z1441 u76 76) u90 90) u96 96),Z5414,(R (R (R Z1441 u76 76) u90 90) u96 96),(R (R (R Z1441 u76 76) u90 90) u96 96)⟩,⟨(R u113 Z2527 113),Z6820,(R u113 Z2527 113),(R u113 Z2527 113)⟩,(R u63 (R u32 Z3273 32) 63)⟩,⟨⟨Z707,(R Z4789 u100 100),Z707,Z707⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5809 u38 38) u102 102),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2719 49),(R (R (R Z7209 u24 24) u82 82) u88 88),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3575⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3876,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z996 u24 24),Z5066,(R Z996 u24 24),(R Z996 u24 24)⟩,⟨Z2131,(R Z6212 u82 82),Z2131,Z2131⟩,⟨(R u122 (R Z3013 u90 90) 122),Z7643,(R u122 (R Z3013 u90 90) 122),(R u122 (R Z3013 u90 90) 122)⟩⟩,⟨⟨(R u15 Z305 15),Z4202,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨(R Z1282 u90 90),(R (R Z5278 u38 38) u102 102),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2358,Z6579,Z2358,Z2358⟩,(R u122 Z3209 122)⟩,⟨⟨(R u15 Z518 15),(R (R Z4592 u38 38) u102 102),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1483,Z5508,Z1483,Z1483⟩,⟨(R u49 Z2545 49),Z6935,(R u49 Z2545 49),(R u49 Z2545 49)⟩,Z3352⟩,⟨⟨Z723,(R (R Z4871 u38 38) u102 102),Z723,Z723⟩,⟨Z1770,Z5862,Z1770,Z1770⟩,⟨(R Z2776 u38 38),(R (R (R Z7309 u24 24) u83 83) u88 88),(R Z2776 u38 38),(R Z2776 u38 38)⟩,Z3633⟩⟩,⟨⟨⟨Z165,(R Z4012 u100 100),Z165,Z165⟩,⟨Z1053,(R Z5150 u100 100),Z1053,Z1053⟩,⟨(R u108 Z2175 108),(R (R Z6355 u24 24) u88 88),(R u108 Z2175 108),(R u108 Z2175 108)⟩,(R u127 Z3062 127)⟩,⟨⟨Z364,Z4244,Z364,Z364⟩,⟨Z1343,Z5325,Z1343,Z1343⟩,⟨Z2390,(R Z6715 u83 83),Z2390,Z2390⟩,(R u63 Z3235 63)⟩,⟨⟨Z618,Z4652,Z618,Z618⟩,⟨(R u26 Z1506 26),(R (R (R Z5755 u38 38) u100 100) u102 102),(R u26 Z1506 26),(R u26 Z1506 26)⟩,⟨(R u113 Z2621 113),(R (R Z7068 u24 24) u88 88),(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3433⟩,⟨⟨(R u79 Z746 79),(R (R (R Z4928 u38 38) u76 76) u102 102),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1834,Z6023,Z1834,Z1834⟩,⟨(R Z2805 u102 102),(R (R Z7408 u24 24) u88 88),(R Z2805 u102 102),(R Z2805 u102 102)⟩,Z3686⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3764,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u15 Z767 15),(R (R (R Z4982 u38 38) u76 76) u102 102),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u104 Z2007 104),(R (R Z6116 u24 24) u88 88),(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨Z2886,(R (R Z7514 u24 24) u88 88),Z2886,Z2886⟩⟩,⟨⟨(R u65 Z233 65),(R (R (R Z4085 u38 38) u76 76) u102 102),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1098 u24 24),Z5202,(R Z1098 u24 24),(R Z1098 u24 24)⟩,⟨(R u108 Z2274 108),Z6410,(R u108 Z2274 108),(R u108 Z2274 108)⟩,(R u108 Z3114 108)⟩,⟨⟨(R u65 Z434 65),(R Z4432 u100 100),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u32 Z1400 32),(R (R Z5386 u38 38) u102 102),(R u32 Z1400 32),(R u32 Z1400 32)⟩,⟨(R u104 Z2494 104),(R Z6776 u83 83),(R u104 Z2494 104),(R u104 Z2494 104)⟩,(R u127 Z3260 127)⟩,⟨⟨Z689,Z4726,Z689,Z689⟩,⟨(R Z1551 u90 90),(R (R Z5793 u38 38) u102 102),(R Z1551 u90 90),(R Z1551 u90 90)⟩,⟨Z2686,Z7159,Z2686,Z2686⟩,Z3517⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3832,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z941,(R (R (R Z5027 u38 38) u76 76) u102 102),Z941,Z941⟩,⟨Z2104,Z6162,Z2104,Z2104⟩,⟨(R u113 Z2953 113),(R (R Z7553 u24 24) u88 88),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z284,Z4142,Z284,Z284⟩,⟨(R (R Z1153 u24 24) u31 31),Z5254,(R (R Z1153 u24 24) u31 31),(R (R Z1153 u24 24) u31 31)⟩,⟨Z2338,Z6483,Z2338,Z2338⟩,(R u127 Z3164 127)⟩,⟨⟨(R u26 Z475 26),Z4510,(R u26 Z475 26),(R u26 Z475 26)⟩,⟨(R (R Z1445 u76 76) u96 96),(R Z5466 u100 100),(R (R Z1445 u76 76) u96 96),(R (R Z1445 u76 76) u96 96)⟩,⟨(R u113 Z2531 113),Z6830,(R u113 Z2531 113),(R u113 Z2531 113)⟩,(R u127 Z3293 127)⟩,⟨⟨Z711,(R (R Z4804 u38 38) u102 102),Z711,Z711⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5813 u38 38) u102 102),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2733 113),(R Z7225 u82 82),(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3593⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3883,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R (R (R Z1019 u82 82) u83 83) u88 88),Z5076,(R (R (R Z1019 u82 82) u83 83) u88 88),(R (R (R Z1019 u82 82) u83 83) u88 88)⟩,⟨Z2136,(R Z6242 u83 83),Z2136,Z2136⟩,⟨(R u122 (R Z3017 u90 90) 122),Z7654,(R u122 (R Z3017 u90 90) 122),(R u122 (R Z3017 u90 90) 122)⟩⟩,⟨⟨(R u79 Z328 79),(R Z4216 u100 100),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1287,(R (R Z5282 u38 38) u102 102),Z1287,Z1287⟩,⟨Z2367,Z6607,Z2367,Z2367⟩,(R u122 Z3214 122)⟩,⟨⟨(R u79 Z551 79),(R (R Z4604 u38 38) u102 102),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1493,(R (R Z5622 u38 38) u102 102),Z1493,Z1493⟩,⟨(R u113 Z2568 113),(R (R Z6949 u24 24) u88 88),(R u113 Z2568 113),(R u113 Z2568 113)⟩,Z3375⟩,⟨⟨(R u15 Z730 15),Z4888,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1791,(R Z5963 u82 82),Z1791,Z1791⟩,⟨Z2781,(R Z7333 u83 83),Z2781,Z2781⟩,Z3641⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),Z4028,(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨Z1070,(R (R Z5159 u38 38) u102 102),Z1070,Z1070⟩,⟨(R u122 Z2181 122),(R (R Z6363 u24 24) u88 88),(R u122 Z2181 122),(R u122 Z2181 122)⟩,(R (R Z3092 u44 44) u58 58)⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R Z4276 u100 100),(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨(R Z1364 u31 31),Z5348,(R Z1364 u31 31),(R Z1364 u31 31)⟩,⟨Z2397,(R Z6731 u82 82),Z2397,Z2397⟩,(R u63 Z3241 63)⟩,⟨⟨(R u15 Z634 15),Z4678,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u32 (R u26 Z1511 26) 32),(R (R (R Z5759 u38 38) u100 100) u102 102),(R u32 (R u26 Z1511 26) 32),(R u32 (R u26 Z1511 26) 32)⟩,⟨(R u113 Z2634 113),(R (R Z7085 u24 24) u88 88),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3452⟩,⟨⟨(R u79 Z750 79),(R Z4933 u76 76),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R Z1894 u38 38),(R Z6036 u82 82),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u63 Z2826 63),Z7442,(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3703⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3742,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u79 Z755 79),(R (R Z4942 u76 76) u100 100),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R Z1919 u102 102),Z6052,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u127 Z2846 127),(R (R Z7499 u24 24) u88 88),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z194,Z4038,Z194,Z194⟩,⟨Z1076,(R (R Z5164 u38 38) u102 102),Z1076,Z1076⟩,⟨(R Z2214 u44 44),(R (R Z6379 u24 24) u88 88),(R Z2214 u44 44),(R Z2214 u44 44)⟩,(R u122 Z3099 122)⟩,⟨⟨(R u104 Z386 104),Z4300,(R u104 Z386 104),(R u104 Z386 104)⟩,⟨Z1383,Z5358,Z1383,Z1383⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6744,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,(R u127 Z3249 127)⟩,⟨⟨(R u79 Z656 79),Z4696,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u32 Z1516 32),(R Z5771 u100 100),(R u32 Z1516 32),(R u32 Z1516 32)⟩,⟨Z2660,(R (R Z7092 u24 24) u88 88),Z2660,Z2660⟩,Z3463⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3810,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z811,(R (R (R (R Z5012 u38 38) u76 76) u100 100) u102 102),Z811,Z811⟩,⟨(R u104 Z2064 104),Z6128,(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨(R u104 Z2899 104),(R (R Z7522 u24 24) u88 88),(R u104 Z2899 104),(R u104 Z2899 104)⟩⟩,⟨⟨Z247,(R Z4098 u76 76),Z247,Z247⟩,⟨Z1122,(R Z5212 u100 100),Z1122,Z1122⟩,⟨(R u108 (R (R Z2292 u76 76) u100 100) 108),Z6434,(R u108 (R (R Z2292 u76 76) u100 100) 108),(R u108 (R (R Z2292 u76 76) u100 100) 108)⟩,(R u63 Z3125 63)⟩,⟨⟨(R u65 Z447 65),Z4456,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u32 (R u26 Z1407 26) 32),Z5393,(R u32 (R u26 Z1407 26) 32),(R u32 (R u26 Z1407 26) 32)⟩,⟨(R u49 Z2511 49),(R (R Z6795 u24 24) u88 88),(R u49 Z2511 49),(R u49 Z2511 49)⟩,(R u63 Z3266 63)⟩,⟨⟨Z695,(R (R Z4759 u38 38) u102 102),Z695,Z695⟩,⟨(R u32 (R (R Z1627 u24 24) u31 31) 32),(R (R Z5800 u38 38) u102 102),(R u32 (R (R Z1627 u24 24) u31 31) 32),(R u32 (R (R Z1627 u24 24) u31 31) 32)⟩,⟨(R Z2696 u100 100),(R Z7191 u82 82),(R Z2696 u100 100),(R Z2696 u100 100)⟩,Z3538⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3863,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z978,(R Z5039 u76 76),Z978,Z978⟩,⟨Z2110,(R (R (R Z6178 u24 24) u82 82) u88 88),Z2110,Z2110⟩,⟨(R u122 Z2994 122),(R (R Z7564 u24 24) u88 88),(R u122 Z2994 122),(R u122 Z2994 122)⟩⟩,⟨⟨(R Z295 u102 102),Z4170,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R Z1179 u88 88),(R Z5271 u100 100),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2345,Z6512,Z2345,Z2345⟩,Z3186⟩,⟨⟨(R (R Z506 u76 76) u90 90),(R Z4568 u100 100),(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨(R Z1470 u31 31),(R (R Z5478 u38 38) u102 102),(R Z1470 u31 31),(R Z1470 u31 31)⟩,⟨(R u113 Z2536 113),(R (R Z6887 u24 24) u88 88),(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3317⟩,⟨⟨Z716,(R Z4863 u100 100),Z716,Z716⟩,⟨Z1736,Z5823,Z1736,Z1736⟩,⟨(R u113 Z2745 113),(R Z7248 u82 82),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3615⟩⟩,⟨⟨⟨Z148,Z3978,Z148,Z148⟩,⟨Z1025,(R (R Z5093 u38 38) u102 102),Z1025,Z1025⟩,⟨(R u108 Z2163 108),(R (R Z6294 u24 24) u88 88),(R u108 Z2163 108),(R u108 Z2163 108)⟩,⟨(R u127 Z3045 127),Z7735,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u79 Z341 79),Z4222,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u26 Z1296 26),Z5307,(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨Z2377,Z6659,Z2377,Z2377⟩,(R u122 Z3220 122)⟩,⟨⟨Z579,(R (R Z4616 u38 38) u102 102),Z579,Z579⟩,⟨Z1499,(R (R Z5673 u38 38) u102 102),Z1499,Z1499⟩,⟨(R u122 (R u113 Z2575 113) 122),(R (R Z6957 u24 24) u88 88),(R u122 (R u113 Z2575 113) 122),(R u122 (R u113 Z2575 113) 122)⟩,Z3393⟩,⟨⟨(R u15 Z737 15),(R Z4905 u76 76),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R Z1813 u100 100),Z5987,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2794,(R (R Z7399 u24 24) u88 88),Z2794,Z2794⟩,Z3661⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3756,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u15 Z760 15),(R Z4946 u76 76),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1977,Z6096,Z1977,Z1977⟩,⟨(R u127 Z2852 127),(R (R Z7504 u24 24) u88 88),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u1 Z211 1),(R Z4054 u76 76),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1084,Z5191,Z1084,Z1084⟩,⟨(R u108 Z2223 108),(R (R Z6388 u24 24) u88 88),(R u108 Z2223 108),(R u108 Z2223 108)⟩,Z3106⟩,⟨⟨(R u104 Z397 104),(R Z4332 u100 100),(R u104 Z397 104),(R u104 Z397 104)⟩,⟨(R Z1392 u83 83),(R Z5378 u100 100),(R Z1392 u83 83),(R Z1392 u83 83)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6752 u82 82),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,(R u127 Z3253 127)⟩,⟨⟨(R u79 Z660 79),Z4710,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1535,(R Z5784 u100 100),Z1535,Z1535⟩,⟨Z2667,Z7114,Z2667,Z2667⟩,Z3491⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3823,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u49 (R u1 Z831 1) 49),(R (R Z5020 u76 76) u100 100),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u104 (R (R Z2077 u100 100) u102 102) 104),Z6139,(R u104 (R (R Z2077 u100 100) u102 102) 104),(R u104 (R (R Z2077 u100 100) u102 102) 104)⟩,⟨(R u49 Z2927 49),(R (R Z7528 u24 24) u88 88),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R Z269 u38 38),(R Z4108 u76 76),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R Z1126 u88 88),Z5218,(R Z1126 u88 88),(R Z1126 u88 88)⟩,⟨Z2300,Z6442,Z2300,Z2300⟩,(R u63 Z3140 63)⟩,⟨⟨Z455,(R Z4476 u100 100),Z455,Z455⟩,⟨(R u32 Z1412 32),Z5400,(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨(R u49 Z2524 49),(R (R Z6803 u24 24) u88 88),(R u49 Z2524 49),(R u49 Z2524 49)⟩,(R u63 Z3270 63)⟩,⟨⟨Z704,Z4779,Z704,Z704⟩,⟨(R u32 (R (R Z1631 u24 24) u31 31) 32),(R (R Z5804 u38 38) u102 102),(R u32 (R (R Z1631 u24 24) u31 31) 32),(R u32 (R (R Z1631 u24 24) u31 31) 32)⟩,⟨Z2700,(R (R (R Z7205 u24 24) u82 82) u88 88),Z2700,Z2700⟩,Z3564⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3873,(R Z87 u82 82),(R Z87 u82 82)⟩,⟨Z985,(R Z5056 u76 76),Z985,Z985⟩,⟨Z2122,(R Z6199 u82 82),Z2122,Z2122⟩,⟨(R u122 Z3005 122),Z7637,(R u122 Z3005 122),(R u122 Z3005 122)⟩⟩,⟨⟨(R Z299 u102 102),Z4186,(R Z299 u102 102),(R Z299 u102 102)⟩,⟨(R u26 Z1236 26),(R Z5275 u100 100),(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨Z2351,Z6559,Z2351,Z2351⟩,(R Z3200 u58 58)⟩,⟨⟨(R Z510 u90 90),(R Z4580 u100 100),(R Z510 u90 90),(R Z510 u90 90)⟩,⟨Z1480,Z5490,Z1480,Z1480⟩,⟨Z2541,(R Z6920 u83 83),Z2541,Z2541⟩,Z3323⟩,⟨⟨Z720,(R (R Z4868 u38 38) u102 102),Z720,Z720⟩,⟨(R (R Z1761 u100 100) u102 102),Z5840,(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨Z2768,(R Z7290 u82 82),Z2768,Z2768⟩,Z3619⟩⟩,⟨⟨⟨Z160,Z3986,Z160,Z160⟩,⟨Z1049,Z5135,Z1049,Z1049⟩,⟨(R u122 Z2168 122),Z6344,(R u122 Z2168 122),(R u122 Z2168 122)⟩,(R u127 Z3056 127)⟩,⟨⟨Z349,Z4238,Z349,Z349⟩,⟨(R u26 Z1305 26),(R (R Z5318 u38 38) u102 102),(R u26 Z1305 26),(R u26 Z1305 26)⟩,⟨Z2384,Z6691,Z2384,Z2384⟩,(R u63 Z3232 63)⟩,⟨⟨(R Z589 u44 44),Z4636,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R u32 Z1503 32),Z5706,(R u32 Z1503 32),(R u32 Z1503 32)⟩,⟨(R u49 Z2598 49),Z6990,(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3399⟩,⟨⟨(R u79 Z743 79),(R Z4921 u76 76),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1821,Z6007,Z1821,Z1821⟩,⟨(R Z2802 u102 102),(R (R Z7403 u24 24) u88 88),(R Z2802 u102 102),(R Z2802 u102 102)⟩,Z3680⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3761,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u32 (R u15 Z764 15) 32),(R Z4959 u76 76),(R u32 (R u15 Z764 15) 32),(R u32 (R u15 Z764 15) 32)⟩,⟨Z2003,Z6110,Z2003,Z2003⟩,⟨(R Z2881 u24 24),(R (R Z7510 u24 24) u88 88),(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R u65 Z226 65),(R Z4064 u76 76),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1094,(R (R Z5199 u38 38) u102 102),Z1094,Z1094⟩,⟨Z2241,Z6402,Z2241,Z2241⟩,(R u122 (R u108 Z3111 108) 122)⟩,⟨⟨(R u1 Z415 1),Z4356,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u26 Z1396 26),(R (R Z5383 u38 38) u102 102),(R u26 Z1396 26),(R u26 Z1396 26)⟩,⟨(R Z2477 u44 44),(R Z6762 u82 82),(R Z2477 u44 44),(R Z2477 u44 44)⟩,(R u127 Z3257 127)⟩,⟨⟨Z677,Z4718,Z677,Z677⟩,⟨(R (R Z1548 u90 90) u96 96),(R (R Z5790 u38 38) u102 102),(R (R Z1548 u90 90) u96 96),(R (R Z1548 u90 90) u96 96)⟩,⟨Z2680,Z7139,Z2680,Z2680⟩,Z3505⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3829,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z887,(R (R (R Z5024 u38 38) u76 76) u102 102),Z887,Z887⟩,⟨(R u104 (R Z2081 u100 100) 104),Z6155,(R u104 (R Z2081 u100 100) 104),(R u104 (R Z2081 u100 100) 104)⟩,⟨(R u122 (R u113 Z2946 113) 122),(R (R Z7537 u24 24) u88 88),(R u122 (R u113 Z2946 113) 122),(R u122 (R u113 Z2946 113) 122)⟩⟩,⟨⟨Z275,Z4126,Z275,Z275⟩,⟨Z1141,Z5245,Z1141,Z1141⟩,⟨Z2327,Z6460,Z2327,Z2327⟩,(R u127 Z3154 127)⟩,⟨⟨(R u26 Z471 26),Z4500,(R u26 Z471 26),(R u26 Z471 26)⟩,⟨(R (R Z1442 u90 90) u96 96),Z5415,(R (R Z1442 u90 90) u96 96),(R (R Z1442 u90 90) u96 96)⟩,⟨(R u113 Z2528 113),Z6823,(R u113 Z2528 113),(R u113 Z2528 113)⟩,(R u63 (R u32 Z3274 32) 63)⟩,⟨⟨Z708,(R (R Z4790 u38 38) u102 102),Z708,Z708⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5810 u38 38) u102 102),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2727 113),(R (R (R Z7211 u24 24) u82 82) u88 88),(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3579⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3879,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1016,Z5069,Z1016,Z1016⟩,⟨Z2133,(R Z6219 u82 82),Z2133,Z2133⟩,⟨(R u122 (R Z3014 u90 90) 122),Z7646,(R u122 (R Z3014 u90 90) 122),(R u122 (R Z3014 u90 90) 122)⟩⟩,⟨⟨(R u15 Z308 15),Z4204,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R Z1283 u90 90),(R (R Z5279 u38 38) u102 102),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2360,Z6587,Z2360,Z2360⟩,(R u122 Z3210 122)⟩,⟨⟨(R u15 Z519 15),(R (R Z4596 u38 38) u102 102),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1490,(R (R (R Z5608 u38 38) u100 100) u102 102),Z1490,Z1490⟩,⟨(R u49 Z2547 49),(R (R Z6946 u24 24) u88 88),(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3357⟩,⟨⟨(R u15 Z726 15),(R (R Z4872 u38 38) u102 102),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1786,Z5869,Z1786,Z1786⟩,⟨(R Z2777 u38 38),(R (R (R Z7317 u24 24) u83 83) u88 88),(R Z2777 u38 38),(R Z2777 u38 38)⟩,Z3635⟩⟩,⟨⟨⟨Z173,(R (R Z4014 u38 38) u102 102),Z173,Z173⟩,⟨Z1057,(R Z5156 u100 100),Z1057,Z1057⟩,⟨(R u122 (R u108 Z2176 108) 122),(R (R Z6358 u24 24) u88 88),(R u122 (R u108 Z2176 108) 122),(R u122 (R u108 Z2176 108) 122)⟩,(R u127 Z3063 127)⟩,⟨⟨(R Z374 u24 24),Z4250,(R Z374 u24 24),(R Z374 u24 24)⟩,⟨Z1355,Z5326,Z1355,Z1355⟩,⟨Z2393,(R (R Z6717 u24 24) u88 88),Z2393,Z2393⟩,(R u63 Z3237 63)⟩,⟨⟨(R u15 Z621 15),Z4660,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u26 Z1507 26),(R (R (R Z5756 u38 38) u100 100) u102 102),(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨(R u113 Z2622 113),(R (R Z7082 u24 24) u88 88),(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3434⟩,⟨⟨(R u79 Z747 79),(R Z4929 u76 76),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1871,Z6030,Z1871,Z1871⟩,⟨Z2806,(R (R Z7409 u24 24) u88 88),Z2806,Z2806⟩,Z3697⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3774,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u32 (R u15 Z768 15) 32),(R Z4987 u76 76),(R u32 (R u15 Z768 15) 32),(R u32 (R u15 Z768 15) 32)⟩,⟨(R u104 Z2009 104),Z6118,(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u104 Z2888 104),(R (R Z7516 u24 24) u88 88),(R u104 Z2888 104),(R u104 Z2888 104)⟩⟩,⟨⟨(R u65 Z237 65),(R (R (R Z4086 u38 38) u76 76) u102 102),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R Z1100 u24 24),Z5204,(R Z1100 u24 24),(R Z1100 u24 24)⟩,⟨(R u108 Z2280 108),Z6411,(R u108 Z2280 108),(R u108 Z2280 108)⟩,Z3115⟩,⟨⟨(R u65 Z437 65),(R (R Z4436 u38 38) u102 102),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u32 Z1401 32),(R (R Z5387 u38 38) u102 102),(R u32 Z1401 32),(R u32 Z1401 32)⟩,⟨(R u108 (R u104 Z2497 104) 108),(R Z6777 u83 83),(R u108 (R u104 Z2497 104) 108),(R u108 (R u104 Z2497 104) 108)⟩,(R u127 Z3261 127)⟩,⟨⟨Z690,(R Z4733 u76 76),Z690,Z690⟩,⟨(R (R Z1552 u90 90) u96 96),(R (R Z5796 u38 38) u102 102),(R (R Z1552 u90 90) u96 96),(R (R Z1552 u90 90) u96 96)⟩,⟨Z2688,(R (R (R (R Z7174 u24 24) u82 82) u83 83) u88 88),Z2688,Z2688⟩,Z3524⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3854,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z970,(R (R (R Z5028 u38 38) u76 76) u102 102),Z970,Z970⟩,⟨Z2105,Z6163,Z2105,Z2105⟩,⟨(R u113 Z2955 113),(R (R Z7554 u24 24) u88 88),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z285,(R Z4152 u100 100),Z285,Z285⟩,⟨(R (R Z1154 u24 24) u31 31),Z5257,(R (R Z1154 u24 24) u31 31),(R (R Z1154 u24 24) u31 31)⟩,⟨Z2339,Z6486,Z2339,Z2339⟩,(R u127 Z3165 127)⟩,⟨⟨(R u26 Z478 26),(R (R (R Z4556 u38 38) u100 100) u102 102),(R u26 Z478 26),(R u26 Z478 26)⟩,⟨(R (R (R Z1446 u76 76) u90 90) u96 96),(R Z5469 u100 100),(R (R (R Z1446 u76 76) u90 90) u96 96),(R (R (R Z1446 u76 76) u90 90) u96 96)⟩,⟨(R u113 Z2532 113),Z6836,(R u113 Z2532 113),(R u113 Z2532 113)⟩,(R u127 Z3295 127)⟩,⟨⟨Z712,Z4837,Z712,Z712⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5814 u38 38) u102 102),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2738 113),(R Z7227 u82 82),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3594⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3885,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R (R Z1020 u82 82) u83 83),(R Z5078 u100 100),(R (R Z1020 u82 82) u83 83),(R (R Z1020 u82 82) u83 83)⟩,⟨Z2141,(R Z6246 u83 83),Z2141,Z2141⟩,⟨Z3018,Z7657,Z3018,Z3018⟩⟩,⟨⟨(R u79 Z331 79),(R (R Z4217 u38 38) u102 102),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u26 Z1290 26),(R (R Z5283 u38 38) u102 102),(R u26 Z1290 26),(R u26 Z1290 26)⟩,⟨(R Z2369 u38 38),Z6615,(R Z2369 u38 38),(R Z2369 u38 38)⟩,(R u122 Z3215 122)⟩,⟨⟨(R u79 Z555 79),(R (R Z4606 u38 38) u102 102),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1494,Z5643,Z1494,Z1494⟩,⟨(R u122 (R u113 Z2569 113) 122),(R (R Z6950 u24 24) u88 88),(R u122 (R u113 Z2569 113) 122),(R u122 (R u113 Z2569 113) 122)⟩,Z3376⟩,⟨⟨(R u15 Z731 15),Z4893,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1808,(R Z5967 u83 83),Z1808,Z1808⟩,⟨Z2783,(R Z7334 u83 83),Z2783,Z2783⟩,Z3642⟩⟩,⟨⟨⟨(R Z190 u100 100),Z4030,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z1071,(R (R Z5160 u38 38) u102 102),Z1071,Z1071⟩,⟨(R u122 Z2182 122),(R (R Z6366 u24 24) u88 88),(R u122 Z2182 122),(R u122 Z2182 122)⟩,(R (R Z3094 u44 44) u58 58)⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R (R Z4278 u38 38) u102 102),(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨(R Z1366 u31 31),Z5350,(R Z1366 u31 31),(R Z1366 u31 31)⟩,⟨(R Z2398 u102 102),(R (R Z6734 u24 24) u88 88),(R Z2398 u102 102),(R Z2398 u102 102)⟩,(R u63 Z3242 63)⟩,⟨⟨(R u79 Z645 79),Z4680,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u32 (R u26 Z1512 26) 32),(R (R (R Z5760 u38 38) u100 100) u102 102),(R u32 (R u26 Z1512 26) 32),(R u32 (R u26 Z1512 26) 32)⟩,⟨(R Z2645 u83 83),(R (R Z7086 u24 24) u88 88),(R Z2645 u83 83),(R Z2645 u83 83)⟩,Z3455⟩,⟨⟨(R u79 Z751 79),(R Z4935 u76 76),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R Z1896 u38 38),Z6044,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u127 Z2834 127),(R (R Z7489 u24 24) u88 88),(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3745,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u79 Z757 79),(R (R (R Z4943 u38 38) u76 76) u102 102),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R Z1920 u102 102),Z6054,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u127 Z2847 127),(R (R Z7501 u24 24) u88 88),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u1 Z199 1),Z4040,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z1081,Z5165,Z1081,Z1081⟩,⟨(R u108 Z2217 108),(R (R Z6380 u24 24) u88 88),(R u108 Z2217 108),(R u108 Z2217 108)⟩,(R u122 (R u108 Z3100 108) 122)⟩,⟨⟨Z390,Z4302,Z390,Z390⟩,⟨(R Z1388 u83 83),Z5359,(R Z1388 u83 83),(R Z1388 u83 83)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6745,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,(R u127 Z3250 127)⟩,⟨⟨(R u79 Z657 79),Z4698,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u26 Z1517 26),(R Z5773 u100 100),(R u26 Z1517 26),(R u26 Z1517 26)⟩,⟨Z2664,(R (R Z7093 u24 24) u88 88),Z2664,Z2664⟩,Z3465⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3813,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u49 (R u1 Z821 1) 49),(R (R Z5014 u76 76) u100 100),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u104 Z2065 104),Z6130,(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨(R u104 Z2902 104),(R (R Z7523 u24 24) u88 88),(R u104 Z2902 104),(R u104 Z2902 104)⟩⟩,⟨⟨Z249,(R Z4100 u76 76),Z249,Z249⟩,⟨(R (R Z1123 u82 82) u88 88),(R (R Z5213 u38 38) u102 102),(R (R Z1123 u82 82) u88 88),(R (R Z1123 u82 82) u88 88)⟩,⟨(R u108 (R (R Z2293 u76 76) u100 100) 108),Z6435,(R u108 (R (R Z2293 u76 76) u100 100) 108),(R u108 (R (R Z2293 u76 76) u100 100) 108)⟩,(R u63 Z3126 63)⟩,⟨⟨(R u65 Z449 65),Z4458,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u26 Z1408 26),Z5395,(R u26 Z1408 26),(R u26 Z1408 26)⟩,⟨(R u49 Z2514 49),(R (R Z6796 u24 24) u88 88),(R u49 Z2514 49),(R u49 Z2514 49)⟩,(R u63 Z3267 63)⟩,⟨⟨Z697,Z4768,Z697,Z697⟩,⟨(R u32 (R (R Z1628 u24 24) u31 31) 32),(R (R Z5801 u38 38) u102 102),(R u32 (R (R Z1628 u24 24) u31 31) 32),(R u32 (R (R Z1628 u24 24) u31 31) 32)⟩,⟨(R Z2697 u100 100),(R (R (R Z7202 u24 24) u82 82) u88 88),(R Z2697 u100 100),(R Z2697 u100 100)⟩,Z3539⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3864,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z979,(R Z5041 u76 76),Z979,Z979⟩,⟨Z2112,(R Z6187 u82 82),Z2112,Z2112⟩,⟨(R u122 Z2997 122),Z7567,(R u122 Z2997 122),(R u122 Z2997 122)⟩⟩,⟨⟨(R Z296 u102 102),Z4174,(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R (R Z1180 u83 83) u88 88),(R Z5272 u100 100),(R (R Z1180 u83 83) u88 88),(R (R Z1180 u83 83) u88 88)⟩,⟨Z2347,Z6519,Z2347,Z2347⟩,Z3197⟩,⟨⟨(R Z507 u76 76),(R Z4572 u100 100),(R Z507 u76 76),(R Z507 u76 76)⟩,⟨(R Z1471 u31 31),(R (R Z5480 u38 38) u102 102),(R Z1471 u31 31),(R Z1471 u31 31)⟩,⟨(R u113 Z2537 113),Z6889,(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3318⟩,⟨⟨Z717,(R Z4864 u100 100),Z717,Z717⟩,⟨(R Z1737 u38 38),Z5824,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2750,(R Z7254 u82 82),Z2750,Z2750⟩,Z3616⟩⟩,⟨⟨⟨Z154,Z3980,Z154,Z154⟩,⟨Z1038,(R (R Z5118 u38 38) u102 102),Z1038,Z1038⟩,⟨(R u108 Z2164 108),Z6298,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R u127 Z3049 127),Z7766,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u79 Z343 79),Z4224,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u26 Z1299 26),Z5308,(R u26 Z1299 26),(R u26 Z1299 26)⟩,⟨Z2378,Z6663,Z2378,Z2378⟩,(R u122 Z3221 122)⟩,⟨⟨Z586,(R (R Z4618 u38 38) u102 102),Z586,Z586⟩,⟨Z1500,(R (R Z5676 u38 38) u102 102),Z1500,Z1500⟩,⟨Z2594,Z6971,Z2594,Z2594⟩,Z3394⟩,⟨⟨(R u15 Z739 15),(R (R (R Z4912 u38 38) u76 76) u102 102),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R Z1814 u100 100),Z5991,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2797,(R (R Z7400 u24 24) u88 88),Z2797,Z2797⟩,Z3663⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3758,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u32 (R u15 Z761 15) 32),(R Z4948 u76 76),(R u32 (R u15 Z761 15) 32),(R u32 (R u15 Z761 15) 32)⟩,⟨Z1990,(R Z6103 u82 82),Z1990,Z1990⟩,⟨Z2855,(R (R Z7506 u24 24) u88 88),Z2855,Z2855⟩⟩,⟨⟨(R u1 Z213 1),(R Z4056 u76 76),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1085,Z5195,Z1085,Z1085⟩,⟨(R u108 Z2224 108),(R (R Z6390 u24 24) u88 88),(R u108 Z2224 108),(R u108 Z2224 108)⟩,(R u108 Z3107 108)⟩,⟨⟨(R Z400 u88 88),(R (R Z4334 u38 38) u102 102),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨(R Z1393 u83 83),(R Z5380 u100 100),(R Z1393 u83 83),(R Z1393 u83 83)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6754 u82 82),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,(R u127 Z3254 127)⟩,⟨⟨Z669,Z4712,Z669,Z669⟩,⟨Z1536,(R Z5785 u100 100),Z1536,Z1536⟩,⟨Z2670,Z7128,Z2670,Z2670⟩,Z3495⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3826,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u113 (R u65 Z856 65) 113),(R (R (R Z5021 u38 38) u76 76) u102 102),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u104 (R (R Z2078 u100 100) u102 102) 104),Z6140,(R u104 (R (R Z2078 u100 100) u102 102) 104),(R u104 (R (R Z2078 u100 100) u102 102) 104)⟩,⟨(R u49 Z2932 49),(R (R Z7529 u24 24) u88 88),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R Z270 u38 38),(R Z4110 u76 76),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R Z1127 u82 82),(R Z5237 u100 100),(R Z1127 u82 82),(R Z1127 u82 82)⟩,⟨Z2303,Z6455,Z2303,Z2303⟩,(R u127 Z3151 127)⟩,⟨⟨Z459,(R (R Z4478 u38 38) u102 102),Z459,Z459⟩,⟨(R u32 Z1413 32),Z5404,(R u32 Z1413 32),(R u32 Z1413 32)⟩,⟨(R u113 Z2525 113),(R (R Z6804 u24 24) u88 88),(R u113 Z2525 113),(R u113 Z2525 113)⟩,(R u63 (R u32 Z3271 32) 63)⟩,⟨⟨Z705,Z4783,Z705,Z705⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5806 u38 38) u102 102),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2706 49),(R (R (R Z7206 u24 24) u82 82) u88 88),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3566⟩⟩,⟨⟨⟨Z88,Z3874,Z88,Z88⟩,⟨Z986,(R Z5063 u100 100),Z986,Z986⟩,⟨Z2125,(R Z6204 u82 82),Z2125,Z2125⟩,⟨(R u122 Z3008 122),Z7639,(R u122 Z3008 122),(R u122 Z3008 122)⟩⟩,⟨⟨Z300,Z4190,Z300,Z300⟩,⟨(R u26 Z1241 26),(R Z5276 u100 100),(R u26 Z1241 26),(R u26 Z1241 26)⟩,⟨Z2352,Z6563,Z2352,Z2352⟩,Z3201⟩,⟨⟨(R (R Z511 u76 76) u90 90),(R Z4588 u100 100),(R (R Z511 u76 76) u90 90),(R (R Z511 u76 76) u90 90)⟩,⟨Z1481,Z5491,Z1481,Z1481⟩,⟨(R u49 Z2542 49),(R Z6929 u83 83),(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3324⟩,⟨⟨Z721,(R (R Z4869 u38 38) u102 102),Z721,Z721⟩,⟨(R Z1762 u100 100),Z5851,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R Z2774 u38 38),(R (R (R Z7293 u24 24) u83 83) u88 88),(R Z2774 u38 38),(R Z2774 u38 38)⟩,Z3620⟩⟩,⟨⟨⟨Z161,Z3998,Z161,Z161⟩,⟨Z1051,Z5137,Z1051,Z1051⟩,⟨(R u122 Z2172 122),(R (R Z6350 u24 24) u88 88),(R u122 Z2172 122),(R u122 Z2172 122)⟩,(R u127 Z3057 127)⟩,⟨⟨Z353,Z4240,Z353,Z353⟩,⟨(R (R u26 Z1311 26) u58 58),Z5319,(R (R u26 Z1311 26) u58 58),(R (R u26 Z1311 26) u58 58)⟩,⟨Z2386,Z6695,Z2386,Z2386⟩,(R u63 Z3233 63)⟩,⟨⟨(R Z590 u44 44),Z4638,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u32 Z1504 32),(R (R (R Z5753 u38 38) u100 100) u102 102),(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨(R u49 Z2609 49),(R (R (R Z7039 u24 24) u82 82) u88 88),(R u49 Z2609 49),(R u49 Z2609 49)⟩,Z3420⟩,⟨⟨(R u79 Z744 79),(R Z4924 u76 76),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1822,Z6015,Z1822,Z1822⟩,⟨(R Z2803 u102 102),(R (R Z7405 u24 24) u88 88),(R Z2803 u102 102),(R Z2803 u102 102)⟩,Z3683⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3762,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u15 Z765 15),(R Z4965 u76 76),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u104 Z2004 104),(R (R Z6114 u24 24) u88 88),(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R (R Z2883 u24 24) u40 40),(R (R Z7512 u24 24) u88 88),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨(R u65 Z227 65),(R Z4072 u76 76),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1095,Z5200,Z1095,Z1095⟩,⟨(R u108 Z2269 108),Z6406,(R u108 Z2269 108),(R u108 Z2269 108)⟩,(R u122 Z3112 122)⟩,⟨⟨(R u1 Z423 1),Z4422,(R u1 Z423 1),(R u1 Z423 1)⟩,⟨(R u26 Z1398 26),(R (R Z5384 u38 38) u102 102),(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨(R (R Z2479 u40 40) u44 44),(R (R (R Z6765 u24 24) u83 83) u88 88),(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,(R u127 Z3258 127)⟩,⟨⟨Z680,Z4720,Z680,Z680⟩,⟨(R (R Z1549 u90 90) u96 96),(R (R Z5791 u38 38) u102 102),(R (R Z1549 u90 90) u96 96),(R (R Z1549 u90 90) u96 96)⟩,⟨Z2682,Z7142,Z2682,Z2682⟩,Z3506⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3830,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z922,(R (R (R Z5025 u38 38) u76 76) u102 102),Z922,Z922⟩,⟨(R u104 (R (R Z2082 u100 100) u102 102) 104),Z6158,(R u104 (R (R Z2082 u100 100) u102 102) 104),(R u104 (R (R Z2082 u100 100) u102 102) 104)⟩,⟨(R u122 (R u113 Z2947 113) 122),(R (R Z7542 u24 24) u88 88),(R u122 (R u113 Z2947 113) 122),(R u122 (R u113 Z2947 113) 122)⟩⟩,⟨⟨Z276,Z4138,Z276,Z276⟩,⟨Z1142,Z5246,Z1142,Z1142⟩,⟨Z2329,Z6462,Z2329,Z2329⟩,(R u127 Z3162 127)⟩,⟨⟨Z472,Z4502,Z472,Z472⟩,⟨(R (R (R Z1443 u76 76) u90 90) u96 96),Z5417,(R (R (R Z1443 u76 76) u90 90) u96 96),(R (R (R Z1443 u76 76) u90 90) u96 96)⟩,⟨(R u113 Z2529 113),Z6826,(R u113 Z2529 113),(R u113 Z2529 113)⟩,(R u127 Z3291 127)⟩,⟨⟨Z709,Z4791,Z709,Z709⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5811 u38 38) u102 102),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2731 113),(R (R (R Z7212 u24 24) u82 82) u88 88),(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3589⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3880,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R (R (R Z1017 u82 82) u83 83) u88 88),Z5072,(R (R (R Z1017 u82 82) u83 83) u88 88),(R (R (R Z1017 u82 82) u83 83) u88 88)⟩,⟨Z2134,(R Z6223 u82 82),Z2134,Z2134⟩,⟨(R u122 (R Z3015 u90 90) 122),Z7648,(R u122 (R Z3015 u90 90) 122),(R u122 (R Z3015 u90 90) 122)⟩⟩,⟨⟨(R u15 Z309 15),Z4206,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R Z1285 u90 90),(R (R Z5280 u38 38) u102 102),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2361,Z6591,Z2361,Z2361⟩,Z3211⟩,⟨⟨(R u15 Z531 15),(R (R Z4600 u38 38) u102 102),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1491,(R (R Z5618 u38 38) u102 102),Z1491,Z1491⟩,⟨(R u49 Z2548 49),(R (R Z6947 u24 24) u88 88),(R u49 Z2548 49),(R u49 Z2548 49)⟩,Z3359⟩,⟨⟨(R u15 Z727 15),(R (R Z4874 u38 38) u102 102),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1787,Z5872,Z1787,Z1787⟩,⟨(R Z2778 u38 38),(R (R (R Z7318 u24 24) u83 83) u88 88),(R Z2778 u38 38),(R Z2778 u38 38)⟩,Z3637⟩⟩,⟨⟨⟨Z179,(R (R Z4016 u38 38) u102 102),Z179,Z179⟩,⟨Z1058,(R (R Z5157 u38 38) u102 102),Z1058,Z1058⟩,⟨(R u108 Z2177 108),(R (R Z6359 u24 24) u88 88),(R u108 Z2177 108),(R u108 Z2177 108)⟩,Z3068⟩,⟨⟨(R Z375 u40 40),Z4262,(R Z375 u40 40),(R Z375 u40 40)⟩,⟨Z1356,Z5340,Z1356,Z1356⟩,⟨(R Z2395 u102 102),Z6719,(R Z2395 u102 102),(R Z2395 u102 102)⟩,(R u63 Z3238 63)⟩,⟨⟨(R u15 Z622 15),Z4664,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1509,(R (R (R Z5757 u38 38) u100 100) u102 102),Z1509,Z1509⟩,⟨(R u113 Z2623 113),(R (R Z7083 u24 24) u88 88),(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3436⟩,⟨⟨(R u79 Z748 79),(R Z4930 u76 76),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R Z1892 u38 38),Z6032,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u63 Z2814 63),Z7423,(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3699⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3793,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u79 Z786 79),(R Z4989 u76 76),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u104 Z2010 104),Z6119,(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u104 Z2891 104),(R (R Z7518 u24 24) u88 88),(R u104 Z2891 104),(R u104 Z2891 104)⟩⟩,⟨⟨(R u65 Z238 65),(R (R (R Z4087 u38 38) u76 76) u102 102),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1110,Z5206,Z1110,Z1110⟩,⟨(R u108 (R Z2289 u100 100) 108),Z6414,(R u108 (R Z2289 u100 100) 108),(R u108 (R Z2289 u100 100) 108)⟩,(R u108 Z3116 108)⟩,⟨⟨(R u65 Z440 65),Z4444,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1404,(R (R Z5388 u38 38) u102 102),Z1404,Z1404⟩,⟨(R u108 (R u104 Z2498 104) 108),(R (R Z6779 u24 24) u88 88),(R u108 (R u104 Z2498 104) 108),(R u108 (R u104 Z2498 104) 108)⟩,(R u127 Z3263 127)⟩,⟨⟨Z691,(R Z4735 u76 76),Z691,Z691⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5797 u38 38) u102 102),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2691,(R (R Z7186 u82 82) u83 83),Z2691,Z2691⟩,Z3525⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3858,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z972,(R Z5029 u76 76),Z972,Z972⟩,⟨Z2107,Z6164,Z2107,Z2107⟩,⟨(R u113 Z2956 113),(R (R Z7555 u24 24) u88 88),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z287,(R (R Z4154 u38 38) u102 102),Z287,Z287⟩,⟨Z1171,(R (R (R Z5268 u38 38) u100 100) u102 102),Z1171,Z1171⟩,⟨Z2342,Z6495,Z2342,Z2342⟩,(R u127 Z3166 127)⟩,⟨⟨Z481,(R Z4560 u100 100),Z481,Z481⟩,⟨Z1447,(R (R Z5473 u38 38) u102 102),Z1447,Z1447⟩,⟨(R u113 Z2533 113),Z6842,(R u113 Z2533 113),(R u113 Z2533 113)⟩,(R u127 Z3296 127)⟩,⟨⟨Z713,(R (R (R Z4859 u38 38) u100 100) u102 102),Z713,Z713⟩,⟨Z1712,(R (R Z5815 u38 38) u102 102),Z1712,Z1712⟩,⟨(R u113 Z2739 113),(R Z7234 u82 82),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3596⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3886,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R (R Z1021 u83 83) u88 88),(R (R Z5079 u38 38) u102 102),(R (R Z1021 u83 83) u88 88),(R (R Z1021 u83 83) u88 88)⟩,⟨Z2143,(R Z6255 u83 83),Z2143,Z2143⟩,⟨(R u63 Z3024 63),Z7688,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u79 Z334 79),(R (R Z4218 u38 38) u102 102),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R u26 Z1291 26),(R (R Z5284 u38 38) u102 102),(R u26 Z1291 26),(R u26 Z1291 26)⟩,⟨(R Z2370 u38 38),Z6619,(R Z2370 u38 38),(R Z2370 u38 38)⟩,(R u122 Z3216 122)⟩,⟨⟨(R u79 Z556 79),(R (R Z4608 u38 38) u102 102),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1495,Z5652,Z1495,Z1495⟩,⟨(R u113 Z2570 113),(R (R Z6953 u24 24) u88 88),(R u113 Z2570 113),(R u113 Z2570 113)⟩,Z3378⟩,⟨⟨(R u15 Z732 15),Z4902,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1809,(R (R Z5974 u24 24) u88 88),Z1809,Z1809⟩,⟨Z2788,(R Z7353 u83 83),Z2788,Z2788⟩,Z3644⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),Z4032,(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,⟨Z1072,(R (R Z5161 u38 38) u102 102),Z1072,Z1072⟩,⟨Z2189,(R (R Z6367 u24 24) u88 88),Z2189,Z2189⟩,(R (R Z3095 u44 44) u58 58)⟩,⟨⟨(R (R Z379 u24 24) u40 40),(R (R Z4280 u38 38) u102 102),(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨Z1370,Z5351,Z1370,Z1370⟩,⟨(R Z2400 u102 102),Z6738,(R Z2400 u102 102),(R Z2400 u102 102)⟩,(R u63 Z3244 63)⟩,⟨⟨(R u79 Z646 79),Z4684,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u32 (R u26 Z1513 26) 32),(R Z5761 u100 100),(R u32 (R u26 Z1513 26) 32),(R u32 (R u26 Z1513 26) 32)⟩,⟨Z2647,(R (R Z7087 u24 24) u88 88),Z2647,Z2647⟩,Z3456⟩,⟨⟨(R u79 Z752 79),(R Z4936 u76 76),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1897,(R (R Z6046 u24 24) u88 88),Z1897,Z1897⟩,⟨(R u127 Z2837 127),(R (R Z7490 u24 24) u88 88),(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3746,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z758,(R Z4944 u76 76),Z758,Z758⟩,⟨(R Z1922 u102 102),Z6072,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u127 Z2849 127),(R (R Z7502 u24 24) u88 88),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u1 Z200 1),(R Z4050 u76 76),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1082,Z5174,Z1082,Z1082⟩,⟨(R u108 Z2218 108),(R (R Z6386 u24 24) u88 88),(R u108 Z2218 108),(R u108 Z2218 108)⟩,(R u122 Z3101 122)⟩,⟨⟨(R u104 Z392 104),Z4306,(R u104 Z392 104),(R u104 Z392 104)⟩,⟨(R Z1389 u83 83),(R (R (R Z5373 u38 38) u100 100) u102 102),(R Z1389 u83 83),(R Z1389 u83 83)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z6748 u82 82) u83 83),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,(R u127 Z3251 127)⟩,⟨⟨(R u79 Z658 79),Z4700,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u26 Z1519 26),(R Z5778 u100 100),(R u26 Z1519 26),(R u26 Z1519 26)⟩,⟨Z2665,Z7107,Z2665,Z2665⟩,Z3488⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3816,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u49 (R u1 Z827 1) 49),(R (R Z5017 u76 76) u100 100),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u104 Z2066 104),Z6131,(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨(R Z2907 u88 88),(R (R Z7525 u24 24) u88 88),(R Z2907 u88 88),(R Z2907 u88 88)⟩⟩,⟨⟨Z261,(R Z4104 u76 76),Z261,Z261⟩,⟨(R (R Z1124 u82 82) u88 88),Z5214,(R (R Z1124 u82 82) u88 88),(R (R Z1124 u82 82) u88 88)⟩,⟨(R u108 (R (R Z2294 u76 76) u100 100) 108),Z6438,(R u108 (R (R Z2294 u76 76) u100 100) 108),(R u108 (R (R Z2294 u76 76) u100 100) 108)⟩,(R u63 Z3127 63)⟩,⟨⟨(R u65 Z450 65),Z4466,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u26 Z1410 26),Z5396,(R u26 Z1410 26),(R u26 Z1410 26)⟩,⟨(R u49 Z2515 49),(R (R Z6797 u24 24) u88 88),(R u49 Z2515 49),(R u49 Z2515 49)⟩,(R u63 (R u32 Z3268 32) 63)⟩,⟨⟨Z702,(R Z4774 u100 100),Z702,Z702⟩,⟨(R u32 (R Z1629 u31 31) 32),(R (R Z5802 u38 38) u102 102),(R u32 (R Z1629 u31 31) 32),(R u32 (R Z1629 u31 31) 32)⟩,⟨(R Z2698 u100 100),(R (R (R Z7203 u24 24) u82 82) u88 88),(R Z2698 u100 100),(R Z2698 u100 100)⟩,Z3540⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3866,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z980,(R Z5046 u76 76),Z980,Z980⟩,⟨Z2113,(R Z6195 u82 82),Z2113,Z2113⟩,⟨(R u122 Z3002 122),Z7633,(R u122 Z3002 122),(R u122 Z3002 122)⟩⟩,⟨⟨(R Z297 u102 102),Z4176,(R Z297 u102 102),(R Z297 u102 102)⟩,⟨(R Z1181 u83 83),(R Z5273 u100 100),(R Z1181 u83 83),(R Z1181 u83 83)⟩,⟨Z2348,Z6535,Z2348,Z2348⟩,(R Z3198 u58 58)⟩,⟨⟨(R (R Z508 u76 76) u90 90),(R Z4574 u100 100),(R (R Z508 u76 76) u90 90),(R (R Z508 u76 76) u90 90)⟩,⟨Z1478,Z5484,Z1478,Z1478⟩,⟨(R u113 Z2538 113),(R (R (R Z6903 u24 24) u82 82) u88 88),(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3320⟩,⟨⟨Z718,(R Z4866 u100 100),Z718,Z718⟩,⟨(R (R Z1759 u100 100) u102 102),Z5828,(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨Z2753,(R Z7255 u82 82),Z2753,Z2753⟩,Z3617⟩⟩,⟨⟨⟨Z158,Z3982,Z158,Z158⟩,⟨Z1046,(R (R Z5129 u38 38) u102 102),Z1046,Z1046⟩,⟨(R u122 (R u108 Z2165 108) 122),Z6302,(R u122 (R u108 Z2165 108) 122),(R u122 (R u108 Z2165 108) 122)⟩,⟨(R u127 Z3050 127),Z7770,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u79 Z344 79),Z4232,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u26 Z1300 26),Z5309,(R u26 Z1300 26),(R u26 Z1300 26)⟩,⟨Z2380,Z6667,Z2380,Z2380⟩,(R u122 Z3222 122)⟩,⟨⟨(R Z587 u44 44),Z4624,(R Z587 u44 44),(R Z587 u44 44)⟩,⟨(R u32 (R u26 Z1501 26) 32),(R (R Z5679 u38 38) u102 102),(R u32 (R u26 Z1501 26) 32),(R u32 (R u26 Z1501 26) 32)⟩,⟨(R u49 Z2595 49),Z6978,(R u49 Z2595 49),(R u49 Z2595 49)⟩,Z3395⟩,⟨⟨(R (R u15 Z741 15) u31 31),(R Z4914 u76 76),(R (R u15 Z741 15) u31 31),(R (R u15 Z741 15) u31 31)⟩,⟨(R Z1815 u100 100),Z5995,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R Z2800 u102 102),(R (R Z7401 u24 24) u88 88),(R Z2800 u102 102),(R Z2800 u102 102)⟩,Z3666⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3759,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u15 Z762 15),(R Z4951 u76 76),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R Z2001 u40 40),(R Z6104 u82 82),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨Z2859,(R (R Z7508 u24 24) u88 88),Z2859,Z2859⟩⟩,⟨⟨(R u65 Z221 65),(R Z4058 u76 76),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1086,Z5196,Z1086,Z1086⟩,⟨(R u108 Z2225 108),(R (R Z6391 u24 24) u88 88),(R u108 Z2225 108),(R u108 Z2225 108)⟩,(R u122 Z3108 122)⟩,⟨⟨Z406,(R (R Z4336 u38 38) u102 102),Z406,Z406⟩,⟨Z1394,(R Z5381 u100 100),Z1394,Z1394⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6755 u82 82),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,(R u127 Z3255 127)⟩,⟨⟨Z671,Z4714,Z671,Z671⟩,⟨Z1546,(R Z5788 u100 100),Z1546,Z1546⟩,⟨Z2671,Z7131,Z2671,Z2671⟩,Z3496⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3827,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u113 (R u65 Z857 65) 113),(R (R (R Z5022 u38 38) u76 76) u102 102),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u104 (R (R Z2079 u100 100) u102 102) 104),Z6147,(R u104 (R (R Z2079 u100 100) u102 102) 104),(R u104 (R (R Z2079 u100 100) u102 102) 104)⟩,⟨(R u122 (R u113 Z2940 113) 122),(R (R Z7535 u24 24) u88 88),(R u122 (R u113 Z2940 113) 122),(R u122 (R u113 Z2940 113) 122)⟩⟩,⟨⟨(R Z272 u38 38),(R Z4112 u76 76),(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R (R Z1128 u82 82) u88 88),(R (R Z5238 u38 38) u102 102),(R (R Z1128 u82 82) u88 88),(R (R Z1128 u82 82) u88 88)⟩,⟨Z2304,Z6458,Z2304,Z2304⟩,(R u127 Z3152 127)⟩,⟨⟨Z463,(R (R Z4480 u38 38) u102 102),Z463,Z463⟩,⟨Z1429,Z5413,Z1429,Z1429⟩,⟨(R u113 Z2526 113),Z6819,(R u113 Z2526 113),(R u113 Z2526 113)⟩,(R u63 Z3272 63)⟩,⟨⟨Z706,Z4784,Z706,Z706⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5807 u38 38) u102 102),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2707 49),(R (R (R Z7207 u24 24) u82 82) u88 88),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3572⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3875,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z990,(R (R Z5064 u38 38) u102 102),Z990,Z990⟩,⟨Z2130,(R Z6211 u82 82),Z2130,Z2130⟩,⟨(R u122 Z3012 122),Z7641,(R u122 Z3012 122),(R u122 Z3012 122)⟩⟩,⟨⟨(R u15 Z302 15),Z4194,(R u15 Z302 15),(R u15 Z302 15)⟩,⟨Z1273,(R (R Z5277 u38 38) u102 102),Z1273,Z1273⟩,⟨Z2355,Z6571,Z2355,Z2355⟩,(R u122 Z3208 122)⟩,⟨⟨Z512,(R (R Z4590 u38 38) u102 102),Z512,Z512⟩,⟨Z1482,Z5492,Z1482,Z1482⟩,⟨(R u49 Z2544 49),(R (R Z6932 u24 24) u88 88),(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3328⟩,⟨⟨Z722,(R (R Z4870 u38 38) u102 102),Z722,Z722⟩,⟨Z1765,Z5853,Z1765,Z1765⟩,⟨Z2775,(R (R (R Z7308 u24 24) u83 83) u88 88),Z2775,Z2775⟩,Z3632⟩⟩,⟨⟨⟨Z164,Z4002,Z164,Z164⟩,⟨Z1052,(R (R (R Z5148 u38 38) u100 100) u102 102),Z1052,Z1052⟩,⟨(R u122 (R u108 Z2174 108) 122),(R (R Z6354 u24 24) u88 88),(R u122 (R u108 Z2174 108) 122),(R u122 (R u108 Z2174 108) 122)⟩,(R u127 Z3061 127)⟩,⟨⟨Z354,Z4242,Z354,Z354⟩,⟨Z1341,Z5323,Z1341,Z1341⟩,⟨Z2387,Z6703,Z2387,Z2387⟩,(R u63 Z3234 63)⟩,⟨⟨(R Z591 u44 44),Z4640,(R Z591 u44 44),(R Z591 u44 44)⟩,⟨(R u26 Z1505 26),(R (R (R Z5754 u38 38) u100 100) u102 102),(R u26 Z1505 26),(R u26 Z1505 26)⟩,⟨(R u49 Z2610 49),(R Z7051 u82 82),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3432⟩,⟨⟨(R u79 Z745 79),(R (R Z4927 u76 76) u100 100),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1828,Z6019,Z1828,Z1828⟩,⟨(R Z2804 u102 102),(R (R Z7407 u24 24) u88 88),(R Z2804 u102 102),(R Z2804 u102 102)⟩,Z3684⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3763,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u32 (R u15 Z766 15) 32),(R (R Z4981 u76 76) u100 100),(R u32 (R u15 Z766 15) 32),(R u32 (R u15 Z766 15) 32)⟩,⟨(R u104 Z2006 104),(R (R Z6115 u24 24) u88 88),(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R (R Z2884 u24 24) u40 40),(R (R Z7513 u24 24) u88 88),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z4084 u76 76) u100 100),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1096,Z5201,Z1096,Z1096⟩,⟨(R u108 Z2271 108),Z6408,(R u108 Z2271 108),(R u108 Z2271 108)⟩,(R u122 (R u108 Z3113 108) 122)⟩,⟨⟨(R u1 Z426 1),Z4424,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u32 Z1399 32),(R (R Z5385 u38 38) u102 102),(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨(R u108 (R u104 Z2491 104) 108),(R Z6767 u83 83),(R u108 (R u104 Z2491 104) 108),(R u108 (R u104 Z2491 104) 108)⟩,(R u127 Z3259 127)⟩,⟨⟨Z688,Z4724,Z688,Z688⟩,⟨(R Z1550 u96 96),(R (R Z5792 u38 38) u102 102),(R Z1550 u96 96),(R Z1550 u96 96)⟩,⟨Z2684,Z7146,Z2684,Z2684⟩,Z3510⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3831,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z940,(R (R (R Z5026 u38 38) u76 76) u102 102),Z940,Z940⟩,⟨Z2084,Z6159,Z2084,Z2084⟩,⟨(R u113 Z2952 113),(R (R Z7543 u24 24) u88 88),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z281,Z4140,Z281,Z281⟩,⟨(R (R Z1150 u24 24) u31 31),(R (R Z5249 u38 38) u102 102),(R (R Z1150 u24 24) u31 31),(R (R Z1150 u24 24) u31 31)⟩,⟨Z2331,Z6463,Z2331,Z2331⟩,(R u127 Z3163 127)⟩,⟨⟨Z474,Z4506,Z474,Z474⟩,⟨(R (R Z1444 u76 76) u90 90),(R (R (R Z5464 u38 38) u100 100) u102 102),(R (R Z1444 u76 76) u90 90),(R (R Z1444 u76 76) u90 90)⟩,⟨(R u113 Z2530 113),Z6829,(R u113 Z2530 113),(R u113 Z2530 113)⟩,(R u127 Z3292 127)⟩,⟨⟨Z710,Z4795,Z710,Z710⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5812 u38 38) u102 102),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2732 113),(R (R (R Z7213 u24 24) u82 82) u88 88),(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3591⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3881,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R (R (R Z1018 u82 82) u83 83) u88 88),Z5075,(R (R (R Z1018 u82 82) u83 83) u88 88),(R (R (R Z1018 u82 82) u83 83) u88 88)⟩,⟨Z2135,(R Z6228 u82 82),Z2135,Z2135⟩,⟨(R u122 (R Z3016 u90 90) 122),Z7649,(R u122 (R Z3016 u90 90) 122),(R u122 (R Z3016 u90 90) 122)⟩⟩,⟨⟨(R u15 Z320 15),(R Z4214 u100 100),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R Z1286 u90 90),(R (R Z5281 u38 38) u102 102),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2364,Z6595,Z2364,Z2364⟩,Z3212⟩,⟨⟨(R u79 Z550 79),(R (R Z4602 u38 38) u102 102),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1492,(R (R Z5621 u38 38) u102 102),Z1492,Z1492⟩,⟨(R u49 Z2551 49),(R (R Z6948 u24 24) u88 88),(R u49 Z2551 49),(R u49 Z2551 49)⟩,Z3372⟩,⟨⟨(R u15 Z728 15),(R (R Z4875 u38 38) u102 102),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1789,Z5959,Z1789,Z1789⟩,⟨(R Z2779 u38 38),(R Z7332 u83 83),(R Z2779 u38 38),(R Z2779 u38 38)⟩,Z3639⟩⟩,⟨⟨⟨(R Z188 u76 76),Z4024,(R Z188 u76 76),(R Z188 u76 76)⟩,⟨Z1059,(R (R Z5158 u38 38) u102 102),Z1059,Z1059⟩,⟨(R u122 (R u108 Z2178 108) 122),(R (R Z6362 u24 24) u88 88),(R u122 (R u108 Z2178 108) 122),(R u122 (R u108 Z2178 108) 122)⟩,Z3071⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z4266,(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨Z1361,(R (R Z5343 u38 38) u102 102),Z1361,Z1361⟩,⟨(R Z2396 u102 102),Z6728,(R Z2396 u102 102),(R Z2396 u102 102)⟩,(R u63 Z3239 63)⟩,⟨⟨(R u15 Z630 15),Z4676,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1510,(R (R (R Z5758 u38 38) u100 100) u102 102),Z1510,Z1510⟩,⟨(R u113 Z2632 113),(R (R Z7084 u24 24) u88 88),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3437⟩,⟨⟨(R u79 Z749 79),(R Z4932 u76 76),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R Z1893 u38 38),(R Z6034 u82 82),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u63 Z2815 63),Z7432,(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3701⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3794,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u79 Z788 79),(R Z4990 u76 76),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u104 Z2013 104),Z6122,(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨Z2896,(R (R Z7519 u24 24) u88 88),Z2896,Z2896⟩⟩,⟨⟨(R u65 Z239 65),(R (R (R Z4088 u38 38) u76 76) u102 102),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1111,Z5207,Z1111,Z1111⟩,⟨(R u108 (R (R Z2290 u76 76) u100 100) 108),Z6420,(R u108 (R (R Z2290 u76 76) u100 100) 108),(R u108 (R (R Z2290 u76 76) u100 100) 108)⟩,(R u108 Z3117 108)⟩,⟨⟨(R u65 Z441 65),Z4450,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u32 (R u26 Z1405 26) 32),(R (R Z5389 u38 38) u102 102),(R u32 (R u26 Z1405 26) 32),(R u32 (R u26 Z1405 26) 32)⟩,⟨(R u49 Z2509 49),(R (R Z6793 u24 24) u88 88),(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3264⟩,⟨⟨Z692,(R (R (R Z4742 u38 38) u76 76) u102 102),Z692,Z692⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5798 u38 38) u102 102),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R Z2694 u100 100),(R (R (R Z7188 u24 24) u82 82) u88 88),(R Z2694 u100 100),(R Z2694 u100 100)⟩,Z3528⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3860,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z973,(R Z5035 u76 76),Z973,Z973⟩,⟨Z2108,(R (R Z6170 u82 82) u83 83),Z2108,Z2108⟩,⟨(R u113 Z2958 113),(R (R Z7561 u24 24) u88 88),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z290,(R (R Z4156 u38 38) u102 102),Z290,Z290⟩,⟨(R (R Z1176 u83 83) u88 88),(R Z5269 u100 100),(R (R Z1176 u83 83) u88 88),(R (R Z1176 u83 83) u88 88)⟩,⟨Z2343,Z6499,Z2343,Z2343⟩,Z3175⟩,⟨⟨Z492,(R Z4562 u100 100),Z492,Z492⟩,⟨Z1464,(R (R Z5474 u38 38) u102 102),Z1464,Z1464⟩,⟨(R u113 Z2534 113),Z6844,(R u113 Z2534 113),(R u113 Z2534 113)⟩,(R u127 Z3298 127)⟩,⟨⟨Z714,(R Z4861 u100 100),Z714,Z714⟩,⟨(R Z1734 u38 38),(R (R Z5816 u38 38) u102 102),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u113 Z2743 113),(R Z7236 u82 82),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3613⟩⟩,⟨⟨⟨(R Z139 u83 83),(R Z3974 u76 76),(R Z139 u83 83),(R Z139 u83 83)⟩,⟨(R (R Z1022 u82 82) u88 88),Z5081,(R (R Z1022 u82 82) u88 88),(R (R Z1022 u82 82) u88 88)⟩,⟨Z2145,(R Z6283 u83 83),Z2145,Z2145⟩,⟨(R u63 Z3025 63),Z7694,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u79 Z335 79),(R (R Z4219 u38 38) u102 102),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R u26 Z1293 26),Z5285,(R u26 Z1293 26),(R u26 Z1293 26)⟩,⟨(R Z2372 u38 38),Z6623,(R Z2372 u38 38),(R Z2372 u38 38)⟩,Z3217⟩,⟨⟨(R u79 Z557 79),(R (R Z4610 u38 38) u102 102),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1496,(R (R (R Z5663 u38 38) u100 100) u102 102),Z1496,Z1496⟩,⟨(R u122 (R u113 Z2572 113) 122),(R (R Z6955 u24 24) u88 88),(R u122 (R u113 Z2572 113) 122),(R u122 (R u113 Z2572 113) 122)⟩,Z3380⟩,⟨⟨(R u15 Z734 15),Z4903,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1810,Z5979,Z1810,Z1810⟩,⟨Z2790,(R Z7359 u83 83),Z2790,Z2790⟩,Z3649⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u100 100),Z4034,(R (R Z192 u76 76) u100 100),(R (R Z192 u76 76) u100 100)⟩,⟨Z1074,(R (R Z5162 u38 38) u102 102),Z1074,Z1074⟩,⟨Z2209,(R (R Z6370 u24 24) u88 88),Z2209,Z2209⟩,(R Z3096 u44 44)⟩,⟨⟨Z380,Z4294,Z380,Z380⟩,⟨Z1371,(R (R Z5354 u38 38) u102 102),Z1371,Z1371⟩,⟨Z2401,Z6739,Z2401,Z2401⟩,(R u63 (R Z3247 u31 31) 63)⟩,⟨⟨(R u79 Z647 79),Z4692,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u32 Z1514 32),(R Z5768 u100 100),(R u32 Z1514 32),(R u32 Z1514 32)⟩,⟨Z2653,(R (R Z7089 u24 24) u88 88),Z2653,Z2653⟩,Z3458⟩,⟨⟨(R u79 Z753 79),(R Z4937 u76 76),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1912,(R (R Z6047 u24 24) u88 88),Z1912,Z1912⟩,⟨(R u127 Z2840 127),(R (R Z7491 u24 24) u88 88),(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3721⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28005 ok28005)
