import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H3_R1_H3_R1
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
private def s29487 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3309923) (lf 8707773027779420438578) (lf 57349)) (node (lf 8486322021408760414342) (lf 774711498374479912) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 42336231399437) (lf 115461539381256) (lf 42336231399437) (lf 42336231399437)) (node (lf 7718199347) (lf 111057654333448) (lf 7718199347) (lf 7718199347))) (node (node (lf 11476885643) (lf 774711499381112872) (lf 945864779305205830) (lf 11476885643)) (node (lf 855780147877691534) (lf 94563100688428) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 64327403610195) (lf 1004418176765280294) (lf 64327403610195) (lf 64327403610195)) (node (lf 8255135803) (lf 891789699013197836) (lf 8255135803) (lf 8255135803))) (node (node (lf 46732801187861) (lf 123159128334414) (lf 46732801187861) (lf 46732801187861)) (node (lf 66524816023593) (lf 963870381587218484) (lf 66524816023593) (lf 66524816023593)) (node (lf 1827031) (lf 882808887433527356) (lf 1827031) (lf 1827031)) (node (lf 3162371) (lf 1098959680724205588) (lf 3162371) (lf 3162371))) (node (node (lf 10805813389) (lf 123159530078224) (lf 10805813389) (lf 10805813389)) (node (lf 11806492703664705568800) (lf 9150539929242110165056) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 16040960235) (lf 747674506507681800) (lf 16040960235) (lf 16040960235)) (node (lf 3375425) (lf 107764756545596) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1335435) (lf 3506545) (lf 8707709980683172020280) (lf 1335435)) (node (lf 12349415590) (lf 819747494782468136) (lf 12349415590) (lf 12349415590)) (node (lf 131405666967751) (lf 765688908842614796) (lf 131405666967751) (lf 131405666967751)) (node (lf 13724918087124272316500) (lf 7231790286609372577804) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 95118293049483) (lf 981879287706239020) (lf 114356189331536) (lf 95118293049483)) (node (lf 1089973376418857106) (lf 7822257251347178405932) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 16443416773) (lf 1099000916034355242) (lf 16443416773) (lf 16443416773)) (node (lf 2056381) (lf 1098955282677694476) (lf 2056381) (lf 2056381))) (node (node (lf 5838921751) (lf 774711497837576208) (lf 5838921751) (lf 5838921751)) (node (lf 94902964506261946789871642) (lf 1116998268757737524) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 1876131) (lf 1062957271447494724) (lf 1876131) (lf 1876131)) (node (lf 3326221) (lf 846767996390572070) (lf 3326221) (lf 3326221))) (node (node (lf 86441664369572614215221262) (lf 8855193845887406506012) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1613893) (lf 123159664312396) (lf 1613893) (lf 1613893)) (node (lf 110016382146554406048989228) (lf 81370839941128) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (node (lf 3260743) (lf 111063962566726) (lf 3260743) (lf 3260743)))) (node (node (node (lf 13221666949) (lf 3416479) (lf 9003074058645175894072) (lf 13221666949)) (node (lf 8633913990596238000266) (lf 7600923341861002149928) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 1513271052884099148) (lf 1062926485121916940) (lf 1513271052884099148) (lf 1513271052884099148)) (node (lf 8121147447) (lf 108861046964236) (lf 8121147447) (lf 8121147447))) (node (node (lf 11745222791) (lf 15033720884) (lf 11745222791) (lf 11745222791)) (node (lf 64325524299797) (lf 9150512896649229615148) (lf 64325524299797) (lf 64325524299797)) (node (lf 9076798001593970114710) (lf 14966997074) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1007727) (lf 115458653700116) (lf 1007727) (lf 1007727))) (node (node (lf 12349341846) (lf 954857684640038928) (lf 12349341846) (lf 12349341846)) (node (lf 35738222026797) (lf 1117012562409111604) (lf 35738222026797) (lf 35738222026797)) (node (lf 893029) (lf 1099000917913403462) (lf 893029) (lf 893029)) (node (lf 3359007) (lf 11409358890) (lf 3359007) (lf 3359007))) (node (node (lf 2214830097) (lf 864776894657495068) (lf 2214830097) (lf 2214830097)) (node (lf 14430101703) (lf 8855401042256591503444) (lf 14430101703) (lf 14430101703)) (node (lf 7584210991) (lf 12616957960) (lf 7584210991) (lf 7584210991)) (node (lf 3539279) (lf 129756331606096) (lf 3539279) (lf 3539279)))) (node (node (node (lf 9740061023700435124228) (lf 119857706909712) (lf 103361073053756) (lf 9740061023700435124228)) (node (lf 130304812884109) (lf 8855392010868080934952) (lf 130304812884109) (lf 130304812884109)) (node (lf 102158438020455122562727954) (lf 81370236518420) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 66528305946681) (lf 8707691942095406694412) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 5570453523) (lf 105558217089088) (lf 5570453523) (lf 5570453523)) (node (lf 135801968320663) (lf 7822239238048180518958) (lf 135801968320663) (lf 135801968320663)) (node (lf 120410684874907) (lf 891817741525762098) (lf 120410684874907) (lf 120410684874907)) (node (lf 1958111) (lf 846758099712180244) (lf 1958111) (lf 1958111))) (node (node (lf 14698373275) (lf 15032811536) (lf 14698373275) (lf 14698373275)) (node (lf 12953559197) (lf 1008911882130030650) (lf 12953559197) (lf 12953559197)) (node (lf 15503777959) (lf 115461539561554) (lf 15503777959) (lf 15503777959)) (node (lf 3309867) (lf 114361155321906) (lf 3309867) (lf 3309867))) (node (node (lf 1315106070263562244) (lf 927827290380402716) (lf 1315106070263562244) (lf 1315106070263562244)) (node (lf 99739700883462732043010058) (lf 122606686879752) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 13577380161132323209296) (lf 1062947375842476040) (lf 13577380161132323209296) (lf 13577380161132323209296)) (node (lf 3408215) (lf 7453331380370105925682) (lf 3408215) (lf 3408215))))) (node (node (node (node (lf 155655) (lf 3260777) (lf 936846586007912498) (lf 155655)) (node (lf 2751782921) (lf 774711499985092648) (lf 2751782921) (lf 2751782921)) (node (lf 59928820162573) (lf 6376062984) (lf 59928820162573) (lf 59928820162573)) (node (lf 16443662515) (lf 1062963868517138440) (lf 16443662515) (lf 16443662515))) (node (node (lf 1155085) (lf 92369916100648) (lf 1062958370959196230) (lf 1155085)) (node (lf 8781505959233624260750) (lf 981879282806980652) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 64327135158293) (lf 1099000915765919782) (lf 64327135158293) (lf 64327135158293)) (node (lf 2056411) (lf 909804096448970764) (lf 2056411) (lf 2056411))) (node (node (lf 10182981059645083369476) (lf 1080981569252753494) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 136901614297257) (lf 954865381221548084) (lf 136901614297257) (lf 136901614297257)) (node (lf 1153045214564843680) (lf 122608163684412) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3260675) (lf 101166210285606) (lf 3260675) (lf 3260675))) (node (node (lf 12684861589) (lf 123159664312336) (lf 12684861589) (lf 12684861589)) (node (lf 1153027620231151800) (lf 954876376337989708) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 16040943819) (lf 891789696731021320) (lf 16040943819) (lf 16040943819)) (node (lf 3506497) (lf 115461338054716) (lf 3506497) (lf 3506497)))) (node (node (node (lf 872488965) (lf 3277173) (lf 882806687940509752) (lf 872488965)) (node (lf 58827026571307) (lf 954855485616848936) (lf 58827026571307) (lf 58827026571307)) (node (lf 113813078204559) (lf 846753702135431180) (lf 113813078204559) (lf 113813078204559)) (node (lf 13724904574675183108148) (lf 9002677717688710758412) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 94567463469188) (lf 819750800632234030) (lf 115455700959314) (lf 94567463469188)) (node (lf 64325524299827) (lf 8855301941074556616748) (lf 64325524299827) (lf 64325524299827)) (node (lf 1098995421161226388) (lf 12617244732) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 2105581) (lf 7748380189865518874644) (lf 2105581) (lf 2105581))) (node (node (lf 1761431) (lf 927833887449874448) (lf 1761431) (lf 1761431)) (node (lf 103916399648923) (lf 15033008180) (lf 103916399648923) (lf 103916399648923)) (node (lf 1990891) (lf 945864786217418822) (lf 1990891) (lf 1990891)) (node (lf 3490065) (lf 936839988938145830) (lf 3490065) (lf 3490065))) (node (node (lf 1564833) (lf 7084324429206577840156) (lf 1564833) (lf 1564833)) (node (lf 97926681115943859833552900) (lf 1117024657037197388) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16175177963) (lf 828753594659684360) (lf 16175177963) (lf 16175177963)) (node (lf 3195211) (lf 13288407110) (lf 3195211) (lf 3195211)))) (node (node (node (lf 2617319431) (lf 3473791) (lf 882808888037507132) (lf 2617319431)) (node (lf 3020251149) (lf 8855301938875533361192) (lf 3020251149) (lf 3020251149)) (node (lf 132506252353743) (lf 9932890132) (lf 132506252353743) (lf 132506252353743)) (node (lf 16712130775) (lf 9395961868) (lf 16712130775) (lf 16712130775))) (node (node (lf 9346855575561) (lf 100066497495094) (lf 9346855575561) (lf 9346855575561)) (node (lf 31339772796967) (lf 9150539918246993887276) (lf 31339772796967) (lf 31339772796967)) (node (lf 189124053770326) (lf 1564776) (lf 189124053770326) (lf 189124053770326)) (node (lf 2105595) (lf 134150351650836) (lf 2105595) (lf 2105595))) (node (node (lf 3959660571) (lf 1080958476085461008) (lf 3959660571) (lf 3959660571)) (node (lf 33539064438813) (lf 864791189114060854) (lf 33539064438813) (lf 33539064438813)) (node (lf 16443613413) (lf 111057050468426) (lf 16443613413) (lf 16443613413)) (node (lf 3522847) (lf 7674692304856976687146) (lf 3522847) (lf 3522847))) (node (node (lf 12953329821) (lf 963856087936040988) (lf 12953329821) (lf 12953329821)) (node (lf 127008023109831) (lf 9150666041026793046100) (lf 127008023109831) (lf 127008023109831)) (node (lf 16175194319) (lf 13959299080) (lf 16175194319) (lf 16175194319)) (node (lf 3260753) (lf 129756465823826) (lf 3260753) (lf 3260753)))) (node (node (node (lf 1138699) (lf 783715955829489692) (lf 1098981670956892220) (lf 1138699)) (node (lf 1062952877763674252) (lf 9150548923247225389096) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 133605361361107) (lf 1062930883168428052) (lf 133605361361107) (lf 133605361361107)) (node (lf 113643749955258445145505848) (lf 846753701665669132) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 12013707411) (lf 123158188548160) (lf 12013707411) (lf 12013707411)) (node (lf 9076653869361651826838) (lf 954858784151928878) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1794261) (lf 97862910935090) (lf 1794261) (lf 1794261)) (node (lf 8658034753) (lf 882786896731209748) (lf 8658034753) (lf 8658034753))) (node (node (lf 85835946946058649289785356) (lf 123158187737104) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 516155) (lf 8855392020763685584954) (lf 516155) (lf 516155)) (node (lf 66528037642341) (lf 1098993770618060882) (lf 66528037642341) (lf 66528037642341)) (node (lf 3506479) (lf 129754318340146) (lf 3506479) (lf 3506479))) (node (node (lf 30239724199943) (lf 1080949679992700956) (lf 30239724199943) (lf 30239724199943)) (node (lf 129207314800843) (lf 778248) (lf 129207314800843) (lf 129207314800843)) (node (lf 1153054011731837136) (lf 101162049536008) (lf 1153054011731837136) (lf 1153054011731837136)) (node (lf 3211609) (lf 9002857882564526833714) (lf 3211609) (lf 3211609))))) (node (node (node (node (lf 1138821) (lf 3195245) (lf 9002956961756329164850) (lf 1138821)) (node (lf 57727112241161) (lf 1008900885805629480) (lf 57727112241161) (lf 57727112241161)) (node (lf 1695823) (lf 6980100104) (lf 1695823) (lf 1695823)) (node (lf 16846315699) (lf 6980042760) (lf 16846315699) (lf 16846315699))) (node (node (lf 15944059559941) (lf 783720904101576748) (lf 8707800062571324244042) (lf 15944059559941)) (node (lf 63225878437907) (lf 7084369473998944649260) (lf 63225878437907) (lf 63225878437907)) (node (lf 64327135043605) (lf 860285396771553322) (lf 64327135043605) (lf 64327135043605)) (node (lf 16846250203) (lf 7748569336651822268428) (lf 16846250203) (lf 16846250203))) (node (node (lf 14295408787) (lf 1117024659922944112) (lf 14295408787) (lf 14295408787)) (node (lf 16711688377) (lf 1116994970222805044) (lf 16711688377) (lf 16711688377)) (node (lf 876647) (lf 891820484734795844) (lf 876647) (lf 876647)) (node (lf 3326211) (lf 114360350015526) (lf 3326211) (lf 3326211))) (node (node (lf 270359) (lf 1117024657037197328) (lf 270359) (lf 270359)) (node (lf 565315) (lf 1080977167783411788) (lf 565315) (lf 565315)) (node (lf 15772246187) (lf 76972793364488) (lf 15772246187) (lf 15772246187)) (node (lf 3195205) (lf 134153036005436) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1409392645) (lf 3424633) (lf 8707773031077955321912) (lf 1409392645)) (node (lf 102816082665643) (lf 7084369471799921393704) (lf 102816082665643) (lf 102816082665643)) (node (lf 8781650092566125297806) (lf 1004411577950584844) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16443662549) (lf 6936741460621285212172) (lf 16443662549) (lf 16443662549))) (node (node (lf 1171471) (lf 954858789453594670) (lf 134148204068952) (lf 1171471)) (node (lf 4094107701) (lf 963864884029259820) (lf 4094107701) (lf 4094107701)) (node (lf 103367511432038939215052822) (lf 14966882372) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16443613373) (lf 765693307493105684) (lf 16443613373) (lf 16443613373))) (node (node (lf 14429642887) (lf 1080956277062172688) (lf 14429642887) (lf 14429642887)) (node (lf 102816351084699) (lf 123159127375924) (lf 102816351084699) (lf 102816351084699)) (node (lf 8929278100447367282850) (lf 108858027212870) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3277077) (lf 97867943788586) (lf 3277077) (lf 3277077))) (node (node (lf 1564827) (lf 8043555121041219354652) (lf 1564827) (lf 1564827)) (node (lf 1026937276495052932) (lf 8043744299713359953998) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 132507057823917) (lf 1062940778772611080) (lf 132507057823917) (lf 132507057823917)) (node (lf 3375437) (lf 115462277578826) (lf 3375437) (lf 3375437)))) (node (node (node (lf 13355835527) (lf 94568939094032) (lf 909830485801779260) (lf 13355835527)) (node (lf 59926403964941) (lf 981877083783921704) (lf 59926403964941) (lf 59926403964941)) (node (lf 50033618231379) (lf 1004400583371014164) (lf 50033618231379) (lf 50033618231379)) (node (lf 16577781975) (lf 6936777489418304241676) (lf 16577781975) (lf 16577781975))) (node (node (lf 10035389081661512728588) (lf 1080963977066709046) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 93696104730989123407855638) (lf 8855419034664868462636) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 12765696389844703002650) (lf 15838576735) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 2105535) (lf 7674647256766074994708) (lf 2105535) (lf 2105535))) (node (node (lf 10537361555) (lf 123156979630096) (lf 10537361555) (lf 10537361555)) (node (lf 33538661785629) (lf 927841584031563830) (lf 33538661785629) (lf 33538661785629)) (node (lf 1892455) (lf 1062960569982378058) (lf 1892455) (lf 1892455)) (node (lf 3260709) (lf 936842187961401386) (lf 3260709) (lf 3260709))) (node (node (lf 15101075617) (lf 819740899189112860) (lf 15101075617) (lf 15101075617)) (node (lf 13960265924) (lf 9150666042126304673878) (lf 13960265924) (lf 13960265924)) (node (lf 16040911055) (lf 15838576648) (lf 16040911055) (lf 16040911055)) (node (lf 3227987) (lf 16375513176) (lf 3227987) (lf 3227987)))) (node (node (node (lf 2885902347) (lf 89620667269148) (lf 9002920942854914785348) (lf 2885902347)) (node (lf 25841409253391) (lf 1080987067146436648) (lf 25841409253391) (lf 25841409253391)) (node (lf 133605361344659) (lf 12819152934) (lf 133605361344659) (lf 133605361344659)) (node (lf 1153058410315284664) (lf 7453367388276404027404) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 12013756563) (lf 116553870311491) (lf 12013756563) (lf 12013756563)) (node (lf 31339772813353) (lf 8043735274921919152174) (lf 31339772813353) (lf 31339772813353)) (node (lf 1745053) (lf 1062947375842844722) (lf 1745053) (lf 1745053)) (node (lf 2105569) (lf 891794095985967124) (lf 2105569) (lf 2105569))) (node (node (lf 10478020865789331144716) (lf 131948912148496) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 1564859) (lf 963875879145537600) (lf 1564859) (lf 1564859)) (node (lf 13282196222757368004648) (lf 129749620613208) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3424565) (lf 108863999754296) (lf 3424565) (lf 3424565))) (node (node (lf 100617059377319) (lf 1008919576698273820) (lf 100617059377319) (lf 100617059377319)) (node (lf 981897982089117834) (lf 103360468844552) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 140753663541456) (lf 909834881834975240) (lf 140753663541456) (lf 140753663541456)) (node (lf 3359067) (lf 891810588660383794) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 1138823) (lf 3375473) (lf 7231970454783723536440) (lf 1138823)) (node (lf 57728185999369) (lf 783718699239850024) (lf 57728185999369) (lf 57728185999369)) (node (lf 100949364644900102929432590) (lf 134153237331976) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 66528306159701) (lf 134148204068872) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 42334217707533) (lf 864785697394393132) (lf 1098989367538155594) (lf 42334217707533)) (node (lf 133603213631667) (lf 8855256905078282829868) (lf 133603213631667) (lf 133603213631667)) (node (lf 14295916693) (lf 1062954526829281322) (lf 14295916693) (lf 14295916693)) (node (lf 2056437) (lf 9002947933666353479692) (lf 2056437) (lf 2056437))) (node (node (lf 954848892909928580) (lf 85767007469584) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 33539064487979) (lf 963875879145439284) (lf 33539064487979) (lf 33539064487979)) (node (lf 13060808272824844976194) (lf 945863680263340100) (lf 13060808272824844976194) (lf 13060808272824844976194)) (node (lf 3293449) (lf 134151559610406) (lf 3293449) (lf 3293449))) (node (node (lf 221199) (lf 756690504405811228) (lf 221199) (lf 221199)) (node (lf 1614019) (lf 123159530078284) (lf 1614019) (lf 1614019)) (node (lf 62129722662989) (lf 801722100888010760) (lf 62129722662989) (lf 62129722662989)) (node (lf 3342661) (lf 13154058308) (lf 3342661) (lf 3342661)))) (node (node (node (lf 4630683653) (lf 3539321) (lf 945857083797553208) (lf 4630683653)) (node (lf 129205167038635) (lf 7822257249148155150376) (lf 129205167038635) (lf 129205167038635)) (node (lf 62127843434573) (lf 945832893937762316) (lf 62127843434573) (lf 62127843434573)) (node (lf 16443547861) (lf 97865930522636) (lf 16443547861) (lf 16443547861))) (node (node (lf 5301739535) (lf 1116988376039227438) (lf 5301739535) (lf 5301739535)) (node (lf 7852204085) (lf 1116987273641558060) (lf 7852204085) (lf 7852204085)) (node (lf 1108007568553951430) (lf 14966931530) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 1056891) (lf 107762072190996) (lf 1056891) (lf 1056891))) (node (node (lf 101165808402580) (lf 837764092583575568) (lf 101165808402580) (lf 101165808402580)) (node (lf 9224227824150619963546) (lf 123159530078260) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 7047258181) (lf 108858631249990) (lf 7047258181) (lf 7047258181)) (node (lf 3391773) (lf 108863060230186) (lf 3391773) (lf 3391773))) (node (node (lf 1826967) (lf 783712102170083356) (lf 1826967) (lf 1826967)) (node (lf 12027664488512300269574) (lf 1117015866715603022) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 1957999) (lf 93465468026888) (lf 1957999) (lf 1957999)) (node (lf 3408207) (lf 134153975529546) (lf 3408207) (lf 3408207)))) (node (node (node (lf 891803995751956615) (lf 105564055535632) (lf 9002947960054632546364) (lf 891803995751956615)) (node (lf 59927477723149) (lf 1008919577503580200) (lf 59927477723149) (lf 59927477723149)) (node (lf 63227757748243) (lf 909808494965243924) (lf 63227757748243) (lf 63227757748243)) (node (lf 2039929) (lf 9002812825677532119052) (lf 2039929) (lf 2039929))) (node (node (lf 1543675923) (lf 963872585778118714) (lf 1543675923) (lf 1543675923)) (node (lf 135802102669491) (lf 927837185984856110) (lf 135802102669491) (lf 135802102669491)) (node (lf 14698569883) (lf 16376389748) (lf 14698569883) (lf 14698569883)) (node (lf 2056383) (lf 9002812830075578630164) (lf 2056383) (lf 2056383))) (node (node (lf 12550627475) (lf 113254932578320) (lf 12550627475) (lf 12550627475)) (node (lf 12685107373) (lf 9150539923744552026166) (lf 12685107373) (lf 12685107373)) (node (lf 16040911047) (lf 114356189388880) (lf 16040911047) (lf 16040911047)) (node (lf 3309863) (lf 103366038880306) (lf 3309863) (lf 3309863))) (node (node (lf 3557138473) (lf 8855274910680699322396) (lf 3557138473) (lf 3557138473)) (node (lf 1663051) (lf 76972189384712) (lf 1663051) (lf 1663051)) (node (lf 1974385) (lf 909824986230177800) (lf 1974385) (lf 1974385)) (node (lf 3375445) (lf 6936804531906789441586) (lf 3375445) (lf 3375445)))) (node (node (node (lf 11476770955) (lf 981874339434151964) (lf 1062957271447568452) (lf 11476770955)) (node (lf 96218744414351) (lf 1008901985585709100) (lf 96218744414351) (lf 96218744414351)) (node (lf 8929206032956583854226) (lf 882796792805621798) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 2056315) (lf 882782499758440460) (lf 2056315) (lf 2056315))) (node (node (lf 1220629) (lf 131948912148547) (lf 1220629) (lf 1220629)) (node (lf 66524279136297) (lf 1080987067549089838) (lf 66524279136297) (lf 66524279136297)) (node (lf 778327) (lf 882806688410271800) (lf 778327) (lf 778327)) (node (lf 17249018049) (lf 9002947938064399990804) (lf 17249018049) (lf 17249018049))) (node (node (lf 10537361549) (lf 981897974504865808) (lf 10537361549) (lf 10537361549)) (node (lf 11806208975238779568160) (lf 1116998268757835840) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 8255283307) (lf 134153237332072) (lf 8255283307) (lf 8255283307)) (node (lf 3391803) (lf 12348751928) (lf 3391803) (lf 3391803))) (node (node (lf 100617059360903) (lf 9150539909450900865052) (lf 100617059360903) (lf 100617059360903)) (node (lf 44535388921925) (lf 108864469516296) (lf 44535388921925) (lf 44535388921925)) (node (lf 8255348851) (lf 1062958370958917640) (lf 8255348851) (lf 8255348851)) (node (lf 3318163) (lf 7674755359649806499890) (lf 3318163) (lf 3318163)))))) (node (node (node (node (node (lf 90117) (lf 3342691) (lf 9002920932959310135346) (lf 90117)) (node (lf 8486322024707295297670) (lf 6715389554328785485864) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 59928551710733) (lf 115455096930312) (lf 59928551710733) (lf 59928551710733)) (node (lf 16577896691) (lf 1062960569982205960) (lf 16577896691) (lf 16577896691))) (node (node (lf 13624369291) (lf 783718705078321192) (lf 9002956972751445442630) (lf 13624369291)) (node (lf 1071961176664260774) (lf 927836086473228332) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 48933972369429) (lf 122606687289382) (lf 48933972369429) (lf 48933972369429)) (node (lf 13946292525157864652858) (lf 9002902897670079692812) (lf 13946292525157864652858) (lf 13946292525157864652858))) (node (node (lf 10182836931262867980292) (lf 1080977171206242382) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 106115288719529) (lf 123157516566580) (lf 106115288719529) (lf 106115288719529)) (node (lf 1827023) (lf 891816086688284732) (lf 1827023) (lf 1827023)) (node (lf 3187075) (lf 1098959680724336660) (lf 3187075) (lf 3187075))) (node (node (lf 12684894365) (lf 1080980466318344208) (lf 12684894365) (lf 12684894365)) (node (lf 106115557171361) (lf 1008923977160769600) (lf 106115557171361) (lf 106115557171361)) (node (lf 16846266603) (lf 9395339272) (lf 16846266603) (lf 16846266603)) (node (lf 3408193) (lf 108864268189756) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1335443) (lf 3539313) (lf 9002857885863061717048) (lf 1335443)) (node (lf 1507497) (lf 864783491727261736) (lf 1507497) (lf 1507497)) (node (lf 114912858267791) (lf 12818939916) (lf 114912858267791) (lf 114912858267791)) (node (lf 13724918087124272316468) (lf 7453151215494289850380) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 95118293049477) (lf 123156846370860) (lf 1062963868517204048) (lf 95118293049477)) (node (lf 8929061901273685835922) (lf 864785691555921964) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 14295802005) (lf 12819251250) (lf 14295802005) (lf 14295802005)) (node (lf 17248985325) (lf 1062926485121990668) (lf 17248985325) (lf 17248985325))) (node (node (lf 1237139) (lf 92362466721808) (lf 1237139) (lf 1237139)) (node (lf 94905178124558541550665754) (lf 113254932774964) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1925351) (lf 1098986074036666436) (lf 1925351) (lf 1925351)) (node (lf 3375377) (lf 9002893904764476096550) (lf 3375377) (lf 3375377))) (node (node (lf 1319067) (lf 9150341751067296202780) (lf 1319067) (lf 1319067)) (node (lf 11953940565911115702338) (lf 123159932780620) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 13429734148749316948012) (lf 1062930883167813640) (lf 13429734148749316948012) (lf 13429734148749316948012)) (node (lf 3293511) (lf 114362497499206) (lf 3293511) (lf 3293511)))) (node (node (node (lf 107762072780933) (lf 3359103) (lf 7453367414664683094076) (lf 107762072780933)) (node (lf 8633913991695749628042) (lf 7822284270745919422504) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1513254010252525584) (lf 1099000914021089292) (lf 1513254010252525584) (lf 1513254010252525584)) (node (lf 7986667575) (lf 111060070252556) (lf 7986667575) (lf 7986667575))) (node (node (lf 13892706439) (lf 15032934452) (lf 13892706439) (lf 13892706439)) (node (lf 7852171285) (lf 8043735273822407524396) (lf 7852171285) (lf 7852171285)) (node (lf 66526426882133) (lf 1564760) (lf 66526426882133) (lf 66526426882133)) (node (lf 974959) (lf 9932832788) (lf 974959) (lf 974959))) (node (node (lf 12349341844) (lf 963864884028997648) (lf 12349341844) (lf 12349341844)) (node (lf 35738222026781) (lf 131956428636212) (lf 35738222026781) (lf 35738222026781)) (node (lf 7852564549) (lf 936859779543466058) (lf 7852564549) (lf 7852564549)) (node (lf 3408159) (lf 129753781469226) (lf 3408159) (lf 3408159))) (node (node (lf 4362346525) (lf 85767007666204) (lf 4362346525) (lf 4362346525)) (node (lf 15503843527) (lf 1008926177526235220) (lf 15503843527) (lf 15503843527)) (node (lf 7449731119) (lf 13153894408) (lf 7449731119) (lf 7449731119)) (node (lf 3178833) (lf 134154378182736) (lf 3178833) (lf 3178833)))) (node (node (node (lf 1188972292462395396) (lf 15033720848) (lf 1062952873400926268) (lf 1188972292462395396)) (node (lf 103365704237196) (lf 9150539916047970631720) (lf 103365704237196) (lf 103365704237196)) (node (lf 102158438020456222074355730) (lf 122605479329812) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 66527500640313) (lf 7231970430594467725324) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 82814444134824463330082835) (lf 927847087293972544) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 7010591510958326464662) (lf 864786791067549742) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9224371956382669815962) (lf 1004411580500721714) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1958079) (lf 9002857866071852417044) (lf 1958079) (lf 1958079))) (node (node (lf 8043618171440365453450) (lf 136347495333904) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 12684992669) (lf 8855301948771138011194) (lf 12684992669) (lf 12684992669)) (node (lf 1108016365720617126) (lf 115455701016658) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3326251) (lf 115460666966066) (lf 3326251) (lf 3326251))) (node (node (lf 1315106070263595012) (lf 954848888547278876) (lf 1315106070263595012) (lf 1315106070263595012)) (node (lf 99740291179273090748661770) (lf 105014769303560) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 13577380161132188991568) (lf 1098976173398310920) (lf 13577380161132188991568) (lf 13577380161132188991568)) (node (lf 3424599) (lf 7674692309255023198258) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 155659) (lf 3309929) (lf 9002947954557074407474) (lf 155659)) (node (lf 7046766631) (lf 7600833269868454576168) (lf 7046766631) (lf 7046766631)) (node (lf 59928551661581) (lf 14965997576) (lf 59928551661581) (lf 59928551661581)) (node (lf 16577880275) (lf 115455700910088) (lf 16577880275) (lf 16577880275))) (node (node (lf 15944059559947) (lf 123156577935400) (lf 9003074066341757288518) (lf 15944059559947)) (node (lf 1466419) (lf 123156845461548) (lf 1466419) (lf 1466419)) (node (lf 64327403610181) (lf 12819185706) (lf 64327403610181) (lf 64327403610181)) (node (lf 2056379) (lf 909804097522712588) (lf 2056379) (lf 2056379))) (node (node (lf 83418980840616371454885892) (lf 123159933378650) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 16711622839) (lf 963872580610506804) (lf 16711622839) (lf 16711622839)) (node (lf 843877) (lf 103361073111100) (lf 843877) (lf 843877)) (node (lf 3285391) (lf 103365233573926) (lf 3285391) (lf 3285391))) (node (node (lf 12684861581) (lf 123159932780560) (lf 12684861581) (lf 12684861581)) (node (lf 9445602264933595545760) (lf 963883575726948428) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 16040943787) (lf 909804095508938760) (lf 16040943787) (lf 16040943787)) (node (lf 3522881) (lf 12617187388) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1409359877) (lf 3309941) (lf 8707746009480191049784) (lf 1409359877)) (node (lf 32438747488267) (lf 981877083783725096) (lf 32438747488267) (lf 32438747488267)) (node (lf 131405532684431) (lf 1004406080392364044) (lf 131405532684431) (lf 131405532684431)) (node (lf 13724918087123332661300) (lf 6936723446222775697420) (lf 13724918087123332661300) (lf 13724918087123332661300))) (node (node (lf 94568470126730) (lf 837765199141748782) (lf 1062964968028962898) (lf 94568470126730)) (node (lf 3557187605) (lf 9150449846254446313516) (lf 3557187605) (lf 3557187605)) (node (lf 1761367) (lf 14966816828) (lf 1761367) (lf 1761367)) (node (lf 17248919741) (lf 747678908983590932) (lf 17248919741) (lf 17248919741))) (node (node (lf 12282159251) (lf 954855485616750608) (lf 12282159251) (lf 12282159251)) (node (lf 138001394393267) (lf 131948912148532) (lf 138001394393267) (lf 138001394393267)) (node (lf 1925283) (lf 945864779774967878) (lf 1925283) (lf 1925283)) (node (lf 3522833) (lf 945847188192903206) (lf 3522833) (lf 3522833))) (node (node (lf 1826977) (lf 774704902915325980) (lf 1826977) (lf 1826977)) (node (lf 15369674949) (lf 8043735292514105196622) (lf 15369674949) (lf 15369674949)) (node (lf 132507057873069) (lf 846767993437601800) (lf 132507057873069) (lf 132507057873069)) (node (lf 3244363) (lf 129755660517446) (lf 3244363) (lf 3244363)))) (node (node (node (lf 4764803079) (lf 3506559) (lf 8707746011679214305340) (lf 4764803079)) (node (lf 7315234859) (lf 9150449844055423057960) (lf 7315234859) (lf 7315234859)) (node (lf 16175079633) (lf 14966489108) (lf 16175079633) (lf 16175079633)) (node (lf 16712130743) (lf 9396092940) (lf 16712130743) (lf 16712130743))) (node (node (lf 18143082815497) (lf 927841589735833654) (lf 18143082815497) (lf 18143082815497)) (node (lf 30239992635415) (lf 1008923975818592300) (lf 30239992635415) (lf 30239992635415)) (node (lf 1794139) (lf 852063) (lf 1794139) (lf 1794139)) (node (lf 2105591) (lf 6936777493816350752788) (lf 2105591) (lf 2105591))) (node (node (lf 6107144219) (lf 1116987273641295888) (lf 6107144219) (lf 6107144219)) (node (lf 35738221977645) (lf 7822284278442500816950) (lf 35738221977645) (lf 35738221977645)) (node (lf 15906676933) (lf 122609103208522) (lf 15906676933) (lf 15906676933)) (node (lf 3178789) (lf 846770195413827626) (lf 3178789) (lf 3178789))) (node (node (lf 15100813469) (lf 123155771719708) (lf 15100813469) (lf 15100813469)) (node (lf 8486466157489704943750) (lf 1008926177660452950) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16175194287) (lf 14093533192) (lf 16175194287) (lf 16175194287)) (node (lf 3293521) (lf 134154512400466) (lf 3293521) (lf 3293521)))) (node (node (node (lf 1812045835) (lf 89620667072540) (lf 7674755369545411149892) (lf 1812045835)) (node (lf 1062952877763674252) (lf 1008926174573445160) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 120410819158163) (lf 1062972117538930708) (lf 120410819158163) (lf 120410819158163)) (node (lf 136905775554745) (lf 846753702739410956) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 14161191059) (lf 1080969474624847936) (lf 14161191059) (lf 14161191059)) (node (lf 9076653868811560468630) (lf 123156979875886) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1794205) (lf 122607492595762) (lf 1794205) (lf 1794205)) (node (lf 8657969217) (lf 8707745989688981749780) (lf 8657969217) (lf 8657969217))) (node (node (lf 10477894764999764770828) (lf 113254932774928) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 516151) (lf 1008926175781404730) (lf 516151) (lf 516151)) (node (lf 66528037642281) (lf 1099000918718709842) (lf 66528037642281) (lf 66528037642281)) (node (lf 3522863) (lf 134152364916786) (lf 3522863) (lf 3522863))) (node (node (lf 10847144912193109426215) (lf 1116978477548535836) (lf 10847144912193109426215) (lf 10847144912193109426215)) (node (lf 120410416439435) (lf 1826824) (lf 120410416439435) (lf 120410416439435)) (node (lf 140753663541484) (lf 945859281344233480) (lf 140753663541484) (lf 140753663541484)) (node (lf 3277145) (lf 9002893911361545863218) (lf 3277145) (lf 3277145))))) (node (node (node (node (lf 1204357) (lf 3244397) (lf 97863514914866) (lf 1204357)) (node (lf 3825541129) (lf 8855211866882985787432) (lf 3825541129) (lf 3825541129)) (node (lf 61028197556295) (lf 129755190755336) (lf 61028197556295) (lf 61028197556295)) (node (lf 16309182643) (lf 129749620555784) (lf 16309182643) (lf 16309182643))) (node (node (lf 42332338626565) (lf 94568939159596) (lf 9002947967751213940810) (lf 42332338626565)) (node (lf 11289920813158069854226) (lf 819749695282135084) (lf 11289920813158069854226) (lf 11289920813158069854226)) (node (lf 12544308436063486623764) (lf 882798991828877354) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 16846250171) (lf 936825694213242892) (lf 16846250171) (lf 16846250171))) (node (node (lf 10537312389) (lf 756690501989793808) (lf 10537312389) (lf 10537312389)) (node (lf 16711622825) (lf 105558217064500) (lf 16711622825) (lf 16711622825)) (node (lf 942183) (lf 1004411581708681284) (lf 942183) (lf 942183)) (node (lf 3178761) (lf 11140792358) (lf 3178761) (lf 3178761))) (node (node (lf 270351) (lf 6346436651858344083484) (lf 270351) (lf 270351)) (node (lf 581699) (lf 1117005965339246668) (lf 581699) (lf 581699)) (node (lf 9224444023324234301610) (lf 1062926485121237000) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3227973) (lf 111063828348996) (lf 3227973) (lf 3227973)))) (node (node (node (lf 106501) (lf 3449251) (lf 936849884542795832) (lf 106501)) (node (lf 96218878664843) (lf 7822239234749645635624) (lf 96218878664843) (lf 96218878664843)) (node (lf 8781650092566125265038) (lf 909804095509356556) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16712114405) (lf 7674611223571009454092) (lf 16712114405) (lf 16712114405))) (node (node (lf 1140973579) (lf 123156980588590) (lf 1099008059235991640) (lf 1140973579)) (node (lf 33538930286613) (lf 981879282807177260) (lf 33538930286613) (lf 33538930286613)) (node (lf 103367511432038389123694614) (lf 13288333382) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 2007229) (lf 97866467393556) (lf 2007229) (lf 2007229))) (node (node (lf 14429905047) (lf 1116985074618007568) (lf 14429905047) (lf 14429905047)) (node (lf 138001260109979) (lf 1117005965339246644) (lf 138001260109979) (lf 138001260109979)) (node (lf 1876069) (lf 122608834773062) (lf 1876069) (lf 1876069)) (node (lf 3293461) (lf 101166478721066) (lf 3293461) (lf 3293461))) (node (node (lf 1826971) (lf 1008900885000323100) (lf 1826971) (lf 1826971)) (node (lf 1630279) (lf 1008923978100293710) (lf 1630279) (lf 1630279)) (node (lf 16175177901) (lf 1098969576328445960) (lf 16175177901) (lf 16175177901)) (node (lf 3490125) (lf 13556711498) (lf 3490125) (lf 3490125)))) (node (node (node (lf 11208417415) (lf 95668450738192) (lf 8707773033276978577468) (lf 11208417415)) (node (lf 4094009357) (lf 123156577222696) (lf 4094009357) (lf 4094009357)) (node (lf 63227757764691) (lf 1004406080929234964) (lf 63227757764691) (lf 63227757764691)) (node (lf 16577781943) (lf 7305712370893166362636) (lf 16577781943) (lf 16577781943))) (node (node (lf 10035389081661512728584) (lf 864793393975787578) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 93696104730989123407757334) (lf 1080987067414872108) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 12765696389844702937114) (lf 15839518828) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 2056439) (lf 7748434233061047418900) (lf 2056439) (lf 2056439))) (node (node (lf 10537361547) (lf 102258474123280) (lf 10537361547) (lf 10537361547)) (node (lf 11658630518499585720364) (lf 954863182198439990) (lf 11658630518499585720364) (lf 11658630518499585720364)) (node (lf 7047274567) (lf 1099000918181838922) (lf 7047274567) (lf 7047274567)) (node (lf 3309861) (lf 1062942977796276266) (lf 3309861) (lf 3309861))) (node (node (lf 1368227) (lf 7084387479601361141788) (lf 1368227) (lf 1368227)) (node (lf 1622212) (lf 1080987070501879898) (lf 1622212) (lf 1622212)) (node (lf 16040911023) (lf 16375513096) (lf 16040911023) (lf 16040911023)) (node (lf 3277139) (lf 15838576744) (lf 3277139) (lf 3277139)))) (node (node (node (lf 5033517067) (lf 927831143905607708) (lf 8707800059272789360708) (lf 5033517067)) (node (lf 61026049810471) (lf 1117015864165466152) (lf 61026049810471) (lf 61026049810471)) (node (lf 8929206034056162730178) (lf 14966636582) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 136905708437688) (lf 7674728317161321299980) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 14161240211) (lf 119857706909772) (lf 14161240211) (lf 14161240211)) (node (lf 66524279136309) (lf 1008922876441165870) (lf 66524279136309) (lf 66524279136309)) (node (lf 123159933780124) (lf 1062972119552196658) (lf 123159933780124) (lf 123159933780124)) (node (lf 2105537) (lf 9002902902068126203924) (lf 2105537) (lf 2105537))) (node (node (lf 10478020867438799912972) (lf 136347495530512) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 1564855) (lf 981890277923455040) (lf 1564855) (lf 1564855)) (node (lf 13282196226605860044840) (lf 134153237332056) (lf 13282196226605860044840) (lf 13282196226605860044840)) (node (lf 3424567) (lf 111063023042616) (lf 3424567) (lf 3424567))) (node (node (lf 96218610196615) (lf 9150512887853136592924) (lf 96218610196615) (lf 96218610196615)) (node (lf 1053955576127045770) (lf 122608163454984) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 140753663525072) (lf 1062957271447273480) (lf 140753663525072) (lf 140753663525072)) (node (lf 3391835) (lf 891810589734125618) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 1204359) (lf 3441009) (lf 7674692312553558081592) (lf 1204359)) (node (lf 10920940896786378440712) (lf 7822203205952626606120) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 114912858300615) (lf 134155384815624) (lf 114912858300615) (lf 114912858300615)) (node (lf 64329148440629) (lf 1099008059235991560) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 42334217805837) (lf 94568939356204) (lf 1062960569982451786) (lf 42334217805837)) (node (lf 837769598262853778) (lf 9150404810258172526636) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 134704470319301) (lf 1062942977796333610) (lf 134704470319301) (lf 134704470319301)) (node (lf 16846332093) (lf 945832893468000268) (lf 16846332093) (lf 16846332093))) (node (node (lf 1237015) (lf 954848888546885648) (lf 1237015) (lf 1237015)) (node (lf 67624059232283) (lf 981890277923356724) (lf 67624059232283) (lf 67624059232283)) (node (lf 1892581) (lf 107758515585092) (lf 1892581) (lf 1892581)) (node (lf 3326217) (lf 801732000116785190) (lf 3326217) (lf 3326217))) (node (node (lf 778267) (lf 7600815248872875294748) (lf 778267) (lf 778267)) (node (lf 1630403) (lf 1080980466318344268) (lf 1630403) (lf 1630403)) (node (lf 62129722466349) (lf 882786895388639240) (lf 62129722466349) (lf 62129722466349)) (node (lf 3162439) (lf 13154189380) (lf 3162439) (lf 3162439)))) (node (node (node (lf 565253) (lf 3187075) (lf 9002956965054864048184) (lf 565253)) (node (lf 6862972516324592599178) (lf 1008908582387138600) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 44535523155985) (lf 76972190007308) (lf 44535523155985) (lf 44535523155985)) (node (lf 1117027414004498644) (lf 101164465455116) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 5301985295) (lf 102265520603188) (lf 5301985295) (lf 5301985295)) (node (lf 64325255864341) (lf 7822347323339725979692) (lf 64325255864341) (lf 64325255864341)) (node (lf 999917328870719638) (lf 13959422032) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 1056879) (lf 108861583835156) (lf 1056879) (lf 1056879))) (node (node (lf 10738647188) (lf 864785690750451728) (lf 10738647188) (lf 10738647188)) (node (lf 9224227823600260169882) (lf 1080980466318344244) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 860261) (lf 1062958370959122502) (lf 860261) (lf 860261)) (node (lf 3473693) (lf 111062083518506) (lf 3473693) (lf 3473693))) (node (node (lf 1564815) (lf 7822203199355556839452) (lf 1564815) (lf 1564815)) (node (lf 12027736546106338197510) (lf 9150666037728258162766) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 7584211051) (lf 1062942977795899400) (lf 7584211051) (lf 7584211051)) (node (lf 3440975) (lf 115462680232016) (lf 3440975) (lf 3440975)))) (node (node (node (lf 22541129293831) (lf 10939367440) (lf 945859281747066940) (lf 22541129293831)) (node (lf 103915460059277) (lf 8855364989270316662824) (lf 103915460059277) (lf 103915460059277)) (node (lf 102158438020456222141603906) (lf 936830092729516052) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 70926621122649) (lf 6936804511016068513804) (lf 70926621122649) (lf 70926621122649))) (node (node (lf 3422724115) (lf 981886984287633466) (lf 3422724115) (lf 3422724115)) (node (lf 101717107859607) (lf 954858784151732270) (lf 101717107859607) (lf 101717107859607)) (node (lf 16846119115) (lf 846774592856358962) (lf 16846119115) (lf 16846119115)) (node (lf 2023663) (lf 828743702276407316) (lf 2023663) (lf 2023663))) (node (node (lf 14698111123) (lf 116553870114832) (lf 14698111123) (lf 14698111123)) (node (lf 12685107357) (lf 1117015865104990262) (lf 12685107357) (lf 12685107357)) (node (lf 16040911015) (lf 1062963868517261392) (lf 16040911015) (lf 16040911015)) (node (lf 3424553) (lf 107764085456946) (lf 3424553) (lf 3424553))) (node (node (lf 1315079681447624708) (lf 864776895462899740) (lf 1315079681447624708) (lf 1315079681447624708)) (node (lf 50033081294923) (lf 122604941836296) (lf 50033081294923) (lf 50033081294923)) (node (lf 62129722695761) (lf 945853783786012680) (lf 62129722695761) (lf 62129722695761)) (node (lf 3473749) (lf 828760194950823986) (lf 3473749) (lf 3473749)))) (node (node (node (lf 13624254603) (lf 123156242333724) (lf 9003074065242245660740) (lf 13624254603)) (node (lf 131403384971431) (lf 819749693805723692) (lf 131403384971431) (lf 131403384971431)) (node (lf 8929206034056095482002) (lf 1004410480183771174) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 8255332443) (lf 8707745985290935238668) (lf 8255332443) (lf 8255332443))) (node (node (lf 29139004465171) (lf 954876381639639118) (lf 29139004465171) (lf 29139004465171)) (node (lf 35737953542185) (lf 1117015864568119342) (lf 35737953542185) (lf 35737953542185)) (node (lf 778319) (lf 101161445818424) (lf 778319) (lf 778319)) (node (lf 17248952545) (lf 945837291514511380) (lf 17248952545) (lf 17248952545))) (node (node (lf 12684861595) (lf 123159127375888) (lf 12684861595) (lf 12684861595)) (node (lf 11806492703664705601592) (lf 1008919579114192960) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 7315742795) (lf 1099008064269221996) (lf 7315742795) (lf 7315742795)) (node (lf 3506491) (lf 12348883000) (lf 3506491) (lf 3506491))) (node (node (lf 6715398561535624495238) (lf 1008923974744850460) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 59928820162635) (lf 108858027065352) (lf 59928820162635) (lf 59928820162635)) (node (lf 7852679251) (lf 936859778536783880) (lf 7852679251) (lf 7852679251)) (node (lf 3514795) (lf 7748542335944778924082) (lf 3514795) (lf 3514795)))))) (node (node (node (node (node (lf 155653) (lf 3178857) (lf 7748569357542543196210) (lf 155653)) (node (lf 1384489) (lf 6862963506918730334248) (lf 1384489) (lf 1384489)) (node (lf 59928820162629) (lf 122609640030216) (lf 59928820162629) (lf 59928820162629)) (node (lf 16846332147) (lf 1098989367538040840) (lf 16846332147) (lf 16846332147))) (node (node (lf 13624500363) (lf 819747502097350696) (lf 1062958370959065158) (lf 13624500363)) (node (lf 1071961176664260750) (lf 954857684640104492) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 64327135158341) (lf 91266445205542) (lf 64327135158341) (lf 64327135158341)) (node (lf 2056435) (lf 7674755338759085572108) (lf 2056435) (lf 2056435))) (node (node (lf 10182981046450943836164) (lf 123159530725460) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 12953526455) (lf 864793387331960884) (lf 12953526455) (lf 12953526455)) (node (lf 17248821457) (lf 945859282216828988) (lf 17248821457) (lf 17248821457)) (node (lf 3195139) (lf 93469628776486) (lf 3195139) (lf 3195139))) (node (node (lf 103914386137229) (lf 1117009263874179088) (lf 103914386137229) (lf 103914386137229)) (node (lf 141300197728441) (lf 1080987068757049408) (lf 141300197728441) (lf 141300197728441)) (node (lf 15906726091) (lf 846753699786227720) (lf 15906726091) (lf 15906726091)) (node (lf 3440961) (lf 111063291478076) (lf 3440961) (lf 3440961)))) (node (node (node (lf 7158066364012550996100) (lf 3178869) (lf 7453367412465659838520) (lf 7158066364012550996100)) (node (lf 1400875) (lf 92364077432872) (lf 1400875) (lf 1400875)) (node (lf 131405666967695) (lf 9396019212) (lf 131405666967695) (lf 131405666967695)) (node (lf 13724918087124272185396) (lf 666609716570521612) (lf 13724918087124272185396) (lf 13724918087124272185396))) (node (node (lf 774704907278172292) (lf 1080958479508570156) (lf 1098992666073170000) (lf 774704907278172292)) (node (lf 3825639475) (lf 7822284272944942678060) (lf 3825639475) (lf 3825639475)) (node (lf 16443416725) (lf 12819300408) (lf 16443416725) (lf 16443416725)) (node (lf 2105589) (lf 9003074034455920082956) (lf 2105589) (lf 2105589))) (node (node (lf 1237127) (lf 864783491727163408) (lf 1237127) (lf 1237127)) (node (lf 94905178124558541550600218) (lf 116553870311476) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1990887) (lf 909835982755938374) (lf 1990887) (lf 1990887)) (node (lf 3408145) (lf 7748542329347709157414) (lf 3408145) (lf 3408145))) (node (node (lf 1319063) (lf 774704901304713244) (lf 1319063) (lf 1319063)) (node (lf 11953940561512599404548) (lf 131956428636236) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 13429720636300764741676) (lf 1098959680723648520) (lf 13429720636300764741676) (lf 13429720636300764741676)) (node (lf 3342663) (lf 115462009143366) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1105927) (lf 3383707) (lf 7748515319844572790844) (lf 1105927)) (node (lf 1417261) (lf 8043645199630836695080) (lf 1417261) (lf 1417261)) (node (lf 15101206735) (lf 765693306889125908) (lf 15101206735) (lf 15101206735)) (node (lf 16712130803) (lf 114358605185036) (lf 16712130803) (lf 16712130803))) (node (node (lf 13892968591) (lf 131952334995508) (lf 13892968591) (lf 13892968591)) (node (lf 93091568025198314593337364) (lf 1008922876306948140) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1549304248486510676) (lf 778328) (lf 1549304248486510676) (lf 1549304248486510676)) (node (lf 909407) (lf 9932963860) (lf 909407) (lf 909407))) (node (node (lf 1269787) (lf 981879282806915088) (lf 1269787) (lf 1269787)) (node (lf 33539064504365) (lf 136354475212852) (lf 33539064504365) (lf 33539064504365)) (node (lf 958565) (lf 945866978798223434) (lf 958565) (lf 958565)) (node (lf 3473695) (lf 134151828045866) (lf 3473695) (lf 3473695))) (node (node (lf 4362346513) (lf 927827290380206108) (lf 4362346513) (lf 4362346513)) (node (lf 13893165191) (lf 8855419056655101018196) (lf 13893165191) (lf 13893165191)) (node (lf 16175194347) (lf 13288128520) (lf 16175194347) (lf 16175194347)) (node (lf 3211601) (lf 14093582418) (lf 3211601) (lf 3211601)))) (node (node (node (lf 1188972292932182022) (lf 131952334995472) (lf 1098981670956761148) (lf 1188972292932182022)) (node (lf 129754989961386) (lf 1008923975550156840) (lf 129754989961386) (lf 129754989961386)) (node (lf 120410953392339) (lf 105013293416468) (lf 120410953392339) (lf 120410953392339)) (node (lf 113643749955258445950943288) (lf 7453331359479384997900) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 10134659219) (lf 954868685058244672) (lf 10134659219) (lf 10134659219)) (node (lf 9076653869361651925158) (lf 7822284274044454305838) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1843419) (lf 945860937054306354) (lf 1843419) (lf 1843419)) (node (lf 9445859000902036996286) (lf 7453367392674450538516) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 1286173) (lf 100060658843664) (lf 1286173) (lf 1286173)) (node (lf 864795044787617948) (lf 954865381221695546) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 66528037642343) (lf 1062964968028889170) (lf 66528037642343) (lf 66528037642343)) (node (lf 3359023) (lf 11946098738) (lf 3359023) (lf 3359023))) (node (node (lf 1368103) (lf 963856087936237596) (lf 1368103) (lf 1368103)) (node (lf 99740291233316286277107722) (lf 122606955347976) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 132507192107217) (lf 846777889042399240) (lf 132507192107217) (lf 132507192107217)) (node (lf 3490135) (lf 846774592386596914) (lf 3490135) (lf 3490135))))) (node (node (node (node (lf 9518817189505810874372) (lf 3342697) (lf 945853784188928050) (lf 9518817189505810874372)) (node (lf 31338833174537) (lf 7822194198753371848744) (lf 31338833174537) (lf 31338833174537)) (node (lf 12249124497688531386436) (lf 6979837960) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 16577880243) (lf 1062964968028782600) (lf 16577880243) (lf 16577880243))) (node (node (lf 42332338626571) (lf 1080956280485314600) (lf 936859779073704010) (lf 42332338626571)) (node (lf 32439284441139) (lf 1080958476085526572) (lf 32439284441139) (lf 32439284441139)) (node (lf 48933972254741) (lf 11409285162) (lf 48933972254741) (lf 48933972254741)) (node (lf 16846315739) (lf 8707773006888699510796) (lf 16846315739) (lf 16846315739))) (node (node (lf 10182981059645553156100) (lf 1080983768276009050) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 12953526441) (lf 123157785034804) (lf 12953526441) (lf 12953526441)) (node (lf 876645) (lf 1062952873400983612) (lf 876645) (lf 876645)) (node (lf 3293443) (lf 107763280150566) (lf 3293443) (lf 3293443))) (node (node (lf 6936696433977169445004) (lf 131956428636176) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 1153027620231151776) (lf 981897974504865868) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 16846250187) (lf 945832893064773640) (lf 16846250187) (lf 16846250187)) (node (lf 3547567) (lf 12617318460) (lf 3547567) (lf 3547567)))) (node (node (node (lf 73733) (lf 3342709) (lf 9002893914660080746552) (lf 73733)) (node (lf 10994736874783114616842) (lf 123156577026088) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 8781650092566125297862) (lf 882782499154460684) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16712114419) (lf 747674510937079820) (lf 16712114419) (lf 16712114419))) (node (node (lf 774704907278172292) (lf 864786796906020910) (lf 1098993765584797778) (lf 774704907278172292)) (node (lf 7852171315) (lf 927836086473424940) (lf 7852171315) (lf 7852171315)) (node (lf 48934106587207) (lf 13154902084) (lf 48934106587207) (lf 48934106587207)) (node (lf 2105533) (lf 93468420816916) (lf 2105533) (lf 2105533))) (node (node (lf 14429642899) (lf 981877083783626768) (lf 14429642899) (lf 14429642899)) (node (lf 103916399583387) (lf 136347495530548) (lf 103916399583387) (lf 103916399583387)) (node (lf 1990851) (lf 1004418178912763974) (lf 1990851) (lf 1990851)) (node (lf 3391763) (lf 1062940778773151782) (lf 3391763) (lf 3391763))) (node (node (lf 1269911) (lf 7600833263271384809500) (lf 1269911) (lf 1269911)) (node (lf 14295801989) (lf 1008922878588649550) (lf 14295801989) (lf 14295801989)) (node (lf 15906726061) (lf 909818389160312840) (lf 15906726061) (lf 15906726061)) (node (lf 3293515) (lf 134153707094086) (lf 3293515) (lf 3293515)))) (node (node (node (lf 4765048839) (lf 89620666875920) (lf 9002893916859104002108) (lf 4765048839)) (node (lf 33538124898317) (lf 927833887450169384) (lf 33538124898317) (lf 33538124898317)) (node (lf 131956429430990) (lf 801722101760671764) (lf 131956429430990) (lf 131956429430990)) (node (lf 16577880279) (lf 129751768203276) (lf 16577880279) (lf 16577880279))) (node (node (lf 44531361882121) (lf 954863187500105782) (lf 44531361882121) (lf 44531361882121)) (node (lf 65424633258023) (lf 8855401020266358947884) (lf 65424633258023) (lf 65424633258023)) (node (lf 67626072694811) (lf 1826920) (lf 67626072694811) (lf 67626072694811)) (node (lf 2105583) (lf 7305712375291212873748) (lf 2105583) (lf 2105583))) (node (node (lf 3959644179) (lf 95661001654288) (lf 3959644179) (lf 3959644179)) (node (lf 35738221977629) (lf 1008911881861595190) (lf 35738221977629) (lf 35738221977629)) (node (lf 16443547845) (lf 111057654505546) (lf 16443547845) (lf 16443547845)) (node (lf 3195173) (lf 8707709972986590625834) (lf 3195173) (lf 3195173))) (node (node (lf 1581217) (lf 1080949679992504348) (lf 1581217) (lf 1581217)) (node (lf 14027382981) (lf 8855419057754612645974) (lf 14027382981) (lf 14027382981)) (node (lf 16040943823) (lf 720904) (lf 16040943823) (lf 16040943823)) (node (lf 3162451) (lf 852056) (lf 3162451) (lf 3162451)))) (node (node (node (lf 2885787659) (lf 837759151358033948) (lf 909834882774548548) (lf 2885787659)) (node (lf 129754989961356) (lf 8855419032465845207080) (lf 129754989961356) (lf 129754989961356)) (node (lf 133605361377491) (lf 1099000914557960212) (lf 133605361377491) (lf 133605361377491)) (node (lf 141303956283577) (lf 8707709956493916209164) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 12013723795) (lf 113260637044812) (lf 12013723795) (lf 12013723795)) (node (lf 1515577) (lf 7822347324439237607470) (lf 1515577) (lf 1515577)) (node (lf 1843413) (lf 105015306682418) (lf 1843413) (lf 1843413)) (node (lf 2105593) (lf 9002893894868871446548) (lf 2105593) (lf 2105593))) (node (node (lf 10478020867438799962132) (lf 116553870311440) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 516143) (lf 927847081589702720) (lf 516143) (lf 516143)) (node (lf 13282196226605860044900) (lf 12818645080) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3162419) (lf 103366441533496) (lf 3162419) (lf 3162419))) (node (node (lf 10847144907794660253702) (lf 7896134290838605381660) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 129207314768011) (lf 105015306240008) (lf 129207314768011) (lf 129207314768011)) (node (lf 132507124990160) (lf 103361072824328) (lf 132507124990160) (lf 132507124990160)) (node (lf 3293529) (lf 7453376416366379712562) (lf 3293529) (lf 3293529))))) (node (node (node (node (lf 1335429) (lf 3342701) (lf 1098976173398622258) (lf 1335429)) (node (lf 7046897705) (lf 9150359772062875484200) (lf 7046897705) (lf 7046897705)) (node (lf 100949364644900102929465414) (lf 129749620613128) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 9224480056519836713138) (lf 134148203937800) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 24740957921293) (lf 819749701120606252) (lf 9002956974950468698186) (lf 24740957921293)) (node (lf 11289920815357093109778) (lf 7822239236948668891180) (lf 11289920815357093109778) (lf 11289920815357093109778)) (node (lf 14295916741) (lf 909832139498405930) (lf 14295916741) (lf 14295916741)) (node (lf 16846119099) (lf 936825695286984716) (lf 16846119099) (lf 16846119099))) (node (node (lf 14295474325) (lf 774704900767711248) (lf 14295474325) (lf 14295474325)) (node (lf 1116998273120780456) (lf 927847081589604404) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 843843) (lf 909834883244310596) (lf 843843) (lf 843843)) (node (lf 3211529) (lf 11140923430) (lf 3211529) (lf 3211529))) (node (node (lf 778273) (lf 756690502795198492) (lf 778273) (lf 778273)) (node (lf 614467) (lf 963886874261880908) (lf 614467) (lf 614467)) (node (lf 1941613) (lf 1098955282677071880) (lf 1941613) (lf 1941613)) (node (lf 3260741) (lf 114362363281476) (lf 3260741) (lf 3260741)))) (node (node (node (lf 4630618117) (lf 3473785) (lf 9002947957855609290808) (lf 4630618117)) (node (lf 129204361732267) (lf 1008906383363850280) (lf 129204361732267) (lf 129204361732267)) (node (lf 8781650092016033906830) (lf 909804096918732812) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16712114389) (lf 765688908372852748) (lf 16712114389) (lf 16712114389))) (node (node (lf 1140973575) (lf 123156979802158) (lf 1099008059235991656) (lf 1140973575)) (node (lf 64325524332597) (lf 123156845658156) (lf 64325524332597) (lf 64325524332597)) (node (lf 135804116164807) (lf 14966898758) (lf 135804116164807) (lf 135804116164807)) (node (lf 1941693) (lf 101165002326036) (lf 1941693) (lf 1941693))) (node (node (lf 12416376981) (lf 94561490010128) (lf 12416376981) (lf 12416376981)) (node (lf 9224227824150620029098) (lf 963886874261880884) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 7315726437) (lf 108858631045183) (lf 7315726437) (lf 7315726437)) (node (lf 3326229) (lf 103365502009386) (lf 3326229) (lf 3326229))) (node (node (lf 1237135) (lf 8855211860285916020764) (lf 1237135) (lf 1237135)) (node (lf 47834057990151) (lf 1008926177123582030) (lf 47834057990151) (lf 47834057990151)) (node (lf 15906676909) (lf 11408850952) (lf 15906676909) (lf 15906676909)) (node (lf 3539277) (lf 13556842570) (lf 3539277) (lf 3539277)))) (node (node (node (lf 13355901063) (lf 10939170832) (lf 9002920938456868274236) (lf 13355901063)) (node (lf 7315365933) (lf 1080956277062467624) (lf 7315365933) (lf 7315365933)) (node (lf 63228026216531) (lf 882786897200971796) (lf 63228026216531) (lf 63228026216531)) (node (lf 16577650871) (lf 7748434228663000907788) (lf 16577650871) (lf 16577650871))) (node (node (lf 10035389081661512712200) (lf 102265520750650) (lf 10035389081661512712200) (lf 10035389081661512712200)) (node (lf 101717107957927) (lf 1117015864433901612) (lf 101717107957927) (lf 101717107957927)) (node (lf 14698569931) (lf 16376127604) (lf 14698569931) (lf 14698569931)) (node (lf 2056431) (lf 801722103438393364) (lf 2056431) (lf 2056431))) (node (node (lf 12550643867) (lf 105557411659792) (lf 12550643867) (lf 12550643867)) (node (lf 106115557187757) (lf 1080963973643862070) (lf 106115557187757) (lf 106115557187757)) (node (lf 7047274535) (lf 945870277333106768) (lf 7047274535) (lf 7047274535)) (node (lf 3326245) (lf 9003074050948594499626) (lf 3326245) (lf 3326245))) (node (node (lf 1400995) (lf 837755297698627612) (lf 1400995) (lf 1400995)) (node (lf 1704134) (lf 1117015867520909402) (lf 1704134) (lf 1704134)) (node (lf 16040714415) (lf 846774590507466760) (lf 16040714415) (lf 16040714415)) (node (lf 3293523) (lf 16375513192) (lf 3293523) (lf 3293523)))) (node (node (node (lf 9597722763) (lf 954852741669879836) (lf 945863679793578052) (lf 9597722763)) (node (lf 11142328850567594852366) (lf 9150666016837537234984) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 8043744303020015894674) (lf 1004400584578973734) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 140754200477880) (lf 7748515293456293724172) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 14161436819) (lf 15033720908) (lf 14161436819) (lf 14161436819)) (node (lf 35737953558569) (lf 8855392014166615818286) (lf 35737953558569) (lf 35737953558569)) (node (lf 1826911) (lf 1098983324385181746) (lf 1826911) (lf 1826911)) (node (lf 17249018097) (lf 8707773011286746021908) (lf 17249018097) (lf 17249018097))) (node (node (lf 86322065875085) (lf 954876376337989648) (lf 86322065875085) (lf 86322065875085)) (node (lf 1564847) (lf 123158187835456) (lf 1564847) (lf 1564847)) (node (lf 13282196226605860028456) (lf 134155384815704) (lf 13282196226605860028456) (lf 13282196226605860028456)) (node (lf 3506487) (lf 114361557975096) (lf 3506487) (lf 3506487))) (node (node (lf 127005338443943) (lf 7896161312436369653788) (lf 127005338443943) (lf 127005338443943)) (node (lf 1053962173196812426) (lf 107758515421192) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 1990771) (lf 1098986069003108360) (lf 1990771) (lf 1990771)) (node (lf 3490139) (lf 8707755013380910923826) (lf 3490139) (lf 3490139))))) (node (node (node (node (lf 1335431) (lf 3457393) (lf 846777890921480248) (lf 1335431)) (node (lf 12349415590) (lf 1008901985317273640) (lf 12349415590) (lf 12349415590)) (node (lf 131405666967755) (lf 666609717040283660) (lf 131405666967755) (lf 131405666967755)) (node (lf 66528306044981) (lf 81373255860236) (lf 66528306044981) (lf 66528306044981))) (node (node (lf 81000834017446539126980612) (lf 927836092177694764) (lf 9003074068540780544074) (lf 81000834017446539126980612)) (node (lf 1089973376620322978) (lf 7084387488397454164012) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 117112149942421) (lf 1062972119015325738) (lf 117112149942421) (lf 117112149942421)) (node (lf 2056429) (lf 9002956940865608237068) (lf 2056429) (lf 2056429))) (node (node (lf 3691175955) (lf 123155771523088) (lf 3691175955) (lf 3691175955)) (node (lf 32439015923739) (lf 123158187737140) (lf 32439015923739) (lf 32439015923739)) (node (lf 1925349) (lf 122608700555332) (lf 1925349) (lf 1925349)) (node (lf 3244301) (lf 828753597881057318) (lf 3244301) (lf 3244301))) (node (node (lf 188431) (lf 8043537106642709839900) (lf 188431) (lf 188431)) (node (lf 1663171) (lf 1117009263874179148) (lf 1663171) (lf 1663171)) (node (lf 13429734148749317144652) (lf 945837291111350280) (lf 13429734148749317144652) (lf 13429734148749317144652)) (node (lf 3211591) (lf 129755526299716) (lf 3211591) (lf 3211591)))) (node (node (node (lf 10000375941) (lf 3219847) (lf 1098979471933505592) (lf 10000375941)) (node (lf 8633913991695816810658) (lf 9150422822457658785832) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 62127843434513) (lf 122604942458892) (lf 62127843434513) (lf 62127843434513)) (node (lf 2023543) (lf 103363488743436) (lf 2023543) (lf 2023543))) (node (node (lf 11745222795) (lf 105564055535668) (lf 11745222795) (lf 11745222795)) (node (lf 4094074901) (lf 1008919577772015660) (lf 4094074901) (lf 4094074901)) (node (lf 1108007568553951382) (lf 14094426194) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 1056863) (lf 111060607123476) (lf 1056863) (lf 1056863))) (node (node (lf 101165808402580) (lf 94563100622864) (lf 101165808402580) (lf 101165808402580)) (node (lf 1548349) (lf 123159664312372) (lf 1548349) (lf 1548349)) (node (lf 7852630117) (lf 1062972120894373958) (lf 7852630117) (lf 7852630117)) (node (lf 3490077) (lf 114360618450986) (lf 3490077) (lf 3490077))) (node (node (lf 8191210140627507527822) (lf 1008901984511967260) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 12027736550504384708614) (lf 8043744303011894837332) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7584211047) (lf 11945787400) (lf 7584211047) (lf 7584211047)) (node (lf 3457359) (lf 13959364688) (lf 3457359) (lf 3457359)))) (node (node (node (lf 22541129293829) (lf 113260637044752) (lf 945859282820808764) (lf 22541129293829)) (node (lf 130304812884139) (lf 9150512894450206359592) (lf 130304812884139) (lf 130304812884139)) (node (lf 102157552558725185994768402) (lf 945837291984273428) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 66528306077785) (lf 7231952416195958210572) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 5570207763) (lf 123157785894970) (lf 5570207763) (lf 5570207763)) (node (lf 135802102669479) (lf 123156979679278) (lf 135802102669479) (lf 135802102669479)) (node (lf 14698504347) (lf 882810542271004722) (lf 14698504347) (lf 14698504347)) (node (lf 2023647) (lf 7231970434992514236436) (lf 2023647) (lf 2023647))) (node (node (lf 12550627467) (lf 117653515960336) (lf 12550627467) (lf 12550627467)) (node (lf 106115557073053) (lf 864793388137316410) (lf 106115557073053) (lf 106115557073053)) (node (lf 16577781959) (lf 115455096979538) (lf 16577781959) (lf 16577781959)) (node (lf 3162411) (lf 108863597101106) (lf 3162411) (lf 3162411))) (node (node (lf 1315106070263595048) (lf 1008911880116764700) (lf 1315106070263595048) (lf 1315106070263595048)) (node (lf 58829979639883) (lf 81370235961352) (lf 58829979639883) (lf 58829979639883)) (node (lf 13577312605488510992464) (lf 97862440861704) (lf 13577312605488510992464) (lf 13577312605488510992464)) (node (lf 3539285) (lf 9002839868166017318962) (lf 3539285) (lf 3539285)))) (node (node (node (lf 11476787339) (lf 1080953531236483100) (lf 909835982286176326) (lf 11476787339)) (node (lf 131403384971407) (lf 837764092583641132) (lf 131403384971407) (lf 131403384971407)) (node (lf 1744981) (lf 1004411579695415334) (lf 1744981) (lf 1744981)) (node (lf 8255332411) (lf 9002893890470824935436) (lf 8255332411) (lf 8255332411))) (node (node (lf 46731190509587) (lf 963883580894396494) (lf 46731190509587) (lf 46731190509587)) (node (lf 66524816023605) (lf 864791188308672564) (lf 66524816023605) (lf 66524816023605)) (node (lf 1843423) (lf 101162049855544) (lf 1843423) (lf 1843423)) (node (lf 17248952513) (lf 945837292588253204) (lf 17248952513) (lf 17248952513))) (node (node (lf 88521223348365) (lf 1117005965339246608) (lf 88521223348365) (lf 88521223348365)) (node (lf 96718788228421268288241696) (lf 1008922877649125440) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 7315742763) (lf 1099008066416705644) (lf 7315742763) (lf 7315742763)) (node (lf 3277117) (lf 129754720993336) (lf 3277117) (lf 3277117))) (node (node (lf 8486322024707362447522) (lf 1008926173768138780) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 44535388921869) (lf 122608834625544) (lf 44535388921869) (lf 44535388921869)) (node (lf 7852679219) (lf 945866977925742600) (lf 7852679219) (lf 7852679219)) (node (lf 3162467) (lf 909824987169898546) (lf 3162467) (lf 3162467)))))) (node (node (node (node (node (lf 90119) (lf 3211625) (lf 936846584934170674) (lf 90119)) (node (lf 3825541159) (lf 7084324435803647606824) (lf 3825541159) (lf 3825541159)) (node (lf 44535388872717) (lf 12818513928) (lf 44535388872717) (lf 44535388872717)) (node (lf 16443662547) (lf 114356189265928) (lf 16443662547) (lf 16443662547))) (node (node (lf 7453250302387237781643) (lf 864783498371137576) (lf 1098987168514900038) (lf 7453250302387237781643)) (node (lf 1071961176664227982) (lf 963864884029063212) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 46734814781461) (lf 1062972118746890278) (lf 46734814781461) (lf 46734814781461)) (node (lf 2056427) (lf 7748542315054057996300) (lf 2056427) (lf 2056427))) (node (node (lf 10182981059645553156114) (lf 123159664943190) (lf 10182981059645553156114) (lf 10182981059645553156114)) (node (lf 12416639145) (lf 102259682132020) (lf 12416639145) (lf 12416639145)) (node (lf 15101206689) (lf 103360469073980) (lf 15101206689) (lf 15101206689)) (node (lf 3219847) (lf 97867675353126) (lf 3219847) (lf 3219847))) (node (node (lf 10537312397) (lf 981902372551442448) (lf 10537312397) (lf 10537312397)) (node (lf 869299194305118368) (lf 1117015865776078912) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 15906726059) (lf 882782497342062600) (lf 15906726059) (lf 15906726059)) (node (lf 3473729) (lf 114361826410556) (lf 3473729) (lf 3473729)))) (node (node (node (lf 1089541) (lf 3195253) (lf 7748515317645549535288) (lf 1089541)) (node (lf 32438747504683) (lf 927833887449972776) (lf 32438747504683) (lf 32438747504683)) (node (lf 131405532717255) (lf 801717705861644300) (lf 131405532717255) (lf 131405532717255)) (node (lf 112434528969722038816768052) (lf 8707529812508821061644) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 85771370446980) (lf 95668450787374) (lf 9003074071839315427408) (lf 85771370446980)) (node (lf 4094074931) (lf 1008911881190506540) (lf 4094074931) (lf 4094074931)) (node (lf 134704470204565) (lf 12819333180) (lf 134704470204565) (lf 134704470204565)) (node (lf 17248985277) (lf 91269397528596) (lf 17248985277) (lf 17248985277))) (node (node (lf 1499287) (lf 92364077334544) (lf 1499287) (lf 1499287)) (node (lf 103916399648939) (lf 119852807847988) (lf 103916399648939) (lf 103916399648939)) (node (lf 1892515) (lf 1004413780866187334) (lf 1892515) (lf 1892515)) (node (lf 3457297) (lf 909818391173873702) (lf 3457297) (lf 3457297))) (node (node (lf 1319055) (lf 6862963500321660567580) (lf 1319055) (lf 1319055)) (node (lf 11953940565910645915652) (lf 136354475212876) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 13429734148748914294828) (lf 11140382728) (lf 13429734148748914294828) (lf 13429734148748914294828)) (node (lf 3162443) (lf 13288276038) (lf 3162443) (lf 3162443)))) (node (node (node (lf 1543577607) (lf 3408255) (lf 882808886963765308) (lf 1543577607)) (node (lf 4094009387) (lf 1008911880922071080) (lf 4094009387) (lf 4094009387)) (node (lf 16174948559) (lf 12819005460) (lf 16174948559) (lf 16174948559)) (node (lf 16712130791) (lf 115458116829196) (lf 16712130791) (lf 16712130791))) (node (node (lf 927837190347636870) (lf 864791194952532022) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 1499191) (lf 8855392013067104190508) (lf 1499191) (lf 1499191)) (node (lf 189121973370964) (lf 1826904) (lf 189121973370964) (lf 189121973370964)) (node (lf 115457138689183988937637950) (lf 129752305074196) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 1946378259) (lf 123156845395984) (lf 1946378259) (lf 1946378259)) (node (lf 33539064504349) (lf 1117024657037197364) (lf 33539064504349) (lf 33539064504349)) (node (lf 827461) (lf 1004418179181199434) (lf 827461) (lf 827461)) (node (lf 3490079) (lf 801734198066298922) (lf 3490079) (lf 3490079))) (node (node (lf 1319069) (lf 954848888547082268) (lf 1319069) (lf 1319069)) (node (lf 15503909063) (lf 1080987070099226708) (lf 15503909063) (lf 15503909063)) (node (lf 16175194343) (lf 13556596744) (lf 16175194343) (lf 16175194343)) (node (lf 3244369) (lf 14093713490) (lf 3244369) (lf 3244369)))) (node (node (node (lf 1188972292932182020) (lf 774708756574732316) (lf 1062952873401057340) (lf 1188972292932182020)) (node (lf 129753983303820) (lf 8855401018067335692328) (lf 129753983303820) (lf 129753983303820)) (node (lf 133605092925651) (lf 81370840555540) (lf 133605092925651) (lf 133605092925651)) (node (lf 113643749955258445950812216) (lf 7674692288364302270476) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 10403094675) (lf 981890282822516800) (lf 10403094675) (lf 10403094675)) (node (lf 9076653869361651925142) (lf 1008911881324724270) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 15101288605) (lf 105015306551346) (lf 15101288605) (lf 15101288605)) (node (lf 8658034801) (lf 7748515297854340235284) (lf 8658034801) (lf 8658034801))) (node (node (lf 33537050976269) (lf 105558217064464) (lf 33537050976269) (lf 33537050976269)) (node (lf 532543) (lf 981886979388571706) (lf 532543) (lf 532543)) (node (lf 62129454243881) (lf 1062972121699680338) (lf 62129454243881) (lf 62129454243881)) (node (lf 3408175) (lf 11946229810) (lf 3408175) (lf 3408175))) (node (node (lf 30239724216359) (lf 123155771916316) (lf 30239724216359) (lf 30239724216359)) (node (lf 99740291233317385788735498) (lf 1564680) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 141303419347153) (lf 936849882931986440) (lf 141303419347153) (lf 141303419347153)) (node (lf 3178841) (lf 846774593460338738) (lf 3178841) (lf 3178841))))) (node (node (node (node (lf 1106053) (lf 3178861) (lf 945853785262669874) (lf 1106053)) (node (lf 57728185999399) (lf 7895981175048344272936) (lf 57728185999399) (lf 57728185999399)) (node (lf 12248998395249496195084) (lf 12818645000) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 16846315731) (lf 1098993765584617480) (lf 16846315731) (lf 16846315731))) (node (node (lf 42333143932939) (lf 1116985074618228776) (lf 936859780147445834) (lf 42333143932939)) (node (lf 30240126951443) (lf 1116987273641361452) (lf 30240126951443) (lf 30240126951443)) (node (lf 64327403610133) (lf 14966669354) (lf 64327403610133) (lf 64327403610133)) (node (lf 16846315707) (lf 9002920912068589207564) (lf 16846315707) (lf 16846315707))) (node (node (lf 10537312403) (lf 131956429054064) (lf 10537312403) (lf 10537312403)) (node (lf 136902151184553) (lf 1080966172666970164) (lf 136902151184553) (lf 136902151184553)) (node (lf 942181) (lf 1098983325056270396) (lf 942181) (lf 942181)) (node (lf 3318163) (lf 108862791794726) (lf 3318163) (lf 3318163))) (node (node (lf 270363) (lf 136354475212816) (lf 270363) (lf 270363)) (node (lf 1153027620231119008) (lf 123159127375948) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 16846250155) (lf 76971719622664) (lf 16846250155) (lf 16846250155)) (node (lf 3178821) (lf 129754989428796) (lf 3178821) (lf 3178821)))) (node (node (node (lf 4630585349) (lf 3252619) (lf 891813888269008952) (lf 4630585349)) (node (lf 10994736881380184383498) (lf 1080956277062271016) (lf 10994736881380184383498) (lf 10994736881380184383498)) (node (lf 8191291231262545068174) (lf 891789698409218060) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 136905641320661) (lf 93467883945996) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 94568470126724) (lf 95668450983982) (lf 129749620686936) (lf 94568470126724)) (node (lf 64324987412501) (lf 954857684640301100) (lf 64324987412501) (lf 64324987412501)) (node (lf 103367511432038939215151126) (lf 13154115652) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2007277) (lf 6567806583544469602324) (lf 2007277) (lf 2007277))) (node (node (lf 12282159239) (lf 123156576927760) (lf 12282159239) (lf 12282159239)) (node (lf 138001394393259) (lf 954876376337989684) (lf 138001394393259) (lf 138001394393259)) (node (lf 1990819) (lf 108864469663814) (lf 1990819) (lf 1990819)) (node (lf 3178773) (lf 1098969576328986662) (lf 3178773) (lf 3178773))) (node (node (lf 1269903) (lf 7822194192156302082076) (lf 1269903) (lf 1269903)) (node (lf 15369543813) (lf 8855392031758801862734) (lf 15369543813) (lf 15369543813)) (node (lf 16175177957) (lf 91266444738568) (lf 16175177957) (lf 16175177957)) (node (lf 3342667) (lf 114362765934666) (lf 3342667) (lf 3342667)))) (node (node (node (lf 11208351879) (lf 92369915805712) (lf 909830484728037436) (lf 11208351879)) (node (lf 59927477723179) (lf 954855485617045544) (lf 59927477723179) (lf 59927477723179)) (node (lf 1728595) (lf 801722103908155412) (lf 1728595) (lf 1728595)) (node (lf 16577880247) (lf 134149814779916) (lf 16577880247) (lf 16577880247))) (node (node (lf 10035389073414974177288) (lf 123157517459510) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 93696104730989123407855654) (lf 1008926174841880620) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 12765570287405265141786) (lf 15839256684) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 2105567) (lf 7453286327881157722132) (lf 2105567) (lf 2105567))) (node (node (lf 6107389979) (lf 954858784151683088) (lf 6107389979) (lf 6107389979)) (node (lf 35738221912093) (lf 9150449851752004452406) (lf 35738221912093) (lf 35738221912093)) (node (lf 134156258156740) (lf 1062960575552520266) (lf 134156258156740) (lf 134156258156740)) (node (lf 3227941) (lf 891806191687614506) (lf 3227941) (lf 3227941))) (node (node (lf 1843361) (lf 1116978477548339228) (lf 1843361) (lf 1843361)) (node (lf 13960265924) (lf 1080987070233444438) (lf 13960265924) (lf 13960265924)) (node (lf 16040943791) (lf 851976) (lf 16040943791) (lf 16040943791)) (node (lf 3195219) (lf 15838576728) (lf 3195219) (lf 3195219)))) (node (node (node (lf 5033271307) (lf 864780749122306076) (lf 8707773037675025088580) (lf 5033271307)) (node (lf 1433647) (lf 9150566937645734903848) (lf 1433647) (lf 1433647)) (node (lf 120410953375891) (lf 1004396186532397094) (lf 120410953375891) (lf 120410953375891)) (node (lf 140754200477940) (lf 9002857861673805905932) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 14161207443) (lf 113254932774979) (lf 14161207443) (lf 14161207443)) (node (lf 35737953558581) (lf 7896161322331974303790) (lf 35737953558581) (lf 35737953558581)) (node (lf 1843357) (lf 1062954527366152242) (lf 1843357) (lf 1843357)) (node (lf 2105585) (lf 7748524305053594992660) (lf 2105585) (lf 2105585))) (node (node (lf 10478020867438799962124) (lf 15033008144) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 1581247) (lf 954868679756578880) (lf 1581247) (lf 1581247)) (node (lf 13282160193960349040680) (lf 6980100184) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3227955) (lf 107764488110136) (lf 3227955) (lf 3227955))) (node (node (lf 10847144912192706764806) (lf 8043708243428550230044) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 1053962173398212802) (lf 122607492284424) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 1153054011731837136) (lf 1062952873400696840) (lf 1153054011731837136) (lf 1153054011731837136)) (node (lf 3342681) (lf 7748524321546269409330) (lf 3342681) (lf 3342681))))) (node (node (node (node (lf 1597573) (lf 3285391) (lf 1098976173398753330) (lf 1597573)) (node (lf 7046766601) (lf 783718697629237288) (lf 7046766601) (lf 7046766601)) (node (lf 100949364644900102929465358) (lf 129757338238984) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 2007157) (lf 129749620686856) (lf 2007157) (lf 2007157))) (node (node (lf 42333143965709) (lf 837764099630121004) (lf 1062960569982320714) (lf 42333143965709)) (node (lf 102816619585683) (lf 1008906383632285740) (lf 102816619585683) (lf 102816619585683)) (node (lf 16443416787) (lf 122606955724842) (lf 16443416787) (lf 16443416787)) (node (lf 16846332141) (lf 8707800028486463782924) (lf 16846332141) (lf 16846332141))) (node (node (lf 14295408773) (lf 85765396856848) (lf 14295408773) (lf 14295408773)) (node (lf 1531963) (lf 954868679756480564) (lf 1531963) (lf 1531963)) (node (lf 942187) (lf 936856481008582724) (lf 942187) (lf 942187)) (node (lf 3227913) (lf 129753513033766) (lf 3227913) (lf 3227913))) (node (node (lf 221207) (lf 7084306414808068325404) (lf 221207) (lf 221207)) (node (lf 680003) (lf 981901273039798348) (lf 680003) (lf 680003)) (node (lf 62129722712141) (lf 9932275720) (lf 62129722712141) (lf 62129722712141)) (node (lf 3293509) (lf 115461874925636) (lf 3293509) (lf 3293509)))) (node (node (node (lf 172037) (lf 3506553) (lf 945857082723811384) (lf 172037)) (node (lf 102815948431499) (lf 9150404808059149271080) (lf 102815948431499) (lf 102815948431499)) (node (lf 1712209) (lf 936825694683004940) (lf 1712209) (lf 1712209)) (node (lf 136905641205973) (lf 9002776796880513089548) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 3154255887) (lf 1080959579020197934) (lf 3154255887) (lf 3154255887)) (node (lf 3825639445) (lf 1080958476085723180) (lf 3825639445) (lf 3825639445)) (node (lf 135804116066455) (lf 13556768842) (lf 135804116066455) (lf 135804116066455)) (node (lf 1153058959936815292) (lf 103364025614356) (lf 1153058959936815292) (lf 1153058959936815292))) (node (node (lf 12416458901) (lf 819749693805658128) (lf 12416458901) (lf 12416458901)) (node (lf 9224227824150620029082) (lf 981901273039798324) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 7852597349) (lf 108864469794886) (lf 7852597349) (lf 7852597349)) (node (lf 3375389) (lf 107763548586026) (lf 3375389) (lf 3375389))) (node (node (lf 1564823) (lf 9150359765465805717532) (lf 1564823) (lf 1564823)) (node (lf 12027736550504854511682) (lf 1080987069696573518) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 1080994218402152620) (lf 846770192460890120) (lf 1080994218402152620) (lf 1080994218402152620)) (node (lf 3359055) (lf 129755928952906) (lf 3359055) (lf 3359055)))) (node (node (node (lf 13356032135) (lf 102265520603152) (lf 936852083566051388) (lf 13356032135)) (node (lf 7315234829) (lf 1116985074618302504) (lf 7315234829) (lf 7315234829)) (node (lf 50033618214931) (lf 891794096455729172) (lf 50033618214931) (lf 50033618214931)) (node (lf 9150697582724241866934) (lf 801717705391882252) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 1204243) (lf 927843788759089210) (lf 1204243) (lf 1204243)) (node (lf 101717107957911) (lf 9150666019036560490540) (lf 101717107957911) (lf 101717107957911)) (node (lf 16846119123) (lf 16375513183) (lf 16846119123) (lf 16846119123)) (node (lf 2056415) (lf 801722104512135188) (lf 2056415) (lf 2056415))) (node (node (lf 14698127515) (lf 5100699664) (lf 14698127515) (lf 14698127515)) (node (lf 12953559227) (lf 8855392018564662329398) (lf 12953559227) (lf 12953559227)) (node (lf 6912794663) (lf 114355585351760) (lf 6912794663) (lf 6912794663)) (node (lf 3162407) (lf 101167015591986) (lf 3162407) (lf 3162407))) (node (node (lf 1466531) (lf 1008908581581832220) (lf 1466531) (lf 1466531)) (node (lf 1704132) (lf 1117024664016584816) (lf 1704132) (lf 1704132)) (node (lf 8855513644349823500462) (lf 882803388063301640) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3342675) (lf 134156257230956) (lf 3342675) (lf 3342675)))) (node (node (node (lf 10403029131) (lf 963859940924637212) (lf 1062957271447437380) (lf 10403029131)) (node (lf 11142328850567594819598) (lf 783720896652492844) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 8929188018558074372242) (lf 1004406082137194534) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 140754200461496) (lf 882782498684698636) (lf 140754200461496) (lf 140754200461496))) (node (node (lf 7748434236364146507923) (lf 131952334995532) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 66524816023607) (lf 9150539919346505515054) (lf 66524816023607) (lf 66524816023607)) (node (lf 778331) (lf 1099000916571226162) (lf 778331) (lf 778331)) (node (lf 17249018081) (lf 936830093333495828) (lf 17249018081) (lf 17249018081))) (node (node (lf 10537361557) (lf 963883575726948368) (lf 10537361557) (lf 10537361557)) (node (lf 1581121) (lf 1080969471202000960) (lf 1581121) (lf 1581121)) (node (lf 1925227) (lf 129749620686943) (lf 1925227) (lf 1925227)) (node (lf 3359035) (lf 115461069619256) (lf 3359035) (lf 3359035))) (node (node (lf 100616656707719) (lf 8855392004271011168284) (lf 100616656707719) (lf 100616656707719)) (node (lf 8634058124478159274122) (lf 122608700391432) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7986913395) (lf 909835981346619400) (lf 7986913395) (lf 7986913395)) (node (lf 3539291) (lf 9002902918560800620594) (lf 3539291) (lf 3539291))))) (node (node (node (node (lf 1204363) (lf 3482023) (lf 846777891995222072) (lf 1204363)) (node (lf 1384614) (lf 9150368779262130241576) (lf 1384614) (lf 1384614)) (node (lf 114912858300559) (lf 1004393985764278284) (lf 114912858300559) (lf 114912858300559)) (node (lf 66528305913909) (lf 6567707499954620760076) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 81000834017453136196747268) (lf 954857689941966892) (lf 945870277937086544) (lf 81000834017453136196747268)) (node (lf 1089971177395601554) (lf 837764093791649836) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 134704470319253) (lf 1098983323848310826) (lf 134704470319253) (lf 134704470319253)) (node (lf 16846266557) (lf 1062926485121859596) (lf 16846266557) (lf 16846266557))) (node (node (lf 5838659603) (lf 1116978477548142608) (lf 5838659603) (lf 5838659603)) (node (lf 67623924949035) (lf 1080969471201902644) (lf 67623924949035) (lf 67623924949035)) (node (lf 1990885) (lf 107759119622212) (lf 1990885) (lf 1990885)) (node (lf 3293453) (lf 7231970444888118886438) (lf 3293453) (lf 3293453))) (node (node (lf 778255) (lf 1008898685977034780) (lf 778255) (lf 778255)) (node (lf 1728707) (lf 981902372551442508) (lf 1728707) (lf 1728707)) (node (lf 13429734148749317144620) (lf 81369766199304) (lf 13429734148749317144620) (lf 13429734148749317144620)) (node (lf 3227975) (lf 134153572876356) (lf 3227975) (lf 3227975)))) (node (node (node (lf 13221601413) (lf 3342715) (lf 1062950674377801784) (lf 13221601413)) (node (lf 8633859947400709554314) (lf 864783492532666408) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 62127843418129) (lf 76972794044428) (lf 62127843418129) (lf 62127843418129)) (node (lf 8121147479) (lf 107761535320076) (lf 8121147479) (lf 8121147479))) (node (node (lf 13892706443) (lf 10939367476) (lf 13892706443) (lf 13892706443)) (node (lf 7852236853) (lf 8855364991469339918380) (lf 7852236853) (lf 7852236853)) (node (lf 1108007568553853078) (lf 14093639762) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 1007735) (lf 114359142055956) (lf 1007735) (lf 1007735))) (node (node (lf 12349259924) (lf 927836086473162768) (lf 12349259924) (lf 12349259924)) (node (lf 35738222026805) (lf 123159932780596) (lf 35738222026805) (lf 35738222026805)) (node (lf 7315693637) (lf 1098987173548294214) (lf 7315693637) (lf 7315693637)) (node (lf 3522845) (lf 11409227818) (lf 3522845) (lf 3522845))) (node (node (lf 1318945) (lf 837755296490618908) (lf 1318945) (lf 1318945)) (node (lf 98531217821735768159698950) (lf 1008923978502946900) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7584211023) (lf 12348489736) (lf 7584211023) (lf 7584211023)) (node (lf 3490127) (lf 13959495760) (lf 3490127) (lf 3490127)))) (node (node (node (lf 1188959098322862084) (lf 116559171977232) (lf 9002956967253887303740) (lf 1188959098322862084)) (node (lf 130303739125901) (lf 1008922876038512680) (lf 130303739125901) (lf 130303739125901)) (node (lf 102158438002440724053245970) (lf 1004418175557320724) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 66528306077753) (lf 7453313345080875483148) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 5570256915) (lf 1080966176089964602) (lf 5570256915) (lf 5570256915)) (node (lf 100617327796375) (lf 1116988373152989230) (lf 100617327796375) (lf 100617327796375)) (node (lf 138003407855819) (lf 882803389875388466) (lf 138003407855819) (lf 138003407855819)) (node (lf 2023615) (lf 7674692292762348781588) (lf 2023615) (lf 2023615))) (node (node (lf 14698111115) (lf 119852807651344) (lf 14698111115) (lf 14698111115)) (node (lf 12953559213) (lf 7822284280641524072506) (lf 12953559213) (lf 12953559213)) (node (lf 16577781927) (lf 122609640079442) (lf 16577781927) (lf 16577781927)) (node (lf 3244331) (lf 111062620389426) (lf 3244331) (lf 3244331))) (node (node (lf 1315106069726691332) (lf 8855301932278463594524) (lf 1315106069726691332) (lf 1315106069726691332)) (node (lf 99740291233317385855918146) (lf 122605478772744) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 13577380161132323242064) (lf 97863514603528) (lf 13577380161132323242064) (lf 13577380161132323242064)) (node (lf 3359063) (lf 7231970451485188653106) (lf 3359063) (lf 3359063)))) (node (node (node (lf 13624270987) (lf 774711505823563816) (lf 9002920943954426413126) (lf 13624270987)) (node (lf 131403384938639) (lf 864785690750517292) (lf 131403384938639) (lf 131403384938639)) (node (lf 48933972369477) (lf 1004413778718703654) (lf 48933972369477) (lf 48933972369477)) (node (lf 8255266907) (lf 891789697939456012) (lf 8255266907) (lf 8255266907))) (node (node (lf 29139004465157) (lf 123159128072270) (lf 29139004465157) (lf 29139004465157)) (node (lf 66524279119913) (lf 954863182198259764) (lf 66524279119913) (lf 66524279119913)) (node (lf 1827035) (lf 1098983324787834936) (lf 1827035) (lf 1827035)) (node (lf 17248821441) (lf 81370840498196) (lf 17248821441) (lf 17248821441))) (node (node (lf 10805813397) (lf 963886874261880848) (lf 10805813397) (lf 10805813397)) (node (lf 11806492703664705601568) (lf 8855392024062220468288) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 7181262891) (lf 666609712007053320) (lf 7181262891) (lf 7181262891)) (node (lf 3350935) (lf 134152767569976) (lf 3350935) (lf 3350935))) (node (node (lf 8486285992611741450374) (lf 6420241649148895789096) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 59928551710789) (lf 111057050353672) (lf 59928551710789) (lf 59928551710789)) (node (lf 8255332435) (lf 111056580591624) (lf 8255332435) (lf 8255332435)) (node (lf 3195235) (lf 909824988243640370) (lf 3195235) (lf 3195235)))))))
set_option maxRecDepth 524288 in
private def p29487 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xdcc88447ad80821eb28fbc097165947d62e585f0a3e7052c5a051f181d604623a1c743034147be07580e52306454a8f6c039074d47ae8ba83a68e671fe439981088eb720cc3ad51e9825204ea3f2c7fb0fc91dce4198772a3cf172c2f551e5824e0c5409f51e3838e04ea8f0c1550319477e31383a723bb1e5c41551db81b646e28ecc1cd0719475e8bb882aa3ab013c77d81fea3a7152c1d851d1839e05028e7c5a90b5e14c28e6c05707a509fe372827f037941d602b856107953bee06080bd00490e9e1c883a69dd30dcc325812705cd3b9e7748481091e122c7734ee99df612242428ee89df73bec248907488ef0e7c23b51cb825246ca8e4c1c3068605240b6473f8f1a1cfa8e3c16d04b205aa8e2c14f0d02114426851c38d160cd28e0c4c3170529962618a64a37f171c2e28530a37b0dcc09382e2906320cc41851bb87fe102c74751b9872200e40849175074d11de3098476a36f054c050818ca36b1bbc2d986b6a367140432883c7097d46c6771905f090e41327e5cf9f1d92121c7e5447781ea11da8d7c3d307ae106c1e551ad8296114426751ab873a1644298433786e20cda3b1c77f0ec546a60758478a34f13fc2808472a34b157c2ad86e4a34708c419a51a1873e03ac23b519f8d160cda898c6ef226146761cf8476a337154c02591998ae2018c8cbc80b0e331fe438c50e9824e0ba23b2d0e90ec9465605b827686730dc419c519386e21a2c19c51918b220214120428786ea0a1a8c7ce2f1c7a093c726518d8506462e2e985cf0a614626036822e8a13112c37d8508a30f0f5c1e9842107950e3e37f838ea30b1b4c3648674a30704a425e5181834606b409d517f80e608ba8bec53f07511e5e3fc8796a2f7068c0d68140a2f3037401b82c3091243f488251778ff21cca8bac7990e6b1dfc39a4b4f8ac22d3a8b9c10102d90e2e1b786ff03a20e2a8b8c6ff03a20e328b7c5c106da02dc13a516d86c21bcc1c650c1814243040278024a2d714f40168676a2d314f42d251678eba1d2a8b2c5fd091e036c084829322c71db43975161a0e61bb4372515f8736140c28083ca82871bfc0a1515d891e04228adc07304591db641d876c828713f40e88508827f04fc0d28142a2b303d423d42d186d60b428abc7150f21455601783a4a2a70e6c02880c50795454616a8b4ea29f01ec1f8514d8f02452e4228764a2930824753473990821ce28a3c1290281424687487b6a0e71a1c3428530a0d73c441048dc8815f16242eb40ab8156004405741ff83a607fa74bc07b07e52d3e0e98b4e9d0b3f041ff8fae9ce73a148398e7320d53a16742840107fe3a5a742d09108163a128a2c58d07e60fbc010868d0a61450e1b7838ea2830664068513f8296134a739c40307fe39ca89ec5c10bc144ee2e081e704ed10c628180c5086144e603d83f4a26f0d7c35b5135824e07341828140a2671a040a78322a2631714372512f89fe0dc434a86e4a25b184c07a829ea257180c29886470c75445e28c91170b49042e157849101b6042a894c53b03c1449e2ab804d077944960ef912380c244863a68715907a1c5233bc2bf04aa078a339c6770d9619ca88fc18b01594476409874ea237085c0ef51198e061e3a88bc80f10761ff2398c03304ae078a385c7950e161cc40825115814a05d40be81bca2270cb40de5111874a1694887c793102720bc409510d857e18a2885c70b105218a2884c65502660b9a3d3c7a710761e3a883c48901ba042a882c5450586078a881c655026612f2880c10b21ff1d4440b8730a1fb1d443858731021143ee0d087f310821d0a87cc5c90bdd43de0d381a5050e1b6c174470f80f202922d3c4fd0a11168e1ce870e8a1b169c28685a28be704dc09a81bc8bdb17b436685f28e1f164404283f28e0f14dc38a87190e0e1c3c413880b0c4e144c2b850f58d260cd2879c5110add039607380e5037943c625b865688631754218428586ea0a12877c5030baa10d2860c17502fa02840de80e503a6029c012817502fa4302868c1d721a13ce679e83cd1e7143b628184308f471fe43d150eb8d8e178442190e9908a20623cdc83b0f4d1c0e381879aa1cf1e6c41d88048f5b0e643d6475d90761d72872c6cd0daa1ada871c12903794386402882521b91f4e38587d2a1bf154c1dd48078e0e201a86ec5710a2618823cec7070f391f4632e8e4e8edf1eac41787d08ec31dbc3b050db8b4a1e9c41d880e8f5b153425383b085030dd4140476f8e1e1eb23abc83b0ead1d7e3b7882f0ebd1c9e2aa8570825f207c393412d825a04c4012412b825e04ac01250d9824a048c012438d86de0e3286bc0b701a52d3e02b820086ff0d9c1bf4a3781d20a7a518ca3105fa0bbc17d8a36946328c45a782f1149528c617982ff1461435671782571e85434e12b8e4e96bf0d145af50d181d2182414f5031838e40ae093814082af054c0ab83f4a04b40ac818840b204940ae20184012055410e2059042a19b1b44367817702fe06f2863c1d30a4a0a641014fdd9fba433486350cf9ca20ab473750cd85720a947f44fdd85623f72864c2b12191432e1568f58a18f431c7eec2bf054e3f72864c2bf1efd431e7ec82ad204543167c785db1f19430e02790c180a606f285fc307024e04fa85ec03f076142ee01e8118a17300b401b80331afd42de12c824f1c5d) (ReplayFast.packedGroup 6 0x18ea920c963017246b48b88b21139e2cb404b81c101a21c9439c924124b22c42920c1c1235a45c459080b9012e034439187b724821aec2dc85c3244a2b7c1a78a8f046248840d79192a4b305241a1816ea46b46b48b88b21012e07043759259244a066491a5259812e495c56f91ad22e22c840e0834f06862a3c5888231232606bc91085b90baa2ccc05c924123de034292bd1ad22e22c8437581c1016e17049149253231a0d3c3918595151e452c8b7822504c9495637e91d8a4a702dc0685251a35a493e37991d8a49b161c11e50e38a02438a925c1c501324892924c113021e0092923c6ff243948ce2329182a3e713948f99232a48b201c408523d812a48f290fc6eb243d490e14082870b9e0902920c41707b613945a0523f8eaa1e6291ec0b7044e03448b7923ba2961c8a91cc68107b6134a91bc0bb083148d690587890e7a070c919cb2d012e05ba918c6fd243b073490e522f8b6214c209cc1a7036a04e2916c643024212c2915c12705cd48062df9200a45302dc9125227807a029a912c37f240e0342911c5c1243d48861188284a43f482c41185dea43b0c348a1521b8fe21cda90cc14f0d020c9290bce3504ae3d4a8eac16f23aa034290ac1a7036a04ea3bac73d0ee945068a0816ea427072c2d35211886e050a907c5bf082d46b65a286f12359483688e85a48bc71b6c25f45dd8bc61aec2ee520b83864826375837ea40f1ca43c451ada35a13bc5a251ada35a2d12902c0f90275480e0938314827b049c09e52018172105a8ffc8170bc147f62028e3ea35b273c19e8963038213945968b41012e052c0b7873b8e7604bc0e785a7086e11148d680d090471e2c41151fb8b7e17823fbc72b0fed47be3db8722a3bf172c1424fcb8baa0a12773cee71f954756097873aa38b1f4c3ca51af822a04ea1c7c36f071d46b605c8b32a3471c343a25195839a450a3ffc1a10ffd463606885df22fb1cac411515d8a86477a8adc3c1097d455605c80d2a28b0264596513f9b0637441288db4a263392c7e982511e8144562e58282a22303d430982a0a21b003c00d8118a20b0dd48f750c1807a430213fc37504fd43de01e9114a1d30e748d750e18722444286ec53721b9437e1b990e8a1af0dd48c6484b8a6e4382424c1d323a9211e27b91ac908b00ac8ae48438a8a4432420c4f723891a1e3439130907f0db48ca483d86ea468a41dc39122f920ce1c89154905f15fc8ad482989ee44fa40fc1a921ed20761c990de8ff700dc88247f9873a4512085c03902151fd6323866e87030d9c1c0427586da09d21f3c39507cd1e360e290d6876f0e4c1db43bd87260ef2169c36b05a509de1b6827687c70e541f142cf86d60b3a1bec36706f90dee1b3837a86f30d9c1bc43a587220e921d1c39107450ea61c883a888bf0e5c22f43b987260ee21ddc39307750efe1c983be88b70e5c22d4463872e118a22ec39708b9133e27b84ce89a713dc269441789f6105a396c78d0e591e2e3c6878a8ed71e343b5472b8f1a1caa0d0c7fb03411cf63fd873c8f671fec3d947bf8ff61efa3bfc7fb0fe91ca63fd8728801b1dfc00647558efe1d52390c77f0e411c6e3bf871a8e1b1fe438647ed8ff21fb23e5c7f90f951c7e3fc871e8fab1fe43ea4817903e20723dec81f0f791dc641987708fc720cc3f140e39082038a3f9c8410fe51de642087788ffb21143fe4711908a1c423f8c8450fe11f7e42287de8f6f21143db4777908a1dda401c81710511fae40b87ea8efb205c3be47c7905e1f1a3d5c82f0f551c76417871c8fd320f43f447c5907a1f123a4c83b0e911c0641d87008f9b20ec3e646c790921b1a400c8470d8d1ffe42586c68ffb210c3634683907e1a0a28cc7ff0a311d263fe85188e8f200c28c4745900214620d0c74703411d063a281a08e5b1d240d047118e820682071c72d01c50036388800c8e1b1c3400647098e120032382c70500191c06380800c8cef14f433b51f98082128c1d8432186d20c82191c36906450c961b4832489a313dc26844af89f212ba259c4f9096512c627c84b0882b13ec20a441989f610621f0c39507c10f961ca83e487bf0e541ef4461872e11828e9c39923a5470e1b891c28a1313f4284438f83a20e3a85ec3992179460e2809182a35707548d5519f86e2467a8d4c39f235145462b09150a2ff15fc8bf514f873a453a8acc61322b144e61ce91388e631504398513386d244ca74bc39d1d2d449e1c99126a1eb0dc487a428386ea0a0a144c375051110d628184348477075411d423f83aa08fa11ec1d504790ec61cc83b087ef0e741fb43f1873a0fc21f7c39d07dd28de0eb8a36885f140c217442d8a0610b2219c50308650b961b982e485d30dcc17442eb86e60baa239c39f08e50cee1b8833a866b0dc419a420183a608020fec1d303f9080e0e9820284830754120429b83ae0a6a14fc1d7053d11ee1cf847a88eb0e7c23a41fb83a607ea260c501098112fe28084be897b140425e42e386e60b8a173c37305cd0a8e0eb82a2853b075c14e42a183ae0a82121c1d504850f2e1cd83ca87e70e741f943f5873a0fd223cc39f08f112e628084b88977140425d438986de0e221c3c36f070d138e27f84e282af0e740ab5075873641d2774c30b1dd1469e1cf91a6a32307548c8516d839245b2881c501220544b60eb912ca213)) (q (ReplayFast.packedGroup 6 0x3264208857b07e63252609c74b181f00b4156912897db154c1c98bec97f30fec2d04bed8e061d2440e857f0afa10441f98d4e97c730646098bf9181e2f8c5f6857d0726154c12585fd055a1d243a581dc8a3314642b85359a69a077a9abc71900c54d4e2be8748a6a300b48cd51d79a6e338469f802d0bfa0ab432e8627261244a20d4c1a918e10f7600983b083534d0c0db81a9027601041d883d5086e0f72422c0db055e4d1c8eb8844a69f0dc41b99320a68f14dc15793469ae70ef4289845e99cf1f4c3d04c078a76499c89443dd8dbe4d0c0db83710da206a41b9836f028204ec3d6849d0cde4a8418a820526a2339c60783dd180d339e02593531ada35cc67382ad005a4d3a9a9c02d0096018c38a874d26a635e467693558a8a0ab40f053538096018c38987030aa64d241de84ad1ad14d4636886df0cde4d4469743dd98320f745f653519a6e338469f83dd8cba0ab41ee534fa2524d368908062a69744840ef53498a6e19748cd531781b60aac98b53478bfa4cba3eac7d50ea54d16380871300c53396255919d19c91c363868752a6870dcc1ba93418ac2015c101533f8b0a44e299ec019014d4cee03787530e3e027a99cc41b0b454cde2a983b6a66b135489c533380e615fc1f2533180de027a997c65d091e189a996c54d2659188e3a888030c454cb625090bca6570dc41b980f50c260a8a994c8130b3d4c661b8837526314c9e1b8837524994c960849323a3ae189a990c60905394c7e87683caa63b061c85d531b8cba1cea98cc07904754c5e08490ff22514c562a9804b07794c4e01b930ca6231b4436f8674a61f1804070845ea61b43f40f0530b83c6189c984c8030ea14c1e97d8314a60b17f4313530394520bd458b5301836e06a40a052ff8c0e46a297ec1b7035204ea97dc6d10dbe19ba97cc5c10bbd4bde3759225838a489291fd23f03bd4bd60ea81d3050549ae308926a859f190414682f3059d4a2e0128efb25154bce01b81da82df025c0e0816ea5e30a14143823503ea14c2977c5a7034e43b2976c44d07ad4bae8c192e98d961b6c2f552e7839a0e1a972c06322420782971c6ed0c6a19c2903d20707014b7e321812105a50c3e18792dea5c3151c1d352df8df2450a96ecdbf042e3dea96dc64105a54b6612b8e4aa083095c71d503fa08240fc33090b4a08319743319040a5af026c72652d584aa3f4a8fdc56b23f54b4e7e782571c914b4609984c0a59f434c7eb52cd8c7e199a077c0f301de06f283bd0971d3e100483b52cb88ca12e2964c01901594b1e1b8815503794b160aa8338a58717540628432a3bb477431052c19c7a092479a529982424a6295fc3412433089c90c52bb864a4aec1bf52bd864a4aee3bc8782a57301e495bc587047d49f61ad927ca5674acc4c752b582aa467a959cbd7087e2e9a958c6090c754abe0e2916f0dd6452c3c08380a55b052c8b952918d024a428a0c1c10e521cf48a041f9818207e414352ab8222045c01247418e8203420f7c04903dd4a6e2ea929aa5530a040da82eaa54f0ab46e952a585c6193c15052a3851a44ca950c0e905354a7e09984bea53b0a347ac529b818a0a1a948c22722de4a4419252998c860b4294bc43123222d1294ac72d0f8147be8f780d2a5270c0c8a192518d961b34928477b8e7a1dea948c7790ecd4a3e01e870ea51b00f4052528b84660a12944c12922b514664038518a3e707c414182810db647ca928c1f1050e47ce0da82e89f9705341914b4784622d160628fca966702743908798965b201c3c8496383ca088239dc963165a0f7421f8b47168a1cec0e58508964300fc8e9468f86e21a3a547c3c10859273e8328ee10922411a39dc96307ba4944596843f168e10ec59985c9168a1bec59089cf086e1cec1a78a8f0b6617a239dc3dd12c649445968b45087e2d1c37d89cf012e2c840e1873b23e54a1e1e2842ea50b43640a04e859d0a3e52941c51d248314a431d4297846e0a5a91ac3c1079d47de1bf91ad82de2d0639e8788962302e406843dd92c648d48d6925116420f745478f87069e0d044e78b1102aa464c5a0807923ee08fc92092638b96495e37785f0a48348d41ee8a8f24a22c844b191ad1f0e0d3c4e78341162205548c98b4123ee01e45a38b2d0152166c013803f007a3f046e48f951d7e16dc2a385491f7e3f0c10b91290922484e91f83a6a3ef161c8a2c2551f812d0691a8a8f228a39121eec3dd246a2d1456fc6f12425203e0e3818c87bb273c12292511642258c9319235235a3e1c1a18b1123ee02249208adf04623cf48c981af02c205741428b410b72172c2e785d5168e0fdc59986eb1f5e02e41ee917f07b603448c6875d0e52203c41085a50a6a1782920c963139e48d48fb8089168a1bc492b8b470b6617bc2e49240a3ef48d44e791f71c890a5e14b8024a50305848c9527f825212fa3a0c12f0e811ee63f987b8a4fb05548c9527b87660f4a40ac721102949e61ed92778f6e105a91ad235168949d61188262a4e7089c79a527188023e72937c64d0dc949b61ed85c3082d1a3e347833724d7183437252698b8609d2933c57124cb201c3a65263a35a07145909171168948d62779234a4c3163c12146938d260ce292fc1c7028149762ca8268a4b702dc2e0918ca46b2d1459689cf12c648d45a384492483490459952598c06) (ReplayFast.packedGroup 6 0x33346a38c8f08aa31ac62583f72786359a625c5010a0615542a98c8687ef35f41fb8c9d0a7613fc2818c4b0aee0fba6bec3f7193a00cc3a5911b182d312e1cb875d0e92462430085fb062e33cc9eb8d7c88ab1154625445785aa07ea22acc8f0afa01b465c83f71a8e32740198ccd0a76022413384ff0a064f0c1f883ef19820064291851d22be32d42a98455081647e46584455872e140427f850315662ab45588457076a11548d14c8f99720fdc6474c9d84ae092464e4d47a74a32e2669c4fd09fe4faa65cd3b11a8e00cc666853b1972334c12b93e1080615ec90653e1a2362faa6a3c033199a14ec9e38cb11a8e1e643aa86b519564fbc9edc253057e4f6a6a3d3e50d5e4f846a38d53090a0e9a9f7c6af19b14fb62528cd8a7d7062427953e98aaa012410881eca23714ec88d4d3d8a76077a643cd3d20ea321a9f3c58704814f9624c93aca7c715fc3a453e188020e9228cc65d0a31349e28085030aaa154c63f90751a4d4a5694a84169a271efc20b4c7b8a02140c2aa855318f641d468953dfa0ea0f4a8ccc049233134ce2808503190641d46994d418a02140c64490751a814f7602091d2a7b714ec9ecc03303c54f5e30493d581d20a829e9d0d119e54f4616a90d0a6bb151c9ae53cf8e061f3422f845d0a260f6c1db53cd88aa1d22384c7d30e114f2e3d583e2a7931b5c36784fd09fe13cc0c586b687bb147c1ee481d837206ac3d6813a8e8f20743a353c78a9647e29e2c49d27594f0e28084ff0a060fc41f7801f0a5211ea1fbc4ff0a0602142c883f6a783182415053bf8a3a0ec29dec8030c414eee28084ff22b14ee61938364a4d302ec93453b7837206ac0a053b5898e4ece3f48790a76306e40d5813aa75f1bac2df81c5087a47fe8ff838086f71bac1bd51ffa3fe1e1a9a5d34b00cd4eb628084ff2755469e30391a6a75703ac23a510b874e442c3ca5159873e45629d4c2c303c14e9e6189075183d4e9627f8503274716141f753a18a160e9a9cfc1cd0622450a9cac6f50ce94cbe18382e8a2c7036c2fe82af0212458c14a4b2d87462cb42b7420f8cc6083c2b850c785aa431c14f51078a6e4cba415c027273e374c88393950a8a11f416185fb0e6620aa9cfc04101ba365a9cec2570ff54e6e15682c31b314e2e129938aa20344043985399864e0b5414d5107a20e4e529cbc2bf04a6078a9cac0411b2d441e8838dd2a72319742625107891217ec01382c30a8a4e549c89106a72b12242fd8545058618a441687550ff6026c59253938b0e16da9c8d177105720ac314538f8ca214c29c6c52504014e2e15e81672202078a9c4c58507e54e1e32e8620a70b08fc9c1c52303fd4e062c883f4a6ff49940ef537d86c609b29bdc06f080602729bcd20d03bd2fe62bd85db17f10f8e037857b07c54dde3e688250c514dd62a9804b07754dce2be825123114dc616a8200a6df1a2c35b41ef8aaa07ba9b6c5530ae14dae2ed856e87c7100c1f1536985aa0a7a87ed0fd0e614d9e09484baa6cb102c1d252d18caa4b429aec03b03c5436e037857b0806436c1f1532b806600b46c35323807a0464983c01f015947de26a91a88ccf1ba41be8cbd0ccd476e00f80a89ad315142fe81e105261db43a54d29838647da005c00b052933fe3748667070232f63c58838993f1ba41c042a385160a8c2a38545193d0a8e65693511846311c151865923b64cac1618491007632f4122935d0ff532f60558cbd02ca17ec991910685474cac151848709224d3c6b442a3807634a498382a3058607843a9917719fe0594086530d803202a267fc37106e64d8c14d42a3a60e00ec1518cff26194d8e009801f014d33fe1b88373056e33fa983d307035134a68ed837106e634a42fa829c9a530dcc1b78315058600ec1028d288547035c1514cffa64233fa9b0c01f0535476e1b8837323b54d769ae8cbca6bf06a41048be6a6bb122406e90fca6b712249abc5fb0c514d461b8837325414c1e1038ca4a5e714a414e51db853a182466a51d784ae077a88ed11d0b4135ee38183ba9af3154c2b74d6da2424bca64ccc9903c134be0c280ac854703741b8837326560a8c3048d6898e30ae40f047458f461d12047c08f0e01306660c880a835306a46978c709ac312448ed4d4f806e084c9724d3f8a4a07f2697d34307a533d630380eb093e4672672cd2f19ca0a9c3578cf49a1f11f41d34cf58d6a343a672cce50d5e33d269bc37306de4c1a697cce5055a328a694c1e122161d42691d21303c133be2cb874899db012c0314ce586e20dcc1ba8ce1853a0a6c2928cdd8036080a64fc37106e6348c9908cdc99331d4c3cb83a4992b01140314be397c60e92648c5230405306602593569827012c9a64bed8b2202141214be38f32207638d8062835331c49a1837106e60dd40d4851b0a66147428f854d0a9607f41018205008a006400d824305462f8c1d5881d1a7e35e467a8d7b193e0e4c2a9802d0afa092c0ef874b0e061d241de8601095646746b4481d86e20dcc1518375048620746708ced192233bc1c98553005a15f412581df0e961c0c3a483bd0bf6339240ec37106e60a8c0db86df103a12fc8ce8bed1826475c2408d28982719749a84bed8bfa34dc6b0802d055a12b424080e103c21f5422f481d9a5e35b41c985fd06e20dd4121855318261c0c3a48bed103a))) (q (q (ReplayFast.packedGroup 6 0x41d48a98280a807014c100540180f602a29ffd11105d54ff602b81fea7d3455c0334759a7d201243ac871900c94fd602993f4865b06bc1968280a7f70ca415053f98d9a1b6c33a53e3a39a080254dd3e315360bbc55553f7864e32029fac2db04014fce2018416a7e31dcc96f53ef839e169a9f5c78f24871c0c1de432d865a020492153e385e60bf454853e189e202aa9e6c5d508994f2632f90b2a78b062c05553c38d9a1b6c33752c983e24b229ddc02f00c2455c41953ad9cca0ffc73153a7880239b2991c187264541ee83d909d08023a929d2c0ed053d4e7e20e8e969ac30abc6b0538b8af64382149c0db05254dae13d823ca183074c86051018066440287ec03321f94a2e97a928aa5e3462c97850e18a7e43829adc53d0c414d4e29a936aa69b0b049ad4d69855a35a2997c03327154c5e01b93169a9f0adc6a7532ba5b23f4a911c6eb244548a60e29228a2cb0abc8b2531b8916457a618c53b1861475e01991d698df00dc637530f8a7247b25fcc53517f149b605d926ca473053c91c5303838a494a89dc36d227546be2a391aea5ff1bf48a152e5869e482a88dc02d223507be10881eea593049c99752b980764caa94fc1cf228d483612f92b8a40b127c97f51af80760e9200bc015002e46fa8d3c539106546662be822ca2cf12341d3515f8a860e9a7fbc4d507e93bce07281189d9b195494f4d6784624a026afc07900ea0a126a9c01f002606040534d4b838e46ba6a0c6db0daa18548df405180a206f2697cd2f055a0aac7794d2f9d9a0b0c7fb4d2d9a5a405c1618ed69a5b0ab41558f029a4f469486182009a1f49ac1504ce383a60e6c2b0907299430cfc1a189ca93930cfc1a189c8858b0a3416245cd8b9a14c264bc6d521d9325605c843d191316fc20c4c83810613741fa4c8180f2090263fc6ed0cdd303e37c939e852717f4149481d903a303a63ec7cd08bd31ee256930e98ef036c15591b898eb18249b44c6f856e0782635d30315fd312e00083a6981f49ec36b4bfd96424f225f2c7fb1457459c417488f887229623d1d3750f461d4a36bc5010a0632d483a8c728aa303a408c45198a9a42f2114c185251907ae2aa855317c2085c36b85530aaa07ac60782ab0aa215542a9851918fa07ac60786d70a160fdc9d88229005a0a9c4478be5048a1d4c0ef41eb837206ac0a081b9035648142a985550a1615441fb93b103d608a4625802d1456350486882d518fa2f943a981df048a09544474be58aa21c645f24a2b805a15542a98c6b17fa1b5c28585130aa2197451581df277a1d42515c2bf048a28aa607c5010a06303a36bc5530aaa1b5c6994c31842e078236bc5550aa630c436b8d40986320746184c43806e0422618cc7b17fa154c2aa850b1a46085c5f04c1f830e13ca5fec5530aaa11f46188d41234e307c5fe847f18f530c62a9855509022ff49f293b0983f11f42a98555234e2ff424183f7265a08a2607cce320ea31d25fec5010a06320483a8d2c97cb32548af4be18a02140c5fe907517c11b5e30b85530aaa1b3c36e86d694574ec41fb8229196a223e01e85010a0641d48af8c77003234ba36bc66f263634ca28ac217181d07ae0f586af27620fdc66684ff0aa2145428585550aa63504114933f1a4e223c63e8c7522be011400c8d7d17c200b4607874b0ea61e5c36b8c6f00e61c040708c81278a4eb46878c7a8daf00f436b81b30b0e097c120870f030a0cda447cccd0a33140428190750aa632d2114c5010a064e9a0f5c3f7199a140428181eb0aaa154c9d38ccd03d6155435785531a8215449d886cf0dba00f428c888f04c20614337822918fa4b248af488f8a761b5c0d9833925420b5463e8c6f18ee457c12382bf008a35f45f081dd0a5b00b49a64519807a097c0f6c079015107ae66693b10d5e0fdc0f58c430a32322410584ff267e354c9dd8d6b072e14ec60d802d0092018c38987150eae1d340f681ef03be09bc1638245146e4ae42fa93e31941146627f933f1aa64eec6b58397199a14ec0f282d50a32350451b8ca10bea15fc3a48c1b0e26085c0168cec83d71abc36786dd03d619bc114d3b105aa4a84281850120ea1b5c0d98229067214b41308747830a02aa296c3f7199a2f6c2968c3084534ec416a92a10a06140483a83f7199a0c9c28c8c31045214b610b802d269230f228cc2d5146e14a412f852d257107ae9d886af07ee333436786dd0cde307c5158d7d03d6161c95c807904de0904193920d045200b4024806303da1d5c3894229981646645f941eb89fe4cfc666853b277607ac6408c7f18de320c1cb85fb0afe14620f5c4ff267e333429d93bb03d6197464b8d4b1abe302c1ca857f0bf600b4024874683d74eec666850109fe15c440288090eae200c6b382c7060e07bc0f58a1514d229bc4478be5180a08a49e64d6781d21b5c0d98a37254217d419c8185217611f43104c1f8a76307c61e8bdb041619746b34a2b999a13fc99f82611afa087c65582bf09fe140c512873b1456289c32e83db1a95483663b8c8323330afc98d4d238076348a296c07904820c9c01e80e903ae1b3c0d586dd05aa28dc1c6852d004a07cc3378314a313061485d4d7d841631ca6b3c02d2331351e38d87a4997301249724c9d85aa0a72647c53526a5321e24b91a698d715542a98d3288ab007c08c43f79972) (ReplayFast.packedGroup 6 0x1b5436485eaa21346cc884413382663b34881939f27fd532636486d30cdd43168628f86a5771b4c34c8c7e84eb049c175418f8682089c37585c1031e09d40c981992575063e3b3914b0ef21e04192818f24111da63df8768a98f073c086c6f70b4d041e0868005020d1c3638681da9ce70e6c7395467892244828b3c02b22cd4d3629e934ca86b17948d153fd8dce519a91bc64d2869170e2e19236a6d7162c9b5531b805e4c6a618c02d1861475e2a091d697fb4cb45fe44678c9a119a174c65505d14e7e2b093fca56b16249cf529586b64ad28c3c4fb25291cce06e87329cf7521c8c34e738ab214c2738ce731cf6101420483fb1ce1443e2ea839d298e518a86ad10f074539b6a4586610cc63f52718ce311cd942dea5e90d504923932837d4ab1d1b122c2468ec89c6342dc7184e7b9cf60ff4203906e9cf739ec1fc8e8ca98f00848c54e3184ae092c71854c5a61218aa7a4c2491e9132662a3803b1931530e5b7834f13c5223e538888f14a553061248be49e5b082c7854427884e3cb2a5fc1c32371484e90982f506022d6a2adc55b03f946e68dc94909e3b3c746df54bd84964352a5dcfd31ea7085c6e84f2d9ea6092474f4e1788120fec7444db19b623cb41048e169b63085c1058db08baf156421085d6a91b46e49045213970e0be45a651b9904652324d7caa5135e0d0c5504e2d841238b28d1c54b20a5013602691a29b0336041058d90a2434d742a3803b242537a606e8487237136be016805f2242078a6d4c5451fad081ea5d8da9042a081c6d74da99b5237a2a5dc2131e3b085c1048f1ca0f314ec2a0854720f152e62ad81fea96f3f5c2488ec69b53082c6d454b58aaa52ce1058c06a96315142a38f9ea95f17f43144f3f9e7e092c7e754ad9fa2124476154ab9f3e3e642478eb8a95352a46d38dcea953085c1048f14a60f08546e74f2180264c1a6d3c2170416369a6d5cf211bda082c6d54f218412085c79054a79b9a082478954a59f82092c79e54a39e82091c7c654a19b9a085c7e654958686525290bc02303ae470c0b144278496485a057c427015d4fa6419802f27d13c3e02580491e1d51ce3099472a93f15040f0549984ae3912a4bd499292d52767a0824b1fa5526e1fd84051f25526612a82471e85093612690b71e85525e79a824b1f1d52560a48d289e9b095c7354e6d9cda09247a6549381de11d2056c015004202b2a48c6eb0701523e7248f991f6610046d2c5471b4935a606d8d68a91b1bac2ef548b9ef23f3432f8fd0a9131afc192543fa38650fc8cf548787360e641e9548581ea12a2a41c23106b20992a37c1cf0d9a1b6ca37547d829251f23bdc34722661dec9565481835a06d404390d8a8d3162420e83eea057073c183902a8dc31b8c370858b048651a403e81bc832f065c191539b81f204fa84ccea10806426291cd39b2471344e6898788a8ff0754131547d82de2dd2a3dc43b176d4b3665e92cc9df30af477c54798b6a14c2a3bc3c11d9951d609391d0a8e703d423c51378daa1b3489b5471888a4fbaa37d27f0842169a2e8c6db0ba21732a36c0150042029a99ec00f267950ae36a86db28554fee37186e10db60bac0de93fb1cbf1b8c37080ed1cbd51ae375837ca8534f04a14546981025192827ce69209e10048234eeb8ab20f2a5b1c4011dd5277e304829e939b273458f8b63068e277aa33c6e9170944960169124a8cb162c12151ad83aa099a8c3d1870ab20f4a580c63f16012c3e0e1834d288e2d040b449d983860d348d69446939b27644e68343161d27661a6833f13b1515637186d50dc21b34a2a54638b120fcaa30c07700ea06f2196c6e30dc209ec13e832ca2271b8c370944f285a444aa2fc00f0022031aa2ec0f106520a6aa2dc58b047d51661469298a8af02040de5455a34a080aa29c2a105d551462c48e96a89f162c11e52a983aa074c0eb92a8903f173c2e986db073e207c8c581d305d551361a692aca8971efc3c4544981d24c72a23c1c3069a0df2a22c46d2305510e22585eca883149429485d6900313ec91c86811001269e4d389a5068629f24d3c34d067e269aa1fc15d047d50f60d1838ca2e705241a39172a74f074c0eb82e4a04b04cc81251b3a222440a812d1b3204920063f98800a24700b4891911aa0a716042db45d1878250d22e6c5d10b99412e82993a7209550ee0e8830e9c53187c08080971c514a4e09982eb2206207e0eb839f0c2614c2181c303252607c440f543985fa2802a1bc6070c75119e2339182a86b119c25c543388ce440a284c1cf0a1150c61838202a85f031c0de542d80fa08fa936d2390f7249b2a15c4e3035a1302a14d1110951509e193823ca84b007c00d80c6a8470744284542182660baa709c4031c25507e09084ae8e2b351c030470580c21c54382432d865a06f2a0ec553180d506e19881bca04b3b341e085d69cbf03c40de4e5da04a398472e83ff1cbd50664da834d1519505e70b8e01080636429a5c02d269520ee1ff883aa82b05840ac8478945728ac0ef5413805a446c025912285d304cc1744da580763692994d3290e9d504684d8ea3080241e2a07ceff0556404aa06c0f127f54e6e3f987829bc303bc23c4da5a47e46ba6d1cda3055637820b9d39b1b4a0aac6f1417182e2063c0b9540b806e077aa04c0971411501e24c931ca80b)) (q (ReplayFast.packedGroup 6 0x125485e459d9812335c00185370b390e8e29b84052a5e0e8c3e28791106630221f0d33717f5000e66b85370396000c66887d507c20ec459093dd004e30ec60e8bd90586085c32e848f0e0e018c004931287c3335c0e5847d23f20f823eac003039647e43ea4975aa42549a3eac00319ae1f5423e83e192ea25fc6148c61092a4ecc1f08d5c92ff11f43f387ef0f9a1d54a938495276631724bac47d181230a424a87e72a62300a3eac00319a21f540e58cd707622a3c5de8975019a02646048bdd18521fec3aa87ee92eb13e44ba83c112fd25d627d8974977b0ff40088bab019a2ef49c48d49091e31625dec4f90782262427b84f909ca261a5d5cc09091e2f72547c4f709f22a3c5d084e5173d2a3e27d84f707822e3c2728b8c8fab10dc1ea47c38eaa4eca1f0c7d52a4d000e66b8537195e000c1f084070f850f86657800319ae0f8424295270f9e1fa49c88d7087c314dc1f08d5107f21f0e1d18d7087c30f646b285372a521354294952d18d200e46828d708007335c00187c3080e2a3c1f08cb71756161465f4bab8a6e00eca954a8f87c232dc21b8a8f18721214a9387cf0fd230a461d4a8f8a6e135461d848b1a0a2eac01c849918391f0e66b85372a350f8629b83f907c2097c01d83a50f1e1e6c0398c8c87c314dc1fc83e1088700d45de87a70749000e66b81cb0006101c1fc8c25088614dc01d8d051a91110e29b84f5073a161499f8e9728020054013803d2a564bf45e8933509f2317427284e909222efa001c1cb19ae13ec27c84372a66000c22184410bb216dc829858527b602ac3e1809513c22a3c4f24c6f89d62e8a3e1c53707c30e8c61d40038a6e0e8c27d84f70f861f143cd8791074a009c001803507c23524a008c3a80e713ec27b80730afe0f9a610c4fb09ee13e45e583c117692f462db85c90dde1a24372864d271d2edea9d8752902314dc2478037058630a43f387ef0fd21c0c3aa8827266e31bc0f093471a2233e4102820b18f11f2e29185b68f5351cc674459d842e176c27d84410f8a1f2c408880b0ade14442ce450d89f60fec1ef84410f8a1ea20e5cc210a9610dc66285ed1996335c32e8c212a6e176c286851b09f613e421b81cb179e53745db41cb807e0f545e893c3021a1bdc0d381cb0cde029c99e864900f64c7a5e8c4fb09f22eeca6e8bd0a9c71bdca71553d8e064cdc698553b8fda1322a9bc54b19a14e4632e84f9099130a627c93908a1b152c28685db19a11436a9b854b0a6613eca9d84410f96202c2868c151ae2085c32e85748a1b1434614553b99a21024614d49f057e0b0c6148189183954e632e84c8aa6f152c29995371882176c1d59539008230745ec82c3042e54ec61855399882176ca9c949f97b200b410b949f2a771d3440385750cba30eaa9cc2c3183a0ab408c80e9184d54de2a58cd10a1b13ec2ed840904ae11043e288110a1954d62518550aa6713ec27c8ab1246a2ab2638c21518e130866108caeaa631f34a93552f89f610142ed84409a0b13e4245865d1a0a0e9aa8dc3a319894ece1618c30874713e4245865d074634169d984c49843332c66b854f1a0a546c1fc86b50a6600eca95851f196e54bc61c8c2909aa0afca969381183a30842488247224154be299803b2a56147465fd335197d546e21b85b527b602ac61253db89ee13ac56f8ba29a0b14cc01d952b080e0e943c787990e061e6c3aa933727b62ef465b86b509f613dc27c8d051a0613545c683c1173d2ef627d84f72a352eae27d84f709f22eac91a8bbcaa5b12648d4552b890a0e9c8e29526aa5331046a893351ac9549e27b84f90bf6116a63cccdf22a231e2a92c4c700961f9c38183b8aa4713e424184c72a3254863e687e6aa3f4cdc264951d8fd61e821efc4fb09ee15ec1ef533789f613e499b4c6f842a31baa8dc06f07c1546627b84f901ba1172a8bc64923051f1e02583b8829b13ec3e340718eba01c4117814d0e01545626c847908ea544e326927eaa2300a4030550d8e965432a87c7a50e061d54a86c8052236166c6bc459f8a7a167aa85c43d16615426a278bed21d9541e31686330b9954161b9864b0dc948be2d5922ea70302149c051db8026476aa81c015004202a2861d0c304055406a8089350136245aa80c09701322692a7fc651097d53f6935829ca9f70d7c8b854f9889e1342985c545261553de12d80aaa9eb052c0b754f38c1e182c37254f18c9a1b9430784c0a9df4e242d180bd05091f1e8d787c708811dee146877a8f8f1f1c3c946058c0a180c37252cd838a1ba49668380a9db1a2c19d54eb8c8e191429854798b5a51e2a74c5bf087a177a903c1c5240d539e81b903d090a40a2099c6550265539618590dea9c7192433754e18c92537e1e0915b036a10ca903d20701a50a3e14782d0a9bb0f041ea513d8c6a31fa89dc3c125851d962b586e7016e44f43b2913aa9b70c4494f54d98d861782a6bc02107e953563168c7ea9a7126c1d844718c9212fa033c47109c50196033800100c953462ae86e482a7044c08783751df606f40a99248a99f074c14454cd838a5232a56c1c506fd52ae90380d0a1ff00dc0f08103a1fe040a5afcb5f29562a1419f8aa0a9570d2c1a08b0896bf2a945af8b16a0df41bca5694aaa99710f497b53ff8b1a0fba0cbc7850f021dcc3bb819705a146ce1af924e8d93) (ReplayFast.packedGroup 6 0x385e26a92049bc314a423c4d0586be0e32674c28d1fb1339e280926e99a310f4a464cbf8a9216da65ec09b1a51325e1a6873a864305241904c798bf603749924c41894230fe2a683b0832712dc1e540d58a8a4e5a067c0cf03260352613c6e70f0a1e1c418881729b219a2610c0b9299530760e28bd5817247bc64a4bd18686482c0a492bc86471afc1914bcf86be4b9a5e6c0c529e637825e5c23b00fa515a5dac1c1247911ce26b8472973f15ac10d4b338b0a0fd2587c1d5216e226a4c3c47f09163a72483c9071c2e42342018e92920f428c74f83fd212d24160ea94ce9203440c5a742e99d9a4e7c1744833a37e17aa04fc03102ce027a408c541223a475a3f9c5550add16962be85a48fc32ccc4194637895a4c52317c0790451189e06e848909eb17ec23044bf807e029a237c75d045910ce29d8217223649949b643e9839e04ea1e7c6fd0bd50f26956921b10810e7e05b8740836f1fcc3f0419b8c6e18bc298414da37e17c2001ca8f000504b604b8b8c800706dc27d84f7176a13e45d980030c9248cc27d81b709f22ecc001864909ee2ed41cf8437230611bc09683d700820462096c4fb036e2eb427c84fb036e2ecc094839f13e204ec09f8b31039a04045bd819b12f5000e27c84fb036e2ecc0a68003079204b40d6863b0c0e180c25e412d829a06dc27d84f7176a240447f84f9176604b41e3859d07d2138c1e780110792000c92083f287d3000c1e4814d286d0f3e1e4814d086e0ec41eb43c9800610dc25083d682bf057c610412d836e13ec27c8bb3000604b43038603097104b60db84fb029a240447f84f9176613dc5da8003079204b409484710c7504b61d6812c879310dc1e8439f89f606dc1cec4f709d62ed20e5c07f07e506ee09491e2829b06ec00185490a9a14740db84fb1d2e05345c780030a921534483414d988230fc61685db029906ee0db84fb07922e3a0dbc1b7037610dc1cc41bb89f206ec0db8ba10dde20420ddc6f1036f000c21b8433173e06ec3038603039606dc5e684bc836f000c30384f5130e06da0ddcb9f000610dc0dd854d2469072e21b8bcb173e135458741bb886e2e7c5e581cb08660f3c27a81bb120a119458741cb873e0e741cd8626837717340e58bd10b3a14c41f490ed037612fc3724bcb973e10cc1e7800309ee10dc5e18497161d2e7e1e7843309f22efc27b84e917952c3e1e08b9e879f10dc9f783ce920f10242038d20879f13e41e7843700062e8435790f910232f3c21f89888337066c35e82ed161e03345ee45d182c21a5419b438986220e22260c4f909ee13ac5e5446b9aca121c6904433886e4fba1e7c4370866069c0da846b079e169c27b8bd508db19248ad43cf886606d423e8003086e19641e083cf24b2456a235c43308d611b42608437097e135421643cf8a9a0f3a26fccbd0cc913062358437086611b45cf84bf8da612d4408446d837606d427a84370dca0f0426084df085911ae21981b50db610ac25f4405925e10fc538414d880a0532234c607230510ce21b8469078210ca0dbc6050c0e180c0db84bc8793000c2a4854d079235441fc8d2088d31b6c94443c987f6101468a43998d9a1b2ca6f41cb8a4a149c1e48bd080072a3c0018cd703960fb460e85d109f20e641e084e9177d0e6621b83d1039730742e881cb09f210dc1cc8c2718f211b41e083c5120e2efc2358469075a00942e683eb017e43b2236c39909f211b424a8bbe88db11b4232890517a131e66138c1d000610dc63c4c8d8fd2131a63cc4f91ade0f546b195230782319c2518bbe984f335c0e58003184d30e66b7848f18cd30d602083b0983b13ec0e580030ba213e45d98c1d186a2eb466b8c279ade123c6134c3588ca35bc6b19523184f47e46334c2182b6009260ec43707ad1f26233853087db1f246b7412d88ca48dc96584bb0da619440d6812d0a620fb42714bd18b9a10b421983e9036a53fc2984bcd835a06d464b84e2902306bc21484e28ba313ec27b84f9086e17444088bcb176a30845cfc4bb097206d436d8432930f13dc27c8bcb0db6460a408cbd109f213dc40886fb179a2e7c21f898697a317448c184370d964fba5a0cb4106f92ef6a6b8530951f10dc404497f8de251c2408c4f909ee13eca388bb08ba310dc2e888098de24fba3e4c48b1a3d174627b890b09f62ed427c8bcb073e072c21b8c210f922f0c2e8842d086606d403f915b13160fd43658ba3087e16142f48bd28f9313dc21b8cd717461f245e9843f13151f2627d84f7176a13e45e585c929c22f5430f8b3e8f8b1a242714627a85610b22cec68d0d2214c2286cce7077111062a1952a8747020c1fa400399ae000c1d1859d088213e468d8d190cba12044ba84c48883167400185db0396335c27d850d0c4e35746a491f918c21224a9387cf0f9a1f144128441269a10246838c3b03161c1e01f807b014d189e0e58cd70c4e123c24091f918b9189e66b865d0006176c29b81cb18521f9c3f587e90f9a202441395270ada144c8fc8627058631722ceccd70006176c2ce84fb0e0e11043e487eb27211c1e00185db0b3a143466b83a308121c1c68a8c2d09aa4cd4294952d10223152383c0030812176c2868cd70a6e1c1c61a849509aa51cc61382ad293d1c1e0e587068fab12541d8459d99ae000c1d181cb1a3616742048c3b0e0f)))) (q (q (q (ReplayFast.packedGroup 6 0x4b1e799824b1ef933462df8cd0a0773dbc7b983ff1ef93f6e7ed848b08fe40ea14ac60105294af68bd919ea55b15ac875529389163e5a937c313027d461e37585e09867052c1ed8c33230d415620090549ceb417c23f904c930f261c73a84811cf91be621f86f8a4b70c2c32586708f071ce43c18378a4b3070c0a5816ca0ef400c72c84011fd51d7e04a8d28836706cc37242e58c960b9214ac0e106320a543af917ea0db0ac49ae446389f213dc2314e77a0ee496483684031ced49661ff9258a23b00b42a0911d03bd49662058e88a4831004724515d855a457291fc54703bd48f67cc83ff1f6548de88c83a6a46b049c18591d0a4671b4c35b520f81123b662ca94bc9d973b2c76c519585ba0802716c2171c590e1e3799194839307241b08386a4170d7c13651f78de60d5ca1e919ea3df1bcc90e47b9a41e1ee441450ef818a43ba8f5c51b0a4a20ca8c7c30b0279459650394391429456e0e392c6a203073437e8305228540d681a82b120b141462009050a1fb1aa434e86e4a05b53cc23c50278846517a809c3052379403e2c085830dc94036a30942e9fe7151c7f94929887e10e449443c7878e3c0632a92929dab3c041568ed4a017462c298858705090b7e16f941aa013192c9715007a536518c2d18282a00b08d41324fff8dda19d27fec60708f13fe631686330a613fce01d923f074d3b8e9e490ae939f273c7f98edd09163b8a7f9c48d091e41327f8d29b0b453fb68b290089fcf1bcc9b74fdba04e12048164f5d930e3a6c2428ea09e8f163c19b4f1b8aba19241e54c4d88762dea3e4c52918990e6e1cd83c70f913b5e21d8a58874b00e41d24ed384da01e41324c438b66099206cc0d918851cce241873280170c64005822e9a47151c6914ed19f7a3efc32e8fc29d9f17247754eaf9f863ef42458f9495fb0be457e4ddf8dde479a6edc43f25f137668f58106849b0cf4126918e9bab09541298e4c9b331954a104d479ed60aac7644c8f89aa51ca627c1cd0279313611a90d6841f1554107420d8092083222cc04b072e1c0c38084592629240648090748063120c01849f5860e4d02106c20d00c51d0e24b915a8e6b0fd4310938289b7163426d83f48c434e045a283f08a1b01fc20f83f0820b351c67640e389b64ffa065c40b1eb6188408284090806032c7688ff923f2128c3d685330a3e402c80491f7200a118480340cb8c42041420180cb1d9e3ffc6ec8ffd0f5a400c32e82570865032e31081050a1a3b5c6cc8ed50a6a032c6ea8ed28197188402580290a6a04146278c4d0726113c26a93811d5e095c10b806d0afa3a74a86950f0e02032c0648071262a047c07187428a1b1eb431083b323f2128c28d85330a3a147c8fb850d201e377c80990170066012c25684810bf61cd4102820904263c6c7ed93f50976323c389874b01aa3f9c0c48fed13e9323e38187cd0772116c20884cb07dd1cd60198c1323ad143631083930806154c39a8ddb202a377428685fb042e0214a868c8f1e8d376e2308de31bab085ca87863688c312b42a9865d090217ec2308009077a4ef43d047359bb6095c21990110cba4032082c1050c433fc41e68f5c88c317ec29e84ad0cba117c3e688250c4104160828461092a11f4161939d0ea2200c6ea8735201d375629e8dd50e6b14f49ab410588c21254250847d202a40446f1803181ba0e5c018804b095a3fcc28983bd0f4a1cd438d800d020a022c02f4ff381ba00c402584ad08be47bc3eb4ff188123d827f7c397009612b400687d708bd3fa66d78753012e45dc083408fa202023c3a54dd5a01a197431544618812100c6ea84610026035c00f83b10a3a15347f4844f1fe614347f7848f058643f27f7cff720053fa623080130762147400f8dd508063fc47f4850d8a1a404a7f4c461002637541d8854d01ae00c47f484831fdd3fa607c8fe91a5a43f27f8c409200e401480484831fd111867f884611baa03e47f4900f01ba150499790fd1fce1acc69651ef8e6a1c6c0828fed812e017a230c4611baa10242018fec9fe3118420191ef241637540188409200e403412b839701ba404c1e6911b1fe2012c74e921b8e960234380520ba1463ff28f7c4611baa00c4204840309063fbc7f6d19d0956428c7fc8541079a3ffc7f682172a1e4c527f7c409200a095c1e6900f1fde3f8e88d8217182511866ea8409080614a428f83b100223f8c230848f09063fcc1e6920b07ea47bc26a900ea4173fec3039002a3df14a41f983f50822135429a8fef042e543c9ba4ff39ff23fdc8024fe38812100c80990070a1b14d41e68ff11ffa085c1f9950f08224dd2230c51f0762004429485f51baa102420191ef0a82095c2308ff91fee401406e9179265e402c3598fe288c30f347ff8ff31fee0fcc1fa804b201e104426580dd095a143423051ef9baa3fa629a803104ae446c10b8753269645dc38c809700c600240824dd581f2100c7f48ddf1bba47bc62080130a82100c6ec915b1bb6037499786b31ba947be2a081731bc61cc432e94c49fd337647f48c41002637742418ddb22b7181c851c4d508f13fa66f1848f1bb93b2e15682bf05863b2a76cced905560af47f44ed99dc60a9c76c50978c965392846c4c30cd13f6618692e68df3070404b925a87131be41c4423b847602fca844e9d842e504a749d32d0319) (ReplayFast.packedGroup 6 0x166c8c64197803a13bc0eb81d5238623740cb833f1181065e00e80ad89de23a200ec197015a00745de40ad832e02b40118eb6803b0074155886a832f075c0ea91c3003a21b405686f110ea21ac19f8d0510dd0076973801c8047008c00a84ed023105be08084ed10bd007600e81d703aa470c01080151c56214446c88fa803b02b48b8801d0a1202b200ecce911ae02b40b7801d121a075c05881c1016e07548e1836d0dd648243c08ca9229645bc16587110292065a165c0b10b82075c0e9836d02360bac31e87fd1b02075c0ea91c3032f139446d401d82de0dcc0588ce911ae070405b80ad0de213f40ea836d04de007401084cb09ee052c90b819724121e240d0811b039e51c4a17419783ae074c0cb94ad06f21ba417682e51221065e0eb81d52386237c05887810eee4afc97388a482df02c467488d7038202dc0eb81d523860db40e9852f0e8213dc0a5816f11be234448886810dd20bdc32094ad0f12065c0d082cb1e1505be05881c10b821bac90487890f021cf48a5877722de20fc0a584f7038202c405b81d703aa470c1b6816f11aa232416691328e8333a4056890d0162070446b92090f02452c8b786eb03ae07548e1874111b6089c4508e2d11e51d0627280ac8a5f33a40568e510b2a14bc3a0890d89ca24323a0c0b10dd61be427288f28a5f39442ca80b119d2235c056852f0b82487c21b94c68a5f23440a584f70996235c0e080ad002a13b48e9852f28da23dc04b8e630e820fe47324e5191ae0754728946d04d638c44524e5199d2399c0a48e509ccf02b427281d703aa470c46f88db029639460e088d724121e2439e88d703aa51b41358e3102de226a674d2e703ae07548e188d3004200540528ce91131235e71588d706860d2497388989c5b02c40ea86f928da497246bc1d703aa470c71588d325ce235a715d171015b4b9c0564d81863e2ef2056c0ad11451d0605880b706da075c0e98e2b1ca20b2c3a040ad83ae07548e18875015a22aa689c097113533a61a488aa99a31e241bc4c33867e0bbc6744bbd83ae3d62297d4870a5e14842958527177924160eb81d3202523ee05288aa9153022445448af8ad6178243ac875115e225c1a8886c915f0d141a3886690eb224c45d834910d516e609484708677074ca54432383a622ba058c0b1064621d42dc8c33089902c62dc832310ea23fc482888b1866243c2df84fb03ae074c0ea92f50502218c47d86db0d9a1b5405881af25520cec46788dd19a248744744cd186d6075c0e981d50dd607147b08f3d1e220c74166c31f05960b343ff4c3383a6075488a49058646074c0ea911512092c3ea768364921318f417549058b72074c48788fb20d523f605c920691f716e443185b9064621d421e88fe91b3216442b83431099235e46b88670686225a46bc341069e21b2466c3010ad647fa465ce2d1b0122e62df94be91230754135833d1122219448188eb10fa02e40e2809701a2489439186bb0f6e105c27283db121922460ea826b09ca224245bc1c519a1224619e835911222174430884d10b2215c97c9239241122464488097038222dc47188d70dd6525245bc5bf0172308406888e724f21c8a448c87310f221bc2df80b907b60714689920890ef10e421f885c90eb03142ea8904908346b458741b7836e21022dcc5b903a652a410f88888b7313b427280150a420ec419181d303aa445497a852f221e13bca36802308f221d485b91ad1ce216e445048758a4214ac0ea85b710a71ad413145b989ee148419181d32536075488a92f50daa0a040d7852f221e075c19d84ef0db64aa40da80b10b7210dc25e885310ea11447d883db1196217446b887306d604840e0814921f6210243ad46d10ea217c46688fb012e07040908c3290a7236443b890911fa1a043dcc3db0f710c8e191950311221ad4429489186462244459c1d5216d22c67a48e66915b0aac0b44853a2860c8c4488853115707549604853aa060c8e429946d064522a62ca91ac86470c8c2d991ac90d316cca3691ac90a70d8c34a83238646214c4344323914e0c8c45548a783ae07541ac91c2864722cc19188ad114e0d340e188b70dd622a41be87890e7a45cc27688b091530c8c45681d305fa0bbc45c9097115122be189822090a7450c1b188531107074c10f4853864622b445b88530dd652b43c3881703a6075444182651e5a16542ee843f115d450e19188ad03ae075419e91c311560cfc453469583aa310a191c3230d2a22ac453834722da21a2191c6f3039a450c45381d3061a220c0ec889106be36aa168c32305a11a560eb81d506ae470a0b0c1610d294b3610292cca72f1754a3153918c6a53229c7c5bf23fd4e0e0c3807b244d4dbe25091d2a6bb17942f3860494cb299452f534d8aaa14ec10585708e1700e4385531784164c5a9a3cfbb1f8645e475f470b8e160e9a99fd22723d1155e8658f90809b155c026530b855a4c2a992c02f21c14c7e0e181c112d11a560eb81d50d2a0cea97cc1c303822162973d46d28fd4b8e7218f9308163eda8ffc6eb23fd4b36100906aa5971bd433751bb8c864b2a8dac6f70ce941ee30f82fd25992f8e0178be2a0e31a2c1ac91b4997b052c1a78cbc9cfb41ec8dd9071080639f2400c3690dce200208fc11f268943ae2e090ea900316fc40052cb88a2507a682c1d11a09)) (q (ReplayFast.packedGroup 6 0x3c141af886686bb007401080152a060d74053485b83ae21667b082ad1f85215e0b78251058e21464418322909b075c420ce39055a393a191c31514621d9a128c32304a10b2616482b91ed509460b78c0f025e075c77480b104a210dca63888b03ce233a128c0b1016e007419e884d03ce231c46881c51082170443e92af23724bdc1288894909b02c405b801d067a221c44681c51082170443e92af23724bdc128887e825f075c0e9812e90830bec17788848ef3075c0a7476783ae0c967bf82ad1ead063e22390f882df1acc00e416d8dee4bba0a7d2a71b7904be78382ad1e31008e0a7812f004605b40a780230a1223d421d88fe82db240c21d88f6829f04bc432850910c504be011887710b610f44764023816205b40978023003a0cf40b7836106be0d5c43d886710da053c272887882df02c40b680b7025e008c2e0801d067a07540b7887311c60d8ca6692f7241e22720b7c0b102da02dc09780230b82007419e816f10de1baca6692f7295a1e243df9201080621c20b7c0b1016e04bc2e0801d067a07541b188910dd6533497b94ad0b2a02243c490b70f7e4804201889a82db008c097801d01622134431836106b60d8c448885710a2063c34084e710c1008e0978841004621744318857064a21440a4801d067a0d7c97c885910aa1bac1bf816f0f121cf40b64325829202c400e833d044e49a43b38779064a1a042728860804704bc42080230042059400a80a5038202c405b88a501a21c8c392914b0e7245bc2ec85210a56065c2db88b3112e228c8b984ed113d229604a8d12804700741af812f02ca075c010801510fa23a445e8023114a3acc1568d470d623cd2452c10109da239243ec0b1016e170400e833d10f9226676482ad1d6521f6a6688a925ed210645380b1025e21f405b81650b82007419e8021002a029445283571132533497b8595012e2102452c12f10fa070405880b7003a0cf404a925325ee1c9439c802102ca0054052801d067a075c0ea835729da051445688bc90fb059400e833d016200840ea801506b20d5c052885110b23b64911412f825e21f445288a711b9229646f887d025e229400e833d11fe228c46e88e902c2242c73388f4914b21f4097801d06ae237243ec8d3114a21a443e48d391a6237e097886291a7229409780b111fe228c43d822703820254934923b24a5229600e8361025e0074058889111fe0d6c1b188dd1146089c934876709d61de495f890a9123007419e80b111c60d6c1b188d31132089c934876709d61de490c88e690fb243c097c50910ca13bc43e81c11206007419e80b10042005444880a5114a02549298723025e452c3c39269044e237c1ab88eb004623141bc82b71c39224628484ef003a0d7c35a946d112223da79ac0a7235922b64568e388e1b036c3864f2d85721cea782c36100393bee47d813a80a301540284e71812e4502736c095244902160428591047d399e05c81c50132492c1ed86bb81a21aec93b87229ccb030c0124e518d66181ca0a919e8003000400481088e8b1d141dd4e2d8d121ada715c499234115d6303849b233915ce2ba850b0ae5360601580629ab71564a6841b7836e46ea6acd4872015355ea438ff89aab521ca3c4d43a90e47aa3e4d4870f91066ea43819a8b3b521c2ce4833a90e20ca0afd48702bd0536a43814c9a83521ca754153a90e054a68bd4872a0d3416a43922e99d3521c9424cbba90e520214bd487052d1736a4385cc9953521c6a04c71a90e4a2a62dd48725e1313ea4392489887521c9554c37a90e462a424d4871091309ea4391ce983b521c8df4bbda90e435a56fd48721812446a439160921b521c8954909a90e41ca095d487025523eea4390d8804b521c0124531a90e14c21ccc445073251c2168c7850f021dcc3bb82d091e700dc2fe930a836715ac61341b1836206ca46dc5c1230d110e21e8c1c865b1004221428f8a7631c208ec11d051d0c7e196831e8c1f00ec91f41938aba064a239c60f08e5035601980d491b30c14627415b838a5242033c15b00cd191632294d48007000c62d48d7800632ea46ac0031a2d23260018d589177000c61b48ab8006356a450c0031a8521d60018d5490bf000c6ab4711a90e09bc0588efa8d2b0d1ca3e452f85da39b218fc58b22250c7610b9122859b070ca264273968a5012138c02b22c502b6056801d06c614ba056c01d06c6075c94a80ad03b2065e05888bb044e224a056c1d303aa3c141048db4803b02c40ea819710be49cc056801d04e21d044518695015909c605681d518860074295802107e613ac0cb889b113a22841ed8f84815b00748b680ac829f053c94840ad83aa0b34132859504c602b400e84ef10c502b600e8271038a02b2138c1d3032e3c2c0ea8f350112007413882730dd602b2139c01d09de243a138c0b104e209cc0cb801d063a23ac914843715be243a18ec01d231a10dc21f8adf11e90b360cb8bbd10ea217c058836d03ae074c0ea8851114a226405b85c1038a1bac9048f351e1632a43c0831d063e1c4416687fd0236242444a487590be065c05881d524e5217e0eb81d52386217c44b81972a0622aa42fc1d504ca075c0ea91c3003a235442b8197016216542d988df22da170421f94cd11a51d062248ade8a5f13bc45142e5848e38ba0cbc01d22da065a165c43f0132) (ReplayFast.packedGroup 6 0x2aa0f6c03f03d92d0660c8d7895bf0b549a04a9b8dea4fe42f84a218d9e080a488c86d0151243e367853092174e5433985491a812416074802492070bcc5a648ff953629ec53f82f70e7523dea4c8fc091eb39141298f86810f021c01248ed82c606f2475c2c31a8d23a62a280372751239e8208f7c91cb547426248e38fd6131246fc2570af620421cbc393072e3e9246ece4504923cf2469c2c31dbd05be0b78ea491a31e0c14f48cf857e0a9c80848c79d860aac7b248c584aa23061298e9e917f0af415f8ec8917b3b5416182ab20290ac615882a51eb122ce71f8f9507fa3e4a456ce8529363edc1fc8f9c91530dcc09381bc914f0c2c3258ffe914b0c9c88842898e220a22451c41b20e9227e029804f037903d607a861326d1227610b8d22913712649d547278a6e1c9a44bc54718ed0abe2a191ec85270abc149410b8922042c8ba915e912b129498e4893810206f2448c2c328cd22367ea82171ba5222e13d9464835728c4510873b05ee288a028c1ab00a122260d58d5a910f06ac9ae4885835653f2441c1ab201921fe0d5900e90fb06ac816487b8356456a43cc1ab21f90b7e0d582de90ef06ac5e548738356524a438c1ab29e121be0d58d0e82a706ac0a9486d83565182435c1ab29e518160d5860490d306ac86148558356541240ec1ab1de520360d58d268f0706ac93540ef835603ba347c1ab0d1d1b960d5910484ff06ac13f46dd835643da343c1ab0d0d1b3e0d591a48be706ac56f450383562442280c1ab0be503960d580e489fb06ac37241bd835606f2230c213260d0fde0e1834316824722166c1c3069a1e0c16641c9861a07220f7cd410ce107ae29b8460835706ac66341b98e9a201c6bc41ab8a0206ac60d83f709fa07bc32c8ccd103a140c0f5934d180e2144406803b17be1d5436e8bf6835706e40d5813b07ee1b3a36ec1ef17fa4f1c5ed8731182d1b3e9f28c0509021b721fbc1ef08fa1b3c2a2885517ee00ec970879510060fdc9f2935718090fde30b885517ee2f7c254844f0eae0fda42ac54508fa07bc251849517be301401b85fb01ba21a422f84ad17c233340f5865d10aa301a434c47d03de218e3e6882526ad1b3e60d84a509422f7c5fb85471836321c60281ef1bd1140e666885510391406367850309fb07bc0dc81ab0e7604ec27e93ed0db913f60f784fd0a02213e2618b3c8a07140c0f785450ef231ca281c501037206ac09d850320ea218c9f2884e90c707bc27e85011679008e2fd80228dbb07bc27e8b388d9f19640f786cf0dba333433781eb103a2154430c02d180d1de6016820919711d5e2a18d608ae31c6c6c044ff8a4a18ea1fbc50109fe2fbc8ac8c0483df0fdc3bc81ef0ae206e40d5813b094632c423e854700760e9c66087950fd612b426346d7a76a4c6a2b8c1ef0ae206e40d5813b094632c22b8c47d17d615c436b41ef83de06e40d58cd302750fde0f784fd09fe0fdc631818909e6302c23e84a31a3a1d5c6998571805a15c497047578946347423e8c0b005a4b843cc871b19da085c66643f787ee0b0c6ba4571a2ae219a295c257081636921fbc6b303df21a443181ef17e62fbc15e8bdf094a03a498e83f717b507be43481ef10d6218c29583f7276233aca248c3c8a570af468441ef90da3334434881d042207ac431853b276203e443086af0a5615c4402880d0eae1d540f7911b058e09549e9452b842214ac9db886309fa1404532830721a2094412a8cf290db21a4435c4a5276121a666c82bf1955219e01680490412018a3bcc44f190e4f943bc4865803e0902431c2a719560ab43598cd890c3314c25284fd09fe0fdc60f8c2a90bb092c2d2485b807237623d8c4ad224d1de627f85010ef245643d88c5e90af151415694ae90ab07946be4851806e52ca427ccc1095a32d2426c63f0dce4ab23d8c2c31ad51de63bc8c6d055a31423bcc2c3055633da3a0c5290a3e16da2f7c44d07a914b62a585b68a57012402586d689a7003c98640ad809602b2224c14b07b6103c3d887b70fe2105c36084d286bb1754281837517990c8e10a8213282d065e321941e82df0b0c71341619d4a09247aa412fa73e3b32056c4ad01ba131c3f387030f9a35ca005c5fd0a7a15f431488250eba1db400540a5817e030c62140238a8e00ec242910a804302b442a80ad0046007401081d5002a04bc4498161117a0d5c1b0819710d6029404a8e2e82c30074010852b06ee05bc37586e9118a1cec46085c90e8211241b2816d02c20fd20b7c3771126007419e81d703aa52b43c0914b02de21ac1b294ed028a1d7a0b7c0b1003a0d6c0cb916f118a1d04460412f815a04bc462801d06be22f41b1886b06ba22fa097c01d06c621a2056c12f0a12218c09785091106222c0b78023025e111c42d85c9064617bc056884d019a1de2056c01d0042005413080ad01490c8e2968883025e05bc0eb81d30d961bf413a83228a5b008c09785c90dea14b23b3c5c90a5b111c2f8435d8dd6007419e80b1087e0cee04b92288593192433842518a5a446a097c12f11060cec427412f8046075c0e9812f024e46f417583070d960ceca38888a825f04bc0b7825110a104be0978905119e24140e9924729522212097c85702de02c409781e706ba0b243b3830d11110b2609781d705910d7642b816f003a0d744268099012e))) (q (q (ReplayFast.packedGroup 6 0x455e9a6853b26fd450e34d94c890ab215463b512b8c6a19ca893c645186e3d427dccf5f055a3ee2891c0e92909444e80782a0a21f3afc1618fc28b1f163c2c58c169e0f082c75382ab1e0d442e6d28f9891d73b141618fd4913323ac44c48718dda1b3433745e38bc621c287ed0fd0109390e8878e4322163932721c40907f6390a887ce451f5e100c7e0510b87fa3eda65ac373196907be37681eea20b44149388e4ca21319146aa47f98ff213f2882c3ff22091a46a3183f307e21a4460b46f98dce1be2882c4031c7d08ee11d90b6a1fb4b0c2d14ba592de2e3c21e8ba491e73afc7e18f61091e23ca87dd2d32046123c96750f9a70217445f650f78db61b5430a85cc9ea31bb47a8452f8a5e522c7bd865d1efd43c661b8286a1b3392c1298f8c83f307e463850d793d215ac4f546cd8a921a8c36650d5a7ce0b92861cb9d149e15ac5cd50c19f263ae479b8be51f3d1f2e28d87caa16715ac4b95099a73e158413950979c92094c7c5508da7260b92682cf8b1fa20b04761482f9d8a0aac7b3472fa79e1cba3b0cf9f1f7210047274653905e1d84999464f8c9e194c68292e8a0f73ecc9208f98a0e706940c64861842e2182736c34f1cd90aa6093945280170aa40054d59898641ea4d3c0211ab1054e0e38152866b0cd44d3506b8aba43c219ac34b0669042e01c810a90bb150442e4e51892e39423e4c51d0f91316e0108c5a977b00845de4f458c223d12834c03b25c11a3621e9200832701540c940678d1a019a831c4d5092a14741fa801f0a3e11e282cc5af0b52410e01085308d9f079436747e1805e1f8263cc48918f1410637391fa8ebf0d3c3af42df86e60b7a1e3c3c71d99204612b881087930d1c1e448b381e6545214bc1d7052d092675682491c3921462aa885087f30fe44598faf08023912711ce231f1540b67ce82571c7d408e76382571c39407e75c82ab1eb5356e0108d5a91233e6476188911fa10b9e7cf82c31d7104ae17393a7025535ce00e8c4f101d0b8e6b981d305c5407680e901f05fa3cc452b501f947e0bfc5bc501d944a3cc4589501384ce403c1214407880e39348fe8e44880f101c7ca840b1f81101e20484071f39404600c81fea01f099c193826ca01b426485942d1851a0524168500b86b2090a7fcc0f10379242e2d5890a994304a493f86df10e1275e4eb8ca1163a0d1c5b04ca199420d3458649d793ba32844eb4e2d9c5a13ca6adcc1d1ab53fbe7f78d8b07fe364a7f7c40b0802380a7d8c63f21193e1637082669eaf19247ff4c278b5e1bbc613890919cd194632884fc9a871bd46a148eb81f223aa72fce5f053535066a0913c8c1f15bc932860e8ab7172c2ad4f559a8231fa7a8cd411a261a5c27e4f4985fe3cc45554f4586560a72041c08307e13cd644f81fe83cf079c53d4f3383860e02798c2fb06021cea6f2cde5042a084c6f64de5a03e085c6f24f27892212248224acb958a2b542618aca8b4314fc86a85a09e0b003c1e54ef583ca07f4367c1a90d9d04be0978d98937f0f54752813a8693085c1048f2686830d244e0433586820d3c4df4159867205644688334844f089c798446188c24b72779c019256d21c643894ff0a613b8e72782491e893b7e7cf82ad1eb528c61b881bc835728c40d54ed9807a2072752c05502520f2a6ddcea51b753a2e1fd8e8a9b6f092c12a8db69dab092c7a848c5918a39a2752c2471bdd3a7e2408fee809b0e4c0264e858b1e13f2460c8c120c539861298e609ccf095412b8e5a95fb2bf49d64da9a78617aa02cc1d5026a039402081bd00b202040124ccf8dea17ac2e28da89847308c12b8cce95fb100c82141ab83561cec1808afc9c6304a432b424d849a38c2717cf8d042e3702713ceb705863e42711c2551f9d38861238f3285cb4b0412982e4991709149938c8a9bd33db41298e3a9bab375471e82571f1d376697493949b53171c6ab93c29917322c1248c2287f322cc20383f91c8535f629c85351f3935e62a08da89aeb38e40658f68845321b41144d7398360b9a6b5c1cd25fd358625a84fc9ab7164c2984d3381020902693c6e70cd13476302886b09511b3643f85b68ce31b6c36686709a2735043374c1998324caa197c58f065d343e02883ca865f0cbc11e4d0990d6467267bc22319e7087c675c9f507a5337637785ea99b3442483a4cd3803e031a532ca6514e5333609491e910da310c85d4cc7913e07ea660c6cf10d132e666e829e98571a846154cb5983613f2658c0c1188604ea655c37509fa19546284c878dda215263bc6cf040131ce16e84fc8ca3339c32885309207240c5c34c6d8a520902631c4911d41317e1e983d7088e41d237dc6fb089617c2629c1b5034e0502628c3751112454a61ed03f1dc530ae35684fc96c72d8c77a4c1f9c42389c1ff8e229837194c32785308b1b163427e4c198cc64b4a60bc66b0cda13f2605d12d26cd301604093e68d3f1a7c35584fc97fb01f40634bf397e62ff4834866120c12ff632f866320c91b4636886e30bd52fde342853097e7408c80f865d20392fbe294829e97d7157c8ca47c58f8a13ca385c6ed0d6d05e60c08179037915c624691670e161e64004857097c32d142264bdf838e438a487c0e911a1221e2d786ef110e1a5c48748d391a641625edc6a30c092f3621a844c968314ec5a04bcb89de) (ReplayFast.packedGroup 6 0x36dea39928122210e7e1b6839e819f025c0674823904617726b3d4731ace44425c0c4a9225a3b2a5accb59057e0a9c80a4b59a0ca0ab47f243a38b0a0e8a518ca31053d2a7e2b58b3a92232224298490b92162ca2469cef911a5242e8338b428f7b3b2c8968ee68c9f3d248b2460f82fa2442103ca9f040e008448587bc840f2a7c1108d6b0c9e2a7c12285d9040e183a347cb810d1e0bf41778b5897031a3c5a582f31701193e32781aa9ab325bc55a464f8042193c86f4cd9928e025c4d9496f92de02544f3490392061cec58e82f71605318e9b190ba8d1f1cec58b82f715fd190e347864318c52d6e5538ad505ee2a5a558c051037a01f4012490392060bbc17e8b5a927b2a0455c893d15622a8c6ac8aae990f01f44494c638d1e399a626c86d251930ce074886e9797004c6844a9f844201aa20fc41f037928d680d8999012a249a519cdb71b75283e6318e24913b37247df889d1f29183e7b78f091ef6151c2aa860e9237061c91347bd843a1ef2473d3191d0a320203fc07f037922064d480971275213e962928127fd20360288ece88d311a452947bd8f7a01ac1eb83d3088e4e7c5a785cb18a6488466c47bda5d2437c6b5939503563de478e85ed089604fc97493950da201ac4068a65022a294c1e987bd244e4cf47698e7b1855203678e85ed07a6112c62992e9027e45ec368806b23062f7c075880d21761ef4529480da5d212648c147bd9cba4ce413347bb8c6218e4298476b90da029a396cfdb29cd1b1e2e581f88d074194823848520b5190e11c85308bff48f47e74579989a2dd2266c73b109e2ce2234ced7125d110e99481de8637369480c40df8f5a14ba035c06b01be0ac6049867281bf01ac2308469142a14bc049c7ad027d01ae406846905620f5c1e98437088a0ecc1c7929f22f6314c98081cf23a222a483a80510236081c7758881140e284c4908a091416280c507828706ce1bac0e284fb0b7e02e42218c950c8627fc3dd87c10f6e1ef43f1876b0f161cac39688190d8e12cc13b920901a201ac18d8ddb0af217fc26680df0092024c0068682901b0ac422583d6879324f455889ab15662abc5408a9f03820f223a3c6611e5919d63598dd488d30ac423486f70ce619d4323813f23a251c475287ad07a51b7636e809b0132246a36ec9e3012a25b2234c6dd0d6a11a236ec2b1071e45ec62981cf115240cc2348747027d178e3678f3488d30ac41c5917b18a6073c4548469035637a2234cbcb05610b8e0c380aa856345ec09f84612602239c1c382e308d20ac400e86730a9246149fc8f51190e161c8689193146911a6358867285630b8c33988e70d62008447382e30ce6152409f918527f219641c3930108c211a4818880d21a23d442c394a3056228cc71042b19b823db4785802d056252d2234c8e705c619cc2a493f92602008490b8f5085c7118450888e70d6a0e1c9808c5308c204fc8bd92070dba239c2308469024e487c2a492b1242e0b8a234c461243e008436e838711ce4c0423086a30d2e152490b9201025219442f186db08d239ca36ec8e70dba1ac4230921e8dbb04fc08a838708c230cc00e813f022a0e1c47386a30d2e152431886dd0356485c2988c1b0d9e437a90bc58701560b9236ec13f18a637a47b686dd1c4130ce810873b132a288c1a78bf29833010440e4a35940e280c5008c331409239e60c8c0f027e46149fc8c5308c2321c50888e7146728d452382ef145928a65198a4305de28a260cc461142204fc629846111ce29cc91192171831488e79f86632939239e47386dd258d487e2978a72a43b3a941e95219808233a290bcc530dba04fa903d03117be481a907c44d11ed481e08a920194ca06ac7bc4405880a294a36ec1d5007a01e498c88fb0db920368bd9031038e1bb44064f499e623d2453f50c99baa46541b250338356239a810d0c920420ae47c8501b813602644894e678d2614c2730c4fd1112195a72dcdd104ae360a471ce671cc2396a198c33102c518ae3ca865d11c51896315850f0c4915c60ec85709bcf40cc10b8de691830afc80d4471969e500c23844b981562302174d103169e12e425d855f280504c617481fb273e07f409894fea3fb03c419c51fb81da0a82810d0c91ed9396e72d82572041419e21f89609e9b17342164bd7a9220e049fe8bd6918b3d3483348c19182095c4624ef9857e3be28f6c43f28f5313662689689e0747b485684831e0547b6240848f1df93aa6240848f1d5147ae21e88fc8bd3197442845a19d9e17a2288c5110b410ca616b832903793fae15f82a71fd5474e82690458916120482251cf8baa3baa267c14b099d41ce0d69072a37f10c483a4ff9830605ec0de415f82be138a479c8f31f79002e7c38fc31ec23cf40058fc09dcb14bc39d4c1f9fe63ae2076c0ed1ff1042e75b8f811f22042c7ac4b63983e2d8c201840b1dc9428e29d926703bd16262c483ee9fef3fdc29490a2a3773aec1618fac8d23107434851ad93be1824518c0f101da28c414e42b7856e3ad41618f7ea34b16241fa518b857a462a8cad0b7064e37528c5c2ab1eb1461e5c486eb11f9441688292e2a2eb3fcc7c05173891a11fc760458da88218122c4c5890b1945be23a8ee68ff3518c3fc51639d763eb41608f82a2c3293452a843d124d0ade15b82b91d91456e5a1950b12c1)) (q (ReplayFast.packedGroup 6 0x11349a38d670c26207c34f425d84de3c74021854b0762049c1f483730022003c5908beb05aa2264485880104ba2d145f08f3d27123ebc75f8fc329823912400c26304f621e2310c1f5062911d60e791e883eb010c78e81f50a960ec45908011001e0d8c8c08d7283eb010c78e83070a960ec410f81e50352003c0fa94550406157c43c41f58a960ec410f801300222c840fa84750d6a098c13c823104f60a6c7658021121235540f281a907aa188483a86a919cd1886876913b0c42139448584cd1f7911d60f281a90a960ec40098b21048a0f347f8844d09ca073c35a91e904c63f8c23a823104f6273414d88791d9618f439d89c916162cbc5848b2510022cda585c4c32065272658589c9163140ce7618fd122f23f127f8c24508222d14222825d0462275c82a4feb879a3b32732c021079a399422640a5814a43b23e8c7d11c953e5e226929b07853d7632691829e6b0ab47b34f1da78e010a5e6c3cd17993b7663882029d0b3e3432e8f909ceb40cc18a4e6f9132242a195c2d9065613f2735cedd058641323abd06f0ead376e7f98f9a91230dc414d47578eae22426dbc2330501358615f82a720ed1d5e44c87570e7619748908f9e8eaf3e6c7628fd50eae3d9a675c4812525334e1618ec28c47020455841dd8bfa0ab431181dc999b1a7465a8314960319045804cb180964494a888c518a16490c3894bed87822632308c2bf20890ce614d861106712f6e7c382bf1f85290e01d8f1c92573fc45f647618f16056a140c7110501010e8d980428df31cec56e89cb16862ca437c896087873d7452940438d5e010a141c0a31df5010e35a80428183411473a406797b6413a021c06700860304141821f2952165417683d7086e0f0c83784ed0baf286c4958a431bb629821e1c21f039e04d469b886d09de489a141cc5100ce073c1eb83d3088a0a0c09d8127032631fc18a428380ce0f5c22283d30086314406082450b2a0bb469b826329523fac112858726720f1c2eb948f050611f484a428387861414476828309de1d82628c0c1043d2f6e737865d1cd641448244a19a21a2074669811891db21ac6b047619d0a29542e08a1885073cd43b084811f2d030602180c1273e0f4a060cceb00872f6c02188ed04be0a040608283003a4f0c73d8cb11b6e0c52476c01d00861f245ed8067039e098c1e98c51062a049c476813a98a31bdc9e1866f29920a1c3248c509957454c14348ed846608c41ba85b50de223b4893827d0d3a32ac18a404386ea00740338043239a3332021c01d00ce098c13c823104660dd40e7804311db073c09a80e509de13944764ccd839e378c83393631999010e0218efa97b7087c03385ad0b6a0dd400e81f309de2f6c1319363039e33346f14bdb803a09ec5ed51eda25a22628b2cb231656255c45b8b129cdf39bc82651098dee344a7f5cf811f2245d42458f8a9bc73fac1eb4d1d968a4e048774bdb87a60f5c3788feb2686338c3284a179bc6155a4fac4ab0779224e218898c90a73e6c10b8dc2878f28bc5118923255e285a1e1ca1b14862984957892a86670f1c18a406787ae1134199885304be075412283d30786400c99c83c1078a10848848067043e52a4532948e80cf214c0ea8d5504be4d0c4fa82331126010c8b28c7100ce13ca449c85303aa35545ed910904be09741229221046604dc09a8c4f01ca06f40b18893040a07c414d84d91a3a3964266907b165134767ed8b3891272fac43c433387ae214c0ea85b5089a0f4c1e19003078a24246aa81d50b0e35042268893043e4a6c1994893889a10849a188930d523472449c1d5026e04d44498c42a3bb3fcc7cc51d38142028c8b24ce185aa33828b2c1c7189e3bea833c1e50352028c05081c71df6043c2f94853a0ce214a84ac2bf1fe63e7a833c26120ce087c1eb85ad17c216d400e83c312124424199c3150d520cca833c3d307ae2f844fac9f5273d3f8e6e0802d1fc541567c68dc11f061e8c88d504793ea087a7f1cf8d1b823f8c7c143f78dd60fda819cc1b04e92e966d28f9e931b26345d2501b83e2087a80cc203061207fa801c3d708460f4a7f2cfbf042e37221e3c3c714c932c614081a7036a02f4658433386e6008460d8fe507a506c616b82d9066606c40de4f2fa0063cba80bc641100140561d98c949e5f0afc70c82091e5d400e15f8217041636ca7f5c44527bd3f868678e73080239bc1568fe09ccb02fc21a498da3da25ec21c898c817f02fc7324fe590fe175c27e4fdf9626276c1a38b5c9fb73fcc7ed8e729ebb3d744cf4fdb9fe63faa7aec92f14e2287437c8a72997732ec09d427584ea0c527a4cde31b55107e641841e9e6b3d7423f848b0802425272ccb591e4a39646d24f2596b23fac8e94e59891639641539055219d396680184011cb139be82a8e6e9e3b457c2a191dc9ddb05fc0bb81bc9b6f36646db91029c430af415f8eec9ac354b426b8d611c413c267f98cac9df337f41048f249d0b45847424ed789ae09fa752c47f20bd021e22683c50846106c0434e85933228fca5f8a549bb707146ed4e739fbe0ab48264333837a0ccc8fd4de3854e0afc6f18217202d109614d8885053a03b421294409ccf006c9b84e2190d64682411c823292137a6a8b91030629376e2e091b88bbb15ac2ee43c387ae0f4c1e1844c9b7728dc14f81230275) (q (ReplayFast.packedGroup 6 0x37a440f40a580ce0aec01180f30156184c18a8137004202941fc93930a960f4c1eb844d078a51dc21188a90102310c54584cd212d029615d80f3004205042a5804127ba16dc82981110b0a3994052898d17b5050603382bb004603cc0558613062a34dc09b874100420f4c1eb844d078a51dc211841b1152050440e801104ba425c1728a6527ce52a416f8a1684bb24f4565907a828311f4621815d01024f541728a171fb5019e7ec825f0e760aec07980230f961d0412e84ed09ca4f1c8d481410b2a1bc4a388809086e0bb415a84e52746081427686f90156019c84b8253130d0ad653f8a8d134a22e4541406780ce459212ec2bb04be03cc01180ab0e820ad4183825d27ba2a2c645890884bb0aec07982b504be008c05586110a964e4c12e4611843e07940d48111022e04d409b802107a647341eb9047188611343118b44856b097c39d82bb01e6008c3a082b5146e45ec8cf834117e50ad612f80230b2a0ad212fcfd9040a0aec079802301561d048108307146e097c37884ed28e213949e3952d27461d5c5ac80ab11da233c73990cf0dba184475248cf96b2530c467847f1e4923b672c8aae8eaf35847f0425f81e640849e382bb0e820c1c3e5821f07ae0f4c672844d208e0f042ea865710f103ce92780f2848f46041e991e91a1d03ce15d824704be1cec29780f300460c5409383e901560fe4545939321b2152c516906f153d097e9278247056603cc18a812707d20acc76582d51a0a097ca3b94a914c911ee7c882531c9d091e09f830d25fa42fc90a9181040a03cc01182bb0f961d0423d87570a9616dc82993930b0a091c37883e91c6221fa123c0ab12162a2c5e682468eaf1be477389cf225a467c1a0447ba5fa42fc15d87411d9636ec078829d039e4e4c345854b0d5223ca079c2bb004613b447680f30a964e4c1fcc0ab04bb0b9454540f391da1cec12e852f01e6493c18a40f3857613a425488ed09da242c01180ab0e8203cca3b844d27460fe46ac8e4481e711ec8ac801f01e6467c86a875684bb0aec27688ed121611f43a09215217e25f42a585b720a64e4c2c280f1179a09724bec2bb25fa42fc276874112131aa434e88f387ae0f4c226842107823982476c2bb09da1d0476582b304be22c42a59053272603c41b982d910f122c676584a91702448c274947708f517a62f48f1881e30a7c14e80f12325097e226825e848f091c4584341866a2c141a08a7e8df302ac4e38a85162e1b741a78d231cc50e8e04a8a8086eb271c5428b3b164a2c5c59b86eb19790a8604c8916821709f4a16407f874601fc59940238046061c15d802323b61d041ba84f1054245b494a816502161be45af42a186ea13bc8ed8741053e0a84093927d10f6483406292ec836f133459c8b0d167e2cf40db8b028df33b9c275847886eb13c45904087928e10fc56940238576493c3a088c106ea4a5408a93dd09de05dc04380232499021e0878113010d0dd6087811327aa234c93e87110b0e50b2011c8c10226043c3888375022a4f7415d84ef038e1d040bb84eb1dda2f7c45481350df2240c01148d3a7aa28dc093887a918341cc8f1482b94fa2a1c5428a89036e29ea123c253048e38ca142cc37050917ce0f281a90be51be60e380211fba0acc9ea80e9146e044c0aa88a9017e11344c686f88047133443980228df31be415c9034885b13bc51642bb857610b45e746f9918240d2309d0211dc90ad615a86f885670acc309408780420f4c04383d6804740f48148023206d207e1e983d7088a0f2a400c49911d905060e783d7088a48740a042bb83ea40840fa8ee4856b07c410e42b3856a3b241598f90856b0ad415d8eb68c273db47bf82c11d6910be076829a885b46cc0fa43499df20d2441543c7814e01dc03a85008667070421f8097231905662c1837121ea05641b982d910fd09c62618ba082db11140b64263a42a10d212fc98d11a507d602181f50a9600842d68f5483eb1ad40fa425d9ec23cf475f8fc31f0e372418c827083eb098c18a812704ba07d478e83e90c2509760fa82631e3a1654a54921523020c5445481c7039e3e5a0fac2631e3a010c0fa831505aa3b2c093824504ba097c01f83e91a96242c9b1933d0e0e0ccc2268e65168a52e212ececb0e7642e427884ed058e09748c08e85233e275a1cdc89912160f1a131c21f0d6a0c1c78e80210086152c1318b2104be48548338707073610b41ea90470ac241d423389a687371c1c99e9363007e2c84276844d1cca2d14a2a426384c60e6c9c084e903e910b61838431208e10b21cdc2630b0e3c7485c83070042010c2a5859503ea13c42769215085e0f541cd91bf208d10be1028245079a11342088621086a515402286f911d6458c2a983bb0f4a1d5469e442d885a10bc02794548e1b0e4c025870c8f931f2421f843b17751f264c8843912f91a7e241848f20bd18862748d1c84bb3f346e6821704b9184ea548405078f0f1c7de45e985863a9a1e3cebf1f863efc78882c30bd10f0e2fd85fd1ec50cce76888f284bb3f447618d691ec907d678e81f50c42049c1f4825d0c2652a4199859506c60f0a199c04316423c742a582ed04c608942c383c706663412309c0430a960ec41b9800f17d652e443c425d9e3a010c2a58621024e0fa41b981f50042091412e94a90f924a6c2028c1b1cea) (ReplayFast.packedGroup 6 0x7bc9be4a29953a28a2636ce211cd5317e024820917e526de1b1818704d920ce31688328887150422149b596de2d9419f8b24936700cc99d8bfc84bb097455749b18a96019c44b41b1836228c24d6c51f0a36399c9b449ab9596529a4d4c13520e5264e169891583ca4a6a40ccc6d136a317c4d989150de232ac4c9947109ca01ac4d589ad13620bb405c85bf07b6105c3e087b70f1620640ad904113520c444db4cab98da26d44d986f1122a088c176830d1352056c3c487bf09ca51c44d589b1135a32a61ed868c994f190430f8cfe98bf26cc62f85091369322e37591ea98e7355c9654c6d8a1226ca635d1b90f121ca43df93f301a1317e48a843f1355310e2c28cbe90cb42dc8ca8865053529de14d829d003e31b20f3ca7703ce2802117c57d045d30f6a21892e984f04fc0e79218984752848854c0b81de1d0a602c4fd05b222125fec03303bd2fce016935897c3075447d8241047e1c4443d4bdf8bca309a5e8cf67042e36f25ddcec51773085c6cb4bb39b06085c7254bad8382025c0b54a6ba96e3e7252cd29b0baa31ca51dca3b14b228749368a6a9703085c4d74b4b80c2465c9b64a219c9e102c7cf470589fa0b745104141a0de3b0c7e882c30281182e77b82c32149156632e8bb8868f146c28f8cb88087152c021432f865e0c7c27e40af8ab202ba1a0cb8f24d22baa19acdb91c0236845f28e1881db0cd40768347068115761c9804b0e0912d625a855d0c16195a35fc6bf0cc92cfe2a78d12950f130c5434b33a85a3d1c43b4b1981d6225258bc68b16171bc435b4b09a94e3c0c10582171d5236ca582cdd5180a0b9257ec6451b752a7e021826c935f3fbc4d74a9d98d60bec1788b4a95231a2c3854a8985aa34fc9b44a7d9026169217bcb53173a0bdc5b744e39d96470c1a041f589c61b540fa49d385f60bc454844ff8a3613fa44bc22300d51d1e75b8f81112e3d6226ece771cba1d1c73e408389ba020a1a3ca9d068e26a24e6d3910e15272658e8a8b069e272a15dcafd209503b615d834081030dcc45480ed01012696331919a8d031a045e84891862628b2406c537270d0c767e6831d1b990cc684e82ad2001020604083308db3403c979901286730ce46dd46d18db21ada215c1a91946311c98b8cc88267348c7ce40f7836a03dc05f400b9f823e1c79e824f001504be36880670dde13a409989cd0d921adc24c8137022204bc9a8842b060e4ba42f583d328ba460c406442ba6a204dc0c48de9062a0b6461582d507a639ec215801900a20a640b1412f8dde019c09791e719e504be09986ef0da2019c09a89cd025e0c52368c06702660c1408887570536008424c86d085d708e4132412f85d6479c09746d18a9e2722099c067026617b22c4c24b1c6d04ce09984f109d2019c223844b01561bbc36892e90b1244146ac889116510bae9748c5f05d5174689782d90ba104ce23e80670952274c8389111139a41c437792e923ce04cc1028899134904ce18a82750266317a4e9c067226e0f3a4e6d2e92595272665483ce935f37cc6f884031b0d26964d2814092a73e544a98fbc934f151c29d8f9a934b1cec4d3865d1349269e6918f9a934b348c7cf49919d9a302a4bec6af130124461538eb291a307c494d460f9b2e0b0c6e940678d5e183c18980668c1f183c4c048b18cba3cd2448ce1d0586393a371c3c11e9919468c58eb68c1f019c2ebc0210b5216bc1eb85e5043e0f4c3778ce307a6317c9a1865087f3224446841419a463e6203fc0ab007a183a033c97d00ce191434b86b10cd619b42a4865900420f4c03f81a9195a4d3c01d8cc9194e328c15394b480ff21fc488406787ae10dc4be831103de191463f864720b20c2c9f1864927860bb41e994a91956175c51b80670d6a01fc277910d103d01fe0a0932305ca2842033c6b505da25f4188830b0c8a31fc3239059086e07bc9f194a90c924f0c1e98cab0bae04542768a37026e04d497d814109d20fe4226807f00cd175e2ca906f0bae13b435a8b811459019e4588a3700cd10ae37182d7281a4fec028842b1dd525f64be83d6930f3b3c2f840bb816e02ec49f497d8d5e25f44c0c6b5004525f62d785a90bca179c4be8021199925f635a924e92a7123475f494d9d420ab472b490989f213ec5d941ef8d6a1abc0f749058d9e080a2dacf87057a3afa2d6cc5f043d07be0f785b300450a5614a8e688ac7260421d8bac8713071c77d41f589fa158c2ce41ef83de16cc1c481f483df00842d685b503dd23ce13c8bfc91db061c63148cf929a257c4a9926d12b122e6832905b09123b8210acde704260854703431b9bca0c6a14ace571c6a3a6c14a8e88916f1c640048062910f16a421140ad890602b2427c5a3109d213601090f08187030c943475786ae3f9a3a2cc8b1845149e2938d428217162c08546f983ae2412128c21104a1188e2fd8e9e8c2713e442646118382475225bc3930e89108e0e98886868b0bb461e42df8b7616f43a442bb86a20cd41a289d2856b0a7c8fe829c84bf097c1a8834d154d097e4d9834b13b9091e97e824684bb025c4a041418b0e50fc92640f3896e06f2052c94115762a9456389af116d021e0438ab48047493c011406781563d243ab8067133228d41a890ce80cf1d5c50440238576019c07980230f961d0430980a509da13949e3910d2352)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3ed41fd800121423ed41fd932d0002429401f81ed0946125477b909f006e190c3fd8677048a3b5482b8079223d07b67da83fb265a00048528541217a146c4768ef70c1600dc2478e0707aa1de47948057020e081410a92cd26e20b1c7f64107806e23a498988b70ea5036625688ac800300049968fd480033ed41fd84031f9a20a41e681ed000101c60538ed3015500063fd874f10261d44401848f0a8217bc01f932d0af601c4421859f0a2617e42fb82c30ff61d44401848f0c4a196c330877d0ea61c648bb874b0e0600dc000810702ca029c03c835301b2304460690eb06690d4e69c8d350e6e3d3a06ccbf300be0ef41dd8413275e184c1b4835280e3123c16187fb0ea645dc06c87190e9600dc1ca86711f1a096c7d48dcf19963d04025810700be2f9403881c1073d19c633880aa83db09141258255278a07b47a548ad891e0b0c2a080dd0bf6117c3e688250e6520a62f78ec48e6f43ac5f2472f89e213aca39410981ba00ac256872f02111cce24093568dfb123c3fd82c31fd11b86094886d267d189e161853d0bf612249bb86268ce3059408346438ea600dc16187328b03128c85d447b88f61024745447b88f63a522a2d351121d105e1518c4c83ab0754666407f854601fa1e7c6db1a950a1602788f2808716c402141fb874222b20e9c2010a4a074c28d828503f50dbe12290c880b304dc02c41598b02056200ec01d0c8507762a281dc86ab0cf48c5432f8172052c1ed8bad0e6e1edc3f884170d8220a211fcc87047d08a68809231141a0f3c2ad94a9288628b41148a0d079e4404918855b2952510c90a8671141a0f3c2e285c72462303c92a9101039a00841ab8e5f1132231c3dd8a648453283491881cd220249546b58135079e156c37e91e706de08a41aa86e11472099a114d4a925d2479c1978229216e510c5084671a2da49541ab8a0d25d235ac0e68671230647a451a849f025d19c650683cf02521bf48f381cd0dc24404918855b0b9217b4974925506de49fc8f483cd0ce2286400894632952099c85b9105141119c6114825b007a19c251cc03d030a1daa51ac041093a47c2506c6b524a9269651a8819281224824c3c9b1272524e62ed911c910309b4805826690f74cd426a85290a1a11e46a980ee8fc314e43f0420f88220ee2106c20f232e083242bc21913491f869dd80070fc121461098bf2902314ec2ed840921e620423c1c53b18bd1d1e1528f6a8baf0334892447b8806423a029c1e503524cf4027805302f1108e18394548687220404b8343127105362eb93c70846087c2d786ef004211ec0a6926307aa50cc9a0447b8dde21440108423043e1e0c5ef4423843e21442d985af0e8e16a4377802110ae0f542f284230896350423d85310f071a74367447b8f06226435a873b1516425c23d865d21b1215e3778057079a261a428c1a903ca087a3a3c5b327c11b7e3a28783113119f687b8434897b12f46f486cb23b119c688a8a18878f0a8c01e83c686e703aca0342a386e6335415185ef0ce232b2151c37319aa02242f782a3194617bc656803b26be4d543a8880310ad19c62458cc28bdf061c2518c6286e706a42f78373199232945f386710cb24d348cb886686e717bc1b9836f05da4c440d5467186e643440d481e50dbe0dbc13a45ef8bde341444a466d9642019a2f7c7ad040a09140d48cad1e12151c661847f18be2c64600442b9922090a148c36313810a0e33e82911f9506366408d330319089e01091d283cf079c1b1822684fb09f4133422783ce071c01091b7050623020f3c13f0cd644f409f83110472071c8c7932103ce2d7c11386510e8e2a14749854d217a2c12113c1e709de2ce409f926f0472071c8c7932103ce10ac8a18c170c8a00843198c37289e19b477a86b1105e19c478382ab143628e41138a0c83cf08e40e3918f03ce1acc2f746718cda311c7598ec7182e30dc77a944f1e0e3ab41258a03051a28122f7d3210ca20af41538645053a3aca0f3c13f24de071c8c78239004217bc19e84ef0c8a18cc33892bb0d5e079c2468e23151519c609f802109de4aec485867125fa3e5460b8d17089919c60e391811d2517be93781c7231e196435985ee83cf19b46238ec7182e30dc77a944f1d4e3ab412581e68bdf071c7c68eb71f16214424684831e163e047c48b4f11663a4a1b8cab5128e10ec55e4239838e08e48c78afd252908e608781130ce20c2c09a887b0e2249f411c942d0a5228dc94a42398ce204d41b881130042071c087815524fa2ac443d80bf04724a5418581c7004236ec868860d0a3e442433786f50bdd33a60108ce88ce340c4087802106e24a54868829f0ce2149428f860d0a0503ce07984fc83631e0c0d84d558b0a14b2105c0330416455a6a5c6cb05b20fe25fbc3db0d1a424482049d59fbe2fdc4ea833f13852fde1a1834d160d2f2e3ea84951795160e2c18bf69a87002487f42af89220aba628c545005a0ae410981e080c312b4025912518a201820dcc53b042e06e488d4d3f8a7634de10b8d0f80962fca682c10f1e4133ce06b811899cf13549c0485b891a216a626c185026e04d46264ce5917e389a671d1a5003e21f23b4c7690b85333661b94648da33bb486686d0997f439466e4a9da42a43b21c4c363153a028c0c3801d01420e2265ec6cb246532ae0f7826c953b) (ReplayFast.packedGroup 6 0x107a435c1a9186505e60d481788bc706a42f1486983523982431c1a91a1121860d491a490ab06a47fc4851835221c23fcc1a90ff116360d4858c909f06a442a46cd83521b3202cc1a900b1210e0d48f50905306a4615481d8352330240ac1a918ed20460d48c168fab06a444347b18352227a028c1a900a11df60d488888ef306a4442476b8352220a3a6c1a910fd1d160d4887c8e7f06a443c4737835221da39ac1a910e51cc60d4886e8e4f06a4436460583521812380c1a910d11bf60d4881c8d7f06a487140ef835203ba343c1a90d0d140e0d485028a0306a428040e58352039227ec1a909f906f60d481bc8b1f06a4a20886a867f3aec7628d970bee34da0aec1a9190e090a078cc7f0352229c01086330c5a3ffc35f86d5186e03c42c7823d28b6007c0ae89df0d660cda078c8a70c5a0cfc35980f123850cfe0d48fff0626229c37686bf0daa18cc3168021186e3bd4a548871114e4c8418883130d66525c5038a051402280c19f929c8d7f06a47ff92bb182d1a46a548a1088ab004422a46278b7e10e4a66862718411a260e285bf017231ac0ad462788061a3205ec1a9048208f469980bd0a0116ae00885aa85a71e143c087730eee522416945b18382070c4b345ab803e36da26dc1ef25d10d4e2d885ab0dea008468941098d16239a047c5c90be1014e02980011fa6136c02980011fa6023c9e38ec480ff04d403f408f80a600047e984611f6a52a410294a1011e003c5f581ef035250d443c408f81f2373c2a5936f07621f5447583cd08fa3f1c0848fa880a7014c7cd86271fa6373ca50808f079a3ea41b48fc701b200c47ea932d1c95023e0298f9b1b9e52843138fd3079a3ea476287ad111a0da49c18fc7011e12047b382ad06a631ea313c0531f3652a423081a90b0a07bc6aa9435088e179c9c483ef29de0064344870480a7014c7e983a109b7019c2304053835252a4102840b1c96014c03d92b52706136c39a8ec5099613547e386271faa11845f586a509f900960128ec48cef2c4c5958b231916255a012c0251d9119c611483148cc30a9c9ec465b9022190e93291d68c4b19747644061805a0182311c65d22ad08fe0d4823e8b6716cc65f461793420254509461386b22c5a12ec6dd04ba2062305c1a9007e1daa2fcc73f0fb917de2a0853b1fa517be10293852951167e2e593cc8547003c00c8efa84a300b41049156820f0b0c08341a9835233245f3804904a21d1415192fc8ae71bac79945218cbe08649b644f59c9a03347e044e1893650da24ac0490cba54448cb847285d30ba484c409f8806027a23dcc3d126111ce108872684b3106c74b409f84b215ec0379169102a027a22fcf272361104e23e84731dcd055e84990a708063a620a8c15109c237840ab43c592e242cc49343ab80962d2a18ec4d528d2338a184c57b096d0b6e16d8cc684ef170413b420f8dce22ba081c6b90d7d036e6df8f6f1ee23dec8d3804b0aa64faa021c74d100e1d4440190dc804b3b0c0128eb90916185c2a7803b20d21e643aa828f1d6a010c4d840259772152c763851d0a9a3b0c764865d01b63afc2ed85ed075600945d48a55173619cc1848481165647b476040db9d8e0f3475d8d970aa610cc43082452046092c44c8ce527ee3ab2012c3af0a9a3b2432e854b1d8e036c0128ebf079a3aec6cb855303d610cc4308ec10496226467288a51d59009632e85210a3a176c20483fb0ae6387475e8805266a01ec89c87cd1d820094265848101ae13d206dc3ab0a9a3b242a58ec70a3a006406d8ebb079a0f1475f83f307f63af206dc01b008a197428f85330aa607ac9b68ec1100a467438189f4811f036c28f80010206032c18e820f01ae03a4047431d8206075c77e80410639083e06d851f03ae032c00083af041e0c74764420f81b60ebc28f81d7077a392c000820f063a3bfa107c3af0a3e075c107831d89460cd2107c4810a82095c02588511db60c745fe8205041226b475540db8002040c1de80cb1c96095c2a091f901b6083c762431d895a17ec3a587030f9a1ec41dc845b1d56104426582d517de0fba107c04b01ba42b437e90a881b747e4065808f877a012c72580330002023c7648eff1dfa3c0c2fd8623095a01b422f8eb10f9e168c3ce820e811f012c12b85410726036c01990b121524e741618489011d040e24a8c8e81b7012c01886fd2159032e72582570a820ef41d980010a9a1eb462084a10022004c26d874301961acc06d804b07aa0c74209810320ba00c483044138c1203746a7903918be4da47954103877a392c2a0854d0f5a310400080130e86128406586b301b6012c00884db04ae040c18ecc6510a23b6c9588691182d040e0198167057a040c39840db9b42382c6f680dd265e120c70840cb8002310400987430f5a0ef472580cb063a368470580db055618043988e110e9612b42418c7c863b0ef40258e4b0196000462080130e861eb412b80330a820e4c18e8efd01b60aac398921b1b5d0c7602580cb04ae00cc1c980e10826503c398874b0e02023418e441380623b121dece4b08123efc1e68fa886d3418c24a83b10022004c7fb43538a82218a19ac0e90aa24f540c4884f017e234a000c59500024cac7da83ff0806000473c847b079a3644740804b1b2215045d98bf2842b061c0f6d363112900067da83ff1f36)) (q (ReplayFast.packedGroup 6 0xf8c1ef456d89f613e42d087a10bce15b469c45e789f2197499b84c512ea34aa2d0c4f90fa61faca9384c50cba358a1f6c48107da34ac6018d630a87197421943ed87da13ec5fd8c11266e0da43cf93cb17fd0fb629e84fb21b613ec27c83df0e961c0c3e383e786d234921efc3690a2e3532196c4f9098d067e66b853d09ee0f7c68f819f08160cb46a683ed09aa13442228ba287bf335c6578035073a0f7c1f3953d0f1d06560ca807319ae150c6b88d21079a34ec6bb8c15266e14dc32e8703100a156610b936c8a87065466b84fb09f2150c2ac8caf1a7235bc608804b07721e843cf87d30fd61eac1f18d4d0b42179c23e8481186a418c6b145e7aa4e0da46b145a19ade13e461c84c68ab30f3468f4543832a150c1e68cae8a87335c0ca8cc50cba13ec27c85431a22156426287e70f361f341f195271a4a0da4695455999ae11f4247848118ae34ac075836923f2349428f8403233a095c55a94e31571150e662865d09f2547a28bc257223506560cf8cd70a860cb403984fb09ee0654248848b18c235c46a484d51136102c5c68399174506561ce819f006a01cc66b915f0f1e1c0c0ca840b1a7611961ee8c14832b13e42688447088a06545d084651731134627d84f709f22e2c5c6846517110e760cf8cd70a860cb403984fb09ee145c2688d77073a353228bc07319ae13ec27b848b0a2d134666b8543065a00d403984fb09ee134428bcd711a920e76205841b09aa2e320cfccd7006a11046b183e71ab901ce1ce8c2519ae07bc03985a1073a145c2ac8585033e26c42db419f89f6067c223844b171e02644bd455999ae01cc2d08543065a32da28bc8bb006a232442f83e789161342039c8d70a9607bc1ce8cd709f650d41e680730c5616146aa85e7088e1bec6658cc50042344c2ac4073879a13ec27b84f900e634c46178d3900de197432b84c50fce1fa43cd882707ce145c406465788fa123c9ee8c5680e713ec27c8073266e15b61dc804b182101ce3d0879f0e061fac3d5880500e6331466585530a6e152c27c865d098a15b423e848f0bb24f749c98c448c5713e46a68d251a92197499b87a10fd6131423e848f27ba3162313cc9300e634522d0cd1b073a30b446a81ef19ae13ec68f865d0b42111427780670ce62b044f9809b172516860f780670ce62b544c78099174d164e2f2905289a313e42684107842e041a29fd119266d1346315915e873b07bc1ce80ab09de13ac0ca439d83de02ac27788d70156111c27d839c8597546406e8708833f13ec225844703de2af20cac6c509ee06540cf86bd17462b3c4c582cb17a50fd601a83df8a7e4d921eec4fb09f21f1a1cdc3ff07bd0d263db87f108321b04268423d9d6e1a7c45c409f9bfa383c7068d9d1b1a027c6f5407d88fa13bc1a4810f022630d43d693c7031205dc28e851f197a54b48c1807d27aa0e6c1ee8711047a09345458fdd06262b2c5ac43dd997a13bc0e386d1115226a463f8fdd036d0e6e61a851f0a3a0e6c03ec113021e4a5493e88d300fa2f821cdcc350a3e54b43d68189278e32f48c1851d02ee044c08784ef038e4f5463f806b026a06f4388823d049a2b2c5ac8a8a86c30a6c1ee829c869313bc0e381bb2302478c09f9215101e049c09283610d660d6c35a86a10d5a10bc1a4851f07ea0f542d0839b062a21a48e79046873749bc9e1884f07350fd609f90b9079a195c93793c3109e52a42c94349a302203c1ad81c7242a478c093842f0d5a1a8435a86b306c204fc092847d03761cd485c84ef00420ec400888ed079a195c93793c31a26213c3228c7f0c8e0fd48d585931b62232c44c834908062ca22c9c13f0c4e22421fac59307ea0fc232bc47d062a06dc102862687eb008433e83f50a4614a432b926f109e42dc34848ed876200441ad81c7242a478c093842f0d5a1a84359812503761cd4277802107aa1df44df90f710522a741fa85290cae49bc42788e7a952226451648b782b6512c64a4877838a52aa11fc877047e14a46dd43e9a4060fa2456ca871509189e0b988bd1a5a34bc113d3491a8d02860e38021044e0284051805102ea3bea256d1e523c5091ea38824688ef22b457a8627181e2b9423b83130616286c57084ad15de472c0fe94a8895b253c0e286eb05da0e043c2877325be0794a54447788ee088c50d4477915a2bd43138c0f15ca1bac10294a903ca4e7c09888e715de253c3138c0f15ca07141c08f711ef21e1425687731eee4b7c23b88b691cf0bec56d48b79dd22b822d7c5af0b52210a457d0bd07a5189e31388ad8a122bca313caf309de2bd44578ae5129e22b40ad87890f7e26ec56d834d15e6253c378947115d2189c57648ad915e2b944568af6915f2bd457b8af30dfe2ba4a388aed071e253c21f830d14362fdc2728af0915b0bf456d48a58f62205213bc277229a15ca38ad37500961c5244fc54126f1225640c81c3038224ea444cc31005a304a443c2d51e891b8648c89e1087a27a20d4c1a90dc10c760d4831c90f706a443d42db83520b6a079c1a901e522160d48bca910706a4643487f835230120d8c1a903610ca60d4832890fb06a4605487983522962382c1a90e0921de0d48b3283eb06a40fa487383523062438c1a91db110be0d4842e865706a4195480183522002437c1a91dd921b60d48a18884b06a4212441f8352) (ReplayFast.packedGroup 6 0x3ce00680ad18ae123408288d7002a30940398445089603cc69d9523081613446954105802a13940068c2500e6041400a88d709f613dc2228b8c802b054409680151849054605681510722135427c8ba109f62e3c1e0927f0db6098a1c8c4f9174213ec5c782cb87824d9a157c6a509f9054661282cb012e0034205812d015a0e8403984f907be262435783c102a231a469d84d508d60abc6bb42cb825a2474612800d025a279c20584fb13e213e44fd80ad006a0e841c88073011a054435783c109aa31a46b28d3b08d60b2c0258c1487bf13ec4f88b8f012e25ea18cccd9156904b603986af015a00341d08c2500e613dc2758ba3081605446349381193613c493e86b317862dac686846b091a0c643d440ad801a309403980ad020a04b21cec3c1086904b61ce812d00e6309435786b309d625bc1368ab4873b13dc09680ad02a22e8a19ac76f073904b661284fb09ee13bc19a84e512f204b44f74335888a235a0a8c00d184a01cc082c40108161abc6a840fd89de4432079c1ef188502b646b80ad088a01cc70b84a5001a309427c80f317422efc20586af02a103ce46b80ad083601cc70b9366815b02b40398e1701e64d9c07e40f391ae03f40718083020a141c28284e50a1a51a4079410580e6003461284fb171e102c3578c25001a00d46b28cf11ae235dc1ce847f238a0c2207ec8d7184a13ec27b84f91762242427380fc815b235c0068c2500e613e40eb90d10c124f5c0568e170d5e0cd40088105083611149688ba1177e102c0a8cd6508fe35c2082c08307e6168c3598692815b1294039401589ee2e8c4fe809713150036039800d0d5e3484612800d07c200540568d1b09e2309400683e1002a02b408283ed07be13dc0a884eb17850546612800d07c2315400a80ad00e6120c68c86b302a2203a1f6c4f718dd041661283e1001a005427780ad98aa04141cc84fb09ee02b427289ee820b01cc05686b31a020af44e540ad80e6059c3598d00802b005461284f9015a03f44fd8ba1012e262207ec4fb09f211144f68b8b012e25da056c01509f613dc27c84c1088a139c5d8400d87c2005403984a10019017ea918d2a801b00341e690b900be2f7462b810518cd017e1e68c2517d2017c0568d391a06085c29d8253057a350c5f940ad87ba1e9438d804b1b02085c665405f879a017c3d283dd1965017e0398c3f0026003c1e6871b00be34e46b780ad0096358c6c088671ffa15d426b8205190a1a947f5881480bf1d5438d82170a2e017c6768d3a80bf1ac4039400d984a0f3403990b907da059c00686b317e100360b38073001a1acc683400d82ce01cc00686b31a0500361c9819f07ba012c07e87a50e36017c045800c87db13ec5ee8c5718ce14ec10b8715012a34da00ac3e1184a235403984a10a9a000c6208013002a217ca9188750c0e0da47fe857511421b8c272807309f62e3c357840311550f9e3d68d1087c332bc1d4c7ad00e50e7630080e108c50c2629c83a6820b085c0829336855f14fc987419581c6141427e4073832a309415788d700e6335c27d803f07c20e7423e83b1079a14cc5d58c390752110432e848f18d2317462b887b005a085ca0e85530096316430d8308875313ec6308d6f18120ea4698439d998a0abc1f383e111ae335c1ce83ed08ca12161e68c5688cb335c61487c30fdd0fb666b83e7073a0fb45fd43e791ae0abc6b783cd1a72067c60843e1855e00fc0398cd707c20f9c2328d771ade1204a9387d70eaa31448b58cfd1a1606140538135026e1c9a232c3e107ce335c2fd807309f614dc1f684411ae234c40258553096e15ec2a14441889e12042b643ed855e0f3446b43e799ae17ec0398c1118123054240865d2a4e1f34412935a87c3235c15783e70e060f341f683e118210fb615788d707ce1c0c220849d007e0ec428f91a11fd60f340398cd707ba34ec69c80eb09f24cdc698865d176e0fb2220c8d7055e13e46018d63262a0f3469543e799ae13e43f383e71aba54e46b143e7900a1f9c3a588d7055e00fc0398cd7093a03ac1d883cd0a66147c8d08feb07ce11041f68d771a7619742ac444189f254e460843eda2d646246858a370a2a336a1f3c8d7055e00fc24e83b10a660f34402874b00e6335c6048d711ade34c48b585212236341c67d8245082d0f8e03d80790c4d0abe65783e311ae335c1f68c09005e0f9c630846508820abc6ae878f09aa1c0c8a783dd083634c21f3cc09005e01cc6b88cd706e6357424283e70a874e0c6a44039805e00e45ee43ed99ae2fa424583ec88cb01cc66b8d7118c2352401c849107cd0f8e0ca83e318590fb627c86d687cf0e6c3d3883a87c7065461d819519ae13e424586d717b10ea63d193b2832b065466b80731156217c29e83e311aa00d4205848b07521e543f5848b06590f8e1f6887506d2228427d83e30f5e1d54390840307da21d40198257273a4cc41f3800287db217c24095270f9e1fa419643e782ca28d21efc403081634521cec4f90cba239499b419f89f613e4a92419580e60654122819f07be348401a839d1a7635c40398cd70916457c3c7870308c90f7e0398cd7079a34ec6bb8d710a8630520cfc195048a335c27d84f9033e0f3466283ed0ada0f7c32e84c50fce1c0c3cd933707c60f9a1efc4fb09f234e4608804b07721e943cf87550f56))) (q (q (ReplayFast.packedGroup 6 0x178c3484187826a01aa0c2c6af0015038e00586af01c5054e09a815283073da41558ec68007000c1cf418180061ffa0bfc003034105ee00187fc82f31a9c34d84fc82a3388c0c292d2825b00ec01b8eb881c7088c09681770226002c08780e30d661a9434c81c7060e26a40de8711103a087a096c0e3001604ae35988c081c70e24171813f07120b8c8ed800b0d6613c40e384ef060e0c4c94189df252a0634a4b80e30275041632883551221038e0948acb118e2a2a05fd283227101f675c8ebd07fe3b1a03dc021189d017e37c812a8017017c11184ef017e0d8c1ad8105025a002c94b898d01c5002e0968105017e0d6c1b1807b00fa002c27784eb09e21ab435081830b3e11341ae8829168a21e494d8d1d02a20f341e0906b1dce06dc36f8ac4825b041405f835b00fa002c02f84ef060e071c09684eb09e21ab42128899037606da096c105017e0d8c096835b00f613bc0bc80e3825a02fc1b1807b001623dc88780e282f3021c11d898c825b1ad405f4105817e1ad497480bf06b60d8c03d800b00be13bc41485cb289e42dc545889919c2087a05fc07b0016230203dc18b001613bc27884eb030201ec03c80bf02f2008409488fb0e6a00fc7738ce5167102fe0da800b23c501ee05f800b09de0994a4b807a817f01f44c0805f017e053433640bf831632fa005c105136e04b4082818900be13bc65f817702fe0084183810f022604d44378711017e08fc226898d06723abc005412d82ee05fc02f802123f2087c28d87b1060e04d40a98700820b4f1c033407d8626017a039c64f00e6229c4e98a0705de280a02fc05f00f903ce13f85e280bf017c08a80f327ba019a079c05f0312017c0c3838909de375408280f31515041687284f10712017c0c38dd500fa45b4277872f020a1bb4385868b10d5041618a82d5024e12f44d58a1081e70e2402f81871baa13bc50b8a1080fb0e24035405fa2da017c37684ac80bf05ec096810501e601f402f835b071213bc0e381270e6e220c18f815127ce4a6c2f5888f241d05ee096810500fa092477182c3085904b6082807d00be0d6c1c494a9025a4dac35a90b6825b03cca54812d05ba11820a8c27910a904b6414805e820b062c02f40f381e61ad402f40f381e61b5403e805f071213bc0c1818b02f62294a548a2d113242dc2c5886481e7017c35084ef00be0d6c3bc84fd030605ec473855f0f62080203ec0f31132017c1ad8389222213ac03e838922da04142788aa4820b13bc1c4805f067a251c07981c5025a1e043bb84f1020904b61bc82fb142101f6773818b00f904268b684ac820b0d6c550833d051644cc2758ac281e70e24071c4ef151501ce53f8a010c9e0bd44538a7a80bf017c1c484ef00f5017e03982ed0712017c8b681c701c6476c27584f10d522c8409e81ab14520b248b740738712017c0e3807301c741cc17291e10b0e220c120407380be13c45908ce509de019c7bf8eb51ede124459c405f9182017c87284f1071213bc6af807300f733945454073815200fc65e90e5292e01cc37681090e1501ce65f8ce50e7628b45a18b390ad64b544e7405f871213bc46084d319ca2a2ca4b80790bde28b201cce6d03321d7a006c0090dea18cc0108832801300240068a9a8013002437a866b0e9a1524010862d183a210a00ac47f1f110036004800d0c6a2c82006c5e50012003434b8810801b00243ea820680131bd40108353136216a4689400583623b2a001ccc50006001424680e2800b000c002800d00e60024688803f187e126c02f4009995e000c00680730a9a00fc1e6952329a621d2001c00500120054001848518a90056004800d00e600540be803900f601e409b83a907c62fd467c8d1519261ebc01682130ec61d54055824522fe076c18b82a527ae337a01cc00d02fa489a00ac009002a0034010803901e605d40288c4e81e70024006922700730034039807500ee22a435f90d119ea4cb41f18d19066a337a00ac00507ce01ca004c00918920034039849f01d600e400a817d217500e6006807512350056006803d002a01dc0ba80a6802b01cc24f86070d7e4682004c00918ba00e400a400980760034039801527061abc6a280091ac9038e27c80e2802b13e423f84c709ee13e43f387eb0f9a1e5400a845a81c74ed48344005800a49ea056c03d01d6489c2f980a8806b00b410481de80130ffc1cd87a7235d0016039854d000a003485e847d093605446ae4005801a01cc9968009000a346a004c005001a01cc004847d0906085401a400989f2002464687ce801313ec27b84f908ba116c0048513077e1e843f5832c806b0034039851918a9001627d84f709f200d423f80ad08ba116c002812c815b13ec27c87cf0fa61e743ca83b70772142c6254035801a01cc01a8487042a318201ac0350f1e1c0c082403589ee13e40cf845d08b6001400ac50f074d003600680ad01c603cc00a803518c2121ca8c819f8f9e1e74082c3dd181100d600a80e301e63094006803509f613dc27c847f020a117422d812d8012143c91b83b8820b003407180f3002a11fc612803509f613e43e787d30f3a1e549d083b6802b038c079807311ae041400a8507025a02b40068c5d1aba12340a8c19f1805038e46b8105002a141c28280ad001a0e8420d80e30efa091a079c0f31a6104b626a850d10f9) (ReplayFast.packedGroup 6 0x45ac88d84731f0e52940838f1082a309fc14381d71f7a3efc7e1865d04d601047f2853b0aa205446e4843304a22fcc7d18f11008a054c56f42879f7a3efc7e1865d1eea19cc796427f8f5a09aa138c63b14ca13fc3018223043e0f5409b83070dca4d02135cfe503f63e547f9824504d64514a5288f70c5e3e1a135cf9503f641a43c888070f2a200c7f28fbf1f7a09ac7e1865d21b909ae0fd8f951fca348c1388f61054e09aa138c27103f63e547f28ff3048a3efc8348791100e14ec07493d1079e3c443f985d90d9909c60fd8f951fca3fcc122889683f73ef41388f951d5e11fc7dd81fb04e21abc75742798f5a3f0a138cdc91f7e3ef410b82711f8612047dd83691f5e4f1c7df853b06e628d472288f71c8605944d9427188fa010461f426b8d623e1a0fdce171f5e3f042bd81fb240a132c8d7878f0f360f94034806f12363912131c6b30b69095609393a48497025c04c8818849301341508818848f4c7c4ee423f855a3da211dc01707a5084e2aa821126a649145fc4195888a0652104c1c501721aec912413983e24b2492891f3237a1b6c118828710d604e20f3c0371ada018a0edc4091c9505b608794a8800b00141594023a0321c1435186ab0045056615c874682571df41e940f7814a07bc357897d1362261c095864b0c9219cc00581ef0b6e16142c9869d0e821aa435a844d0042019c5e693c7110a0ad40d787c5075a03da052c595004207bc0f380670a96142400580ab02da261c22285930a5a1f2c2c186f109fa076c35a86af278e25f4276888522e20564172864b06c20294271823c82db07bc0f380670a1235542a583d50d5e25f43e591a309da538c0b68f050761079e28486af0ce625f20edc64912f9075601f80ab014e07bc76941bb8b56401a0cdc2170cb5065e2bf821704960fec49c418d8c6e439c9b6418b8b5e333a0c3c5fd007645720becf4528ba22920bac699055d03860f785ec809b05d40c689e5030e0134261817d13cd01360c38659009a266486b89e9033606344f2863f1a4e20e441a878b102e03844ed89e70dfe51c44f086e1208103860cd815b123101364f3850923de276c0c3818d13ca40ac4e8804d098605f2026c18d13ca066c0c386e9123207141c087850ee64a6496f883113d21e1c40b87890f7e1f8c31f8cff0cd248b40cb85fd0a6e0ecc07083d5086e11144f0818b01721a34a7488770af601bc014804c8337066c4ed818723de266417f89c28337066c0c3418d93ce06340dd913513a106ee0c3818d284627a437383990dc2278432c864123de266486b904105f213b440d89c313c620c430f8664830f27ac0c389e6831724644f486eb13c21b8447e41878376061c4ed8311179e01aa0c3c18b030e27820c5c509031627944f486eb123207140dd8999298e10dc2df923513a20bd4a4891ff11fa1e1410893f08377531c0dbc44503430c4c8da926f0ce647443d6819f83260f4a0c6c9db13ce14240c6419b85fa270a0c6d29f073224644f482ed02b61e243df81cf0252278464a83b307a64d9c51a813a831724644f485b90766279c0e794c7031610dc4dc81870b8202dc4f0818d0831062e2dc83b3123227a40e7818b13c232540c6d1470f820bb43b0418b8dee073ca8b85b902521754400813a830f1bdca38417d89da278a0bac50913cd04c66e98c5f1e3104be5cc8271174d041e074939881c707bc13540ad8a6e041a054c65d006e0b0c4748c070ea2144c401910680fb074ca54400d80121bd42f585c525d2149c00680210cde066c1e9854d115d01ee3258ef480ab1ba443b4017879a111c225807b015202ac00b825b00ce1b24974933d19ba171ca288ecf0d6604bc2a784f3288a356a00bc3cd00f6019c00b8ddf208d005e1e6807b00ce005ca548ddf273d005e05483cd00f6019c99e8447001a005c29283cb1bbe147c2948525273e3c043384017879a112c02a807b0152019c0558ed3014e02b413293390042005c0718a5f026228b415e807d14a504c675b81310bfe294a098c48d1f01038e28e851b0f75005e00b8cdc815b019c65f40a9879a01540068229037616b4256407b827e015622383cd007a0154103907500f602a405681ef25d501ee83a807500f2477c111813080ab0f1c0be817500a201ec09a8726801b003401e844700aa4cf40538f1b00ea01dc280939480ab111c37a800d001205f40ba80e300a24e5409a91e70ed5003622380551e360034965405580aa478c99e41859b2609546c2413d827a4b4a0bbc4fd0b3a21820aac00b015505467e0824504aa23dc20b8f86827b09140a8928f1e7d04ae0f78850822b23fc40c8aa315662a041668aae821f1b3c0ff410980423072071c0511e3502c613780b1186d002e005810f0c6a04540718108821f04ac1c4800b02ee043c93e91db2781043e095810f038e0e240058079030a4a0c640868b02aa1a948ed89df115204f408582d909f9061600586090dda18cc453823903aa1de20bbc12b0712002c010929502ee061464085230a3a162c2819282830b04ac0878185071213bc0c58105031905de94a812b021e06141c4800b09de1b2c36d85eb02ee04140c3818da92e2a2a0c3cc8103ce4a0a0bbc18b025503ce07982748257002c095810f838e06140718389001613bc0878113030e1acc352869902ee21bc98e8dd50e22)) (q (ReplayFast.packedGroup 6 0x2d4c17a8043089611148c38b9a83b3023c5278c0f12da2dbc0e28b990dee1424a3894c7246a2e6c5c4843716a616fc17a949123fe1e141088da70ee62d3c96f85b91729023e047804303b2112c5cc408f83b20e442848437011e09820eccb9903b210dc1c893ee83b3293c1808b6f164a46cc0ec8aae860325b45cc80431736430c18093af088a2e221c8c6f1173108ee11d83d6871f456c021438d86be16ca128c2510ef10c7618e800b13410c7618e8a670722074431f838f14c2130c49881c1145e187c538838d14920d3417e8666872329c437b8a2f071e2984080893128e2296c52a831f09ca29b218eca71071e298449884e5101229545368437012e0c741cc8a5b01720c7c2468448863b24c453881cf14aa025c2728a6d02ca06a440486f1071e29841c895170c9216e418e8e89145e0f6c0808a5b1c4a51bc400439194e21394536814b1262295404b838d1492074451786e905fa27621c7c4ed14e10e36a7d81e7071a0d44517438d82ca53ec498861709ca050c53684370296184405c844514b50c06527830117390d3e04a92e5069e39b43c481990e7a0dce9cd81688667002c2a842518536094421740c181821a0a00acf8b002a3e02142c2570b1109ae199867303a1079e1b98ac703ce10dc56994c70509079e0f3800b1031079e5698165129209ac55b81c106e62b1c0f38acd0de213945689471157e02e41ed80d10fee211a1b9c4ed15a5079e56981e709da2b1a0f3cad303ce536c569828583ce2a3456b838f061a284c30f91710d6622320f3c4ef12922aa40f38ad7298e229c21b8a99151a20640e0832f05de0de43c4826b2281079e55481e709de20644a484e515a209ac0a594191a5109ae1258095156d09261249501050903be077826a86cb0c042b588cd07021b0c26f40b3816602d49a2435d889a106c1e9426384c605aa03ec20500f906463f28729095e06740c880d0801b002c1e34009801200342f6435ba8ee11321aac66303a10a8e01082a286a71014021434b889a0d164c6804286874a9486f4339a952223a19ac3d3277e0fca199d03f068a3de2197c34d06962062196c3130ce50c9615f90ca84a7094c33042db88721a220d6c1ad05b50c7e21d832e80f3004403c42e383de02aa164c58d0a610ad60b28342856700ac63c42af8a722cb2127c24f14f90a861bb8bd6851f08443ac42899d1a283a143ca9305e62ae2142c3a312ad09f6125894b0136247a0e8ca7309ca29cc13e8a570512287ca118a75126610fc2778287015628542cd89a3013613b453181d10dfe29bc1478a5d06ba11141cc82851d210a3e21f85bf01721ee435c8332851324cc539827d0512508c53a4289850e2854539827d03a21bfc1c684ef06ae268c52b8a3d087e2ed2143ca7329f609f652b8a7309de268c5258c97149629cc27789a303860a1c13e8a750dd60dfc3c48e7112650a1e52b827d14ea10fc499428588a229a213ec50914e5098e2fc8492830b1bb44e68e2c81bf0ac409f80df0446118452b416783fe098a0b1c7d11c91008e011821e8263061412b82531bdd01e600f8079051104be0058364822f070c0e2891682271a1c44040f3a9424772063c113022e031a070cf7d1b7e3dbc7b9857b2649031e01e8cab050e04dc09a82ed03de099c1ac835f048a01040098011001e03e435986ad2962059c0268c2301c21394284947102c61404063828504fa04c43a28ceb16de2e6c1fb8b6481c300f40208cab03de099c1438135026e059c35686a106b20d7c12284f301c20c2c18380f3025d059e2038167220904be020812f184503ce88186552222136407940e1808200f465582870d421ab409586b3296207bc1338359048a009c00792a101c208044958131220a2ca476f823f27163ee2070c137026a00f40f78267048a0104102831301c2059c882948f174a2ca45cc848b1dbd03860f78245008200f4203804307a203846118bed025d0a1e01e81ef04ce01041438407220a4ce41e94287807a32ac0f78267044a0d641af804d050e13940e7850923a21acc6298127085e05645898b07164e1a04595428784461184529415982b20c9213fd45f10d905de20e817684f307141bc87890e5245543c68ad884e3172c2e385c92022518a135c58f08f103bea1280ee84c752a423442618ac62e62128c5cb0b9250920fdc00b0099079e37486e71551075e1558d9682cf168c2c8841e82a7091487e824c82a31b6c25a8434817b4b544624043817a3f0c021826300863afc05e8fc302a2054c24d8fbb01ba11f47df853b1fca4c4a0a9cfbf1b92010c75f8fe50a7602f47e181510a9a1acc85e8f870b6a23d472281e702ce350a0a8c04312a602f47e18263113902f66e48fbd00863afc7df80ad891e02b2021cfbd1f7e3f94135804102a2152c02186590cba3f0c253863b09c202940058f5d04e20462021c26b1fca07ec7df87ad1f86010c0a980bd04d605443d68bdb050e098420b40bd84d6075c7b087ad1f863f940fd8fbf00863914019826b02a21eb47e18fe51f7e0a3c8948d3d1eea2f6c12288dd0b0e0c9c05e41d784d607ec7df82790a760ab40eb415183f63efc29d8fbd04fe3f0c32e81511ec221640ebd305105a1d540a9cc311b9105466e48fbd1f7e09fc7e1865d03f63f041358151093a3eec2fd935b104e201c4168755050e) (ReplayFast.packedGroup 6 0x248c5118a2509de056c4ca87891ce20cf458540e7886e008c176802101f201040058137026a128c8fc818b023244341e6851b0a3a007c07382010606111419a815f16160b34a54831d144e0c3c49182db14490b3619e94a9063a0b34187ca41132e2494522831f147d0b361bd87890e7a1efc166830f24b239c4496430f933a244c654899a859b013404782cd14a10c0e226841f0f890c0602194c71cde531c158831306160f545a7833905620f5402084a300160464073818b298e04dc37e84290f89038e9e1854d265a0c048fc8c412302004436d86450d6603c48cf80b128ca038a180c6db0042171c2e28c72846f1b64133823726c10bd617a82f71dde123c84142f78906120476442f59de2421c244908085e7117c75b42ef85ae46b2172c35915210b8e19789c885a3197c0e842cf84221252162cfd71fa602a47634293842e371a148cb81051b0004a08428b8522025c4aa42878e9615f423741e38a82078a13ac0c70df108ae21d8b10844319cca5481e98a5e074205ec8e30cc602f20e6c1d504d902be9cb80ae83930a1c54041bb9ce233420dbc245097104c612280ab02610276003809c829b16fc0a6417f9b360aac6eb414d8dce17820a2c499023103de5a282028187444413a40a5839e06a201cc03901ee46cc01cc983001627dc0e08b7f00722cec1a6831d05f60de43c4873d03762f1a01ccbc70072002c4fb8983014a079c04a81c116760d44a63843722821e240a28b7f06f2030c01c4145814a03de005814d13ed00e605281e7178e00e49238b7e80732a3c5e4800b13ee260c3748038814b02948d98b7e814b029407b8b3b01870bbc4538b56814b0ddc4c180a5178207245e4863f036e1e143b98bc7028a02dc0618476828b07245e481b70f0a1dcc3c480a517820d9c4c1800b13ee07048158b5702424a640bf828b028a05241578b6883930c4c0528bc11306002c4fb81c116760d3493788a70ce645ec8688b57055e04845b482d106f1029605283131ead029605281cf178d02965e391e901f22f240db87890e7a002c4fb898309ca2f14052808e8377002c4fb898309ca2f14a7a808e836f1ba400589f7288e2cea0b3c12908d9053604781e7178e2cec1a886f31306025c2728bc5029648444c18611017251c45d740f797920bf459d40c39306067405c80c3175e2d5c3478992818702dc05c847711a22eba052c14b1759019e19585448047002c03380230a96059c0a686ef0762003c10f80a50be247d421140a58046059c033854b029a0ec437787670b5200441f98013186a00841e6844b0bca460465088630f89008e07b804300ce07bc6aa854b01ee00840528167131a1f2c8d18583018610c4011418b801628d20b3c0a5031603dc0b3418b83de0084033854b02ce50d439f85a90316306c33841678086002c35a806705c606dc2a581ef037607242e485c706e2059c77982e4839307bc033854b05c606ec21b92568377423404341b7836e10dc93141b783de019c21b8d551125043634580ec81ff0a4c5e840db86b220f2047c10d039207bc07f8477011e520c4da408f81b6023c0e681c903d20d645b2800b009a06dc5ce80db05da04345b7896d038a0de43c087770f121efc3c2877301fe11dc5928245051a4a8c167832103ca0b1432981bb1ebd07a604780db060e2d4c176810d16de25b40e283790f121efc3c2877301fe11dc59281c903de0b14a418f59051a2d9207fc00b01fd07361838b5281ff25b4592810d16de071406d82ed011e0814478804d069a0de43c287890f021dcc3df8777036e2e741838b530c8204740e680ff058a08845b282cf051a07a46de832104564d12110c0db05da04345b7896d038a2c94026834d06f21e143b987890f7e0b1407c918104410b1604780db060e2d4c4b682ed03920a2c8969299172a460c9b384db07660f045cd8c951711088615781c8839b023c06d896d036e0c1c5a98b9d05da04345b781c5164a01341a683790f0a1dcc3b881c9048a08141108137018e154437e81af039a2d94157c359233d0736167828d058a07a40e68dbc8443023c06d896d036e0c1c5a98b9d05da04345b781c5164a01341a683790f0a1dcc3b881c9048a081475b8d9706b22d9416781e9058a073630e8bf2836f036c189808e821b023c18680db83922f3c0868f7b16de25b40e2808f039207bc0db8b9b29221e243df87850ee6073423b8f7d1b7e081429a822101be07940f88f6f16a62f8c96f804b172a036c64a83c1171107364b6808f039207bc08681b7173617045b781c529221e048a58963107d06de12282050bb2037c7bd8f7d1ede1444157410d9732023c81581cf05ee06dc08641c9839210dc4048b9883932e64005804d03922e6c557808f039a0bcca1d8b6e85e725b43758038839b1bc40e48b9b173a1b9c005804d155e023ca38896d04ba2e2427280b9172e00e40a58b6f0c220cf47ec41c9801625b40e48aaf009a09740e081cd16de530c1bc87890e52034405c8b89088e010a0e6d231011d072604782f516de07249188b9a83930bd45b78aaf011e25b40e6847703923f640268357176a2d920e6c1cd011e0c0c1878b53173a0bcc59242f592da0bd45cd850917310bd655781fb0dd60714176834e84c30d7c1c541d9887a4552047ca4f011e07645cc8c0f16de25b4a639235086e)))) (q (q (q (ReplayFast.packedGroup 6 0x8c0348007001602ac175948326c6002405480ff204a277c18a8e512a2d02a6005936300d21a2c40880a923ee05d416c89de8153002c00381d500120c540528655026501a6003802302aa002c99e9363278201a407f80a91da60994930946504862044291831503fe36620cbc2db165d02a60038155001601a499e8023060e02a2099d28925d903fe003924e81533b4c132842b043d01a6003924f0152002c1e380ff00d20c542dc86330c5a48545a7884c81ff001c0ea40698626055400580a50152001c01181a900d2068c0d3864d18b60f4c8028639096a03fa034c00b014a01a207fc7c504b20f5a054c00b014a1954034c00925120d2a003c00b000d00de76286251d8500967f980fe800f009410283c70046001c01b8fcf265a0b1201bd33d26c653dc05583c7004a1c1c25f80690266087c11d8205048a008c0cb80370bee502a01bc4bf00d21c1c10280ab048a53dc3a78813006e36d479d8f4104262fe411640378156091425f80690afa1d3c4098707040a00dc054804310ba110c2ed800081530f34109932d0151084e01b87530e3209bc1098ced1f5109be01b88c71eca1c347d34213806e1d4c38c80ad19da4cb47d641978e0e3ab475e8ec50426365c0cb8753005a010c38c83cd19da3aea109c0ab048a3b1488d8d9682670814122802304de04cc1098d971d5a3b14143911a845b0f3402142138bee00dc0ef874b0ea61d3c3ae8719102646646da8f3b1e822fe46768f3882673d0c7638fb70bee00dc5154007804a08141e394f70046084c1378b45043e0b1c0038f9d030604ca003c26f29ee02ac12283c7004a08140038ff30d6641ba003c9a7025a3cdc6e181df0afa1d2c3ae822d000e2fca163c3c701560094102824529ee4d8c9b480f518ea14a47738e971fe6430211dd0c719c104ce7638133091a3f3a109ccf7004905066d28f9c80fb067496d4075800242ba012c02507a601f40558245004617dc1e38025025a077c3a9879729ee4d8c99e814117d642642b0939f169e4fd403a82e904760f5c24b8ffd09b20d6c35285071dad050612280230bee03fc0a081d39b2e3a9c3c18ec482833fcc2468dcd18be3c4a07fcdc318be3c3203ac14120de376c8348dc31d7202b47cf402580fa0f1c05594f726c64cf438384bf007e310403a802501fe09140e98d971d923a9c7618ec5005a188a0e9c023048a02a41e6804302be0c740e98f131f663f3c1098fcc83a717dc1628c5f0bb63c5207fc1d3273e2d1436383cd063a010c4949160804b00fc62084bf004617dc03e83c70156091499e82c7217a146c01283d5006e502c3a98719015203fc0ff93f51abe182c283859e8153374c6e780a91b990b1e25f8075007e3104383807d078e02ac12294f7267a0f5400484ed145a11345e6860f11d62d14a5c87830bd103fe787806280fb0f1c055824529ee4d8c99e82e5059212fc4468bbb00ea09143fd874b0eda52a403e82c705aa03fa164d363015609141e382e520de0b246e1860f22410b2683782c910a50b9699694a12952214c63a8bd105ca12345dd42e58592075c89042c9842e448447594a918ea20ba010c02105910b360108b3e82ef00840bb42a98042309a142c0211ce908ae0108cba83eb008465a418f804217320b0c0211219043e2ed81da81c3166c04740cd845638f200ac01522e9027601680cd013a175a03dc6f501ce4e548c291e700f5030e01080e7199d029e142816080ef40ec07040178dde1d9a004c00901ce1bbc8f3800b043e4cf407386c9120a0c1c11140098dde039c8f3800b267a14240b680e70016055411d81cd04761bbc073818f08d20554996838d007e002c383933d26c6160409f8a530086005c00480a700ee41c48f380210d4219c4974810f0552030c28f81f5147505b607386c902d90ac617d82fd03a102ce01680b2853f10dc0af428b81ce4ba211cc77528b102160428b0e84571acc72742018a8e15c442d41ef81ce33720dfc0e71bb106161768663272a07420afc0e70bd904d604b822a81cf07bc0118896808b011407192150562011418580e70c8a28c2073c1bf030a04d40af82b1008a038c01081cf089a039c9e1823904020c9c383830b0626008c37682e507f2465400d807d1421039e68b80e684730ac401181c7a9921c2a0dfc2b1008a0c2c322829c830b0ac402280e30616071c11c9215085d057ea638135008a0ac4189830b0dda191495d829f00362054a548352826b04d40098c410dea0ac40118da8826b0114158830b13be0f3c96540e38082002ca9a40458562038c07380450dea008c2f540e78cd605d2022c15f06d20c041e683d905620c4c188830b2992039c21b80e300460bb41d08303037e071c0e78707089a42e4208830f059a01140c2833d0642226409a8b4316522ce417a828b081a1ed43c5946b16390a2e2cd81e315161d2c1458d7a86430ac418594c906261bb477a8301089a0f34310428b8ace16f472591ff05150c3e21b94c906220c4c01182ed113252a409a430386020ac4189831106165324073843700460bb444c813529520ac418983110616532418080e70276049407182cd8dda213a0afc2b106260c4418594c90602039c07182011132057a100d2151799057e15882ed00460c4c18894c9060210dc09a830b01ce073c37b9181114a52a209ac31d145a) (ReplayFast.packedGroup 6 0x2ab203ec96b12e225940a685bf051e01f420c414587a60ecc1eb8445086e13bc026800d0a120684a54856127c624041829235012216c40a2826f03864b6404a83c48387079c55685bf1199051607584ef018e05120d0c4ef009a0bb428489a5149a0c744938c950f821e2c2b994fb012105ee1e983b307ae111421b816909de01d4026850902f60684a548a4d063a249c0e08bd482f705a40bd81a1840a14ac6e1417b9bc612ac1e9856103ca0f5c222843702d213bc03a804d05da14249f18305246a02442d88677069a0de43c287890eb61ca46e183f51b9a1e643ca87550fd613248eb821b0ad60f148aa8b9082d3039c6e884ef00ea013407390791f3a52ec6d2809527d1055e6e888671e2d01d6073800d220a05a40bd84ef008a068420484030f5a01d400680e7094647e400085330386055c32e82170316038c20182572696025c4fc848103ba3fea0abd07f079a055a0e1c00104ae34da0d0c7ad02f605a42778075001a039c25181a11fa6011401480e70cba3d4c9a4873b01c6070c19883cd07fa010a0e1c2ad1fe9068602087ad005242d484e839507fa01bc10b8157079a422c0258cf3268905ee0bd800d01ce39320bdc00d01ce441428480450f5a13bc03a800d000205ec1e68043094647e408783fb0a3e00e474784810cba3a1c3e483991c5505ee000816909de01d402287ad001a05ec741865d01c61cec1568e5282f714d40bd90d31a6d05ee32e81eb0316038c39d82ad1ca905a62778075001a039c4d787ad02d236546c58d9307f6010c1e68d89282e07ac0c58d8c82d3073c073800d135e01143d684ef00ea05a470d8e0307fa505c704865d079a00cc13e8df9048a154c7a990a282d3039c00689af00821eb420184091c0a37ec25191f9079a505c28d851f1bee19740f585530066095c10590a31bfa36b410280eb1c5622cc42486be80eb00340738e77120e0f3403a81299bfe384c6c7407580ea003473b87ad025239fc12380e3129904a603a8e770f5a403429b8029025242142518217048e34fc8cd861f0db904a6201907d04ae34fa08fcc83083e072c0de4103816219ca048c00b0206023c04880fd16e902465bc809116e9040e2768b7481f7037c10340a581f605a2036c0b10659018e2be806d0052018c9a287130e2e1d743a4824f050608ba048c65901222dc409484ef009a13945b9814b0de251c45b68809086e14245bb82e30c3e029451f901d0ad6410440d882110621dfc8e8810329f237a2052c4ef009a04040488b71014a04a44b386f128e22db405c8809086e13945b9850903422ddc07385b111c240ac5a491d108ea1dec5ae811f01a2025455183590c26070c164920515c6089425d926907661da208fc64106d616fc0a587230e4a1ca40bd87390cf619fc41085bf29d217842b48565238e445a048c9670de251c45b680b909de01342728b730296202421b850916ee16c4470845105c603f40808b79098618fc30f82630926024404587d90fba1f6c3ef83490e56205c25783b522aa410408f41a196ee1b9c5bc8b75001603f617586f705ca51c40d0923506060c0423e82fb039e03f41514303924a29044cb8101063e139452242eb88fa1bdca3881a1147e0bac91a830101fa0bea180d1cb08e252a217dc0450dee0f4c40f92bb0ef90bae02280b120dd0b961728b1c85d30ba417142e585d2139417242e98a122c72172c97f05c7255458d8b1f16262c546548b1d0f821cac2778135138109d605c827485b7001c09f41c386b249d20b5c93b05da0c44114830d060a252c49a81e7124224dc30f86e70ad619043328947106a1bfc0a1881728e210dc0a6893e82130bb40e1816b128e04240f386eb0ae61bc43c4878728e24fbc3bf87bf102e24fc21b85bf0bbe100c2728415128a0ecc2678847089e4d9c4a141c383860ddc176816505b60b9400b837105c50b960b281c306ee0bb404382e385c606ea16dc1c305da14240f382db087e010c0dd8445069a2a0a0b5c1c3128e14240f385730f121cf43bf87b30de251c49f7893f086e13944a2814b07b605ac2078487099d071e043801706e104260b28509063103366c18e4b019a39240568e1c81e302c407381c681df01141eb40b181620854359862d0c660b9408486db0d5e09b407840b18c5a18cc1728109031e0d2c316863305ca02c40848045031e1b6c31a86ed09ca073c15180ef230639ea172c699102204fc34c86ed09fa192432388110c5a18d400591a1221a01148bd881f21d21f1213fc1270685069e0d3827e826b070409a406780ce21aa164c02304d10b1e32e8472858b039c90540db8d16036a052c4ef014906b60738dde834b06940d642b981ce479a15ac0e70bd50a7607386c88537039c26e42878d2a25a2089c009022505de0bb87f884a30944212427588721ee204dc09b0569091e10b888881534c7c054824683d319cc111846103d109be13e804d157202544b94259a9623e7c6e182b90c524c2462842439da609d2109d33904b644120d4ce4f1fae475c019852b0ea63e7c38c83cd1f5a33b46e941338016075207fc29b053a006c9c6405f818e31c400f805e80a3207c02883d28153071448e406980d21a2c00480070046002c99e93630156520c13280a9043e08ec19b90f9035e03fc38286f1073a0d2a07fc21f2906515472891028153)) (q (ReplayFast.packedGroup 6 0xd402b82b702224f54950846704fe426425183d280af00d40ac802e806b1acc00e402f89da002400e8035016218c431c835f145a118418a94a905ba05e40c7802e806b0074003912b1dc9007602b80a3007a00fc00784ed01e2022401a86390c6204fc8c082ed00d21a643528e7b02560f5c02f8175003a10dc46c82d9020a016201ac4ed00ae028c01e803f0026022400484a9230204fc07384e901e201943ab82af062a4564672835b00690196004813f05da03c4a148ecb121646cc02c405f87a639ec4344059801202a417282a10f12275c4e5914112c1015e073800b00e10156004844c806b242c021402f889a0e3a015c3250aae0a9c7b540299ba23f3c01582231efa17dc01694bb1fa600a4106866310ae225c78b81d11f56015c5a7939f27f2192c02f402b806a393401785f729763f4c7e7805500b23f5c32e802b223610cc3a98fab0e3e0274116402b9f9e3f4c02c8fd70cba00a402a85f72976062c7e4818d1f560f347e780591fae00a401a8dd5216e3f4c726802f09ea0b3c0158f1680b301543d6802880ab00bca5d80350282015433a8fd680ab00bc7ce91af0f22201c01a94bb028242dc6ea8c991f9e3f4c014823f058e015201ac02f297600a402c8141048a00d444b4059805200bc00680de805f52ec014802f0f5a0164006822304d501667268029005e1eb47eb85f7005a52ec7e98fcf0cba01641e68fab086602641d5405980521eb47eb8fd31f9e19742518e4309ea0da47e4848101de261201ac00b007a091420b870f292d00ae083823f12ad00a67e980351ba200bc01a8d7d1f3a3b1c6e883a50f321d5401493b31fad00a6a5d80351afa3e7476383a50f321d5409f8dd100563694894824503061824014805918ea3c840b282011f9d016676380351afa3e741d287990e36055a014c035027e37448ca8029193a3c5a01acec7006a0b0c15e8fd70d663e3a01ad4bb1fa63b1c6e8802b048e44a47d587530e3200d47eb8065265a0f3427a40359ba23b1c7e980ad1f9d00be7e78f9d0a8e00d476391670f321d54017820100b24b5a017c547005e52ec0ef4059848a08040b280aa806b01ec7eb821500f63f5c7ce85471c9a441402c90690f321d543598f8f1baa094c01a906d1ed23c5c9e88f7c80f73e7498d848b0f1e1e643ca87910e061d543f5880718a23df40068e4d080e441406a8f8f0312024c7e4807b1fa5024e673849904ce097203dc65d058e18dc78b8fab114612ac2624059891611fc7eb8e171f9101560838f16805301246be8be31f3900669d59513235100263778008802f014c2018292801300642848029002e00245088bb300160c6200cc15f00aa0f34284828b053a13f42e285c7057201ec01480170012039c96990b71cb63754995810b28b6509c00c816d03fe016452990231aea211435992ce80ab039c0148055001244142848a5300520f4c04994a8802f030c03d802900160024073826d067a099c284828b002e19c409381ad0dde0d64343811302ba006409b816d016a033200bc1fb04520024073826d067a099c048807b05da16c41bc87812296089400b8509035a0d0203dc07b01be0f4c014807b01f6024e0d6939e80f7015403d800901ce032203dc05501a6025410c807b037e00a40698095043207443318055012a034c10c809301ad025602a80e7012901ee10380090052039c73b807b06a9035e004802901ce403433982d081a70a2c004805501ce0c8c004805501ce505c01481850012039c09440bb867a03c202ac01700a902d64978097133d01562d180550012039c133889680ab002c114802901ce168c0048267016a0f642ec815f086e015437a88a7056a156ca54847b141626945038a01065e082202ac15f086e08a401480e70b46002413382ed016a17640f785cb04e252a423d89ff134a281c0e880bb00a902d605a800901ce42da05ac0170b45018605a80d2809737340dc8fa6805300240d68061040a039c2ec8cf7009637447268029023a2d047d5404b81ae33dc0af80610096154c0a283cd1c8105160308553040a176408e8fa10806237a08ec3cd02bd012e030853519ee057c10285d90ade0f34402880b0e061c6402582050a6a190c2b7404b9c92360c72086370096391c6c0818b1c39035e00b821f04460a7437782b50d9e518c00c943081933df471d84031ee5029e519913f000e36fa045c00b13b901be053865d084d018604580e7002e01840378e4b1fa608142ec80d70b46032206bc06101ce099a037cfd30002168c133406182aa002c14f806100de081407385d91fa6392c064c8df1f6901be021844b002e168c0648ab480c30474021820501ce0004a0b909b051a3a8c1e6806f049600a485790890aba035c995804b224a32c40308d79095615d4855411d802e168c064804308960c6472540c981ce44c2045c089011502560008fd281170024725407d83b24ebc69f88b6808f05ec01483d307660f5c222843702d213bc03a804d05da14240a2820506260c1c18680910b6201f41228095011603240ad88b70f0a2c8c4778b5117261dcc3208046819323e45958ba916aa327c32087850ee6011e08e9345008e012496d4095805225ac4b88065271e1c5c3f0871d26f63e4a03ec04d04de327c3c287890f0e1dcc3df8817012a25ac2e1807c812b025406481e71912) (ReplayFast.packedGroup 6 0x4ec09391e909ca485439a813f01e2039c37884ef197a1adc8728b17000a19e405e8d79032a0f3417a80c1034a081405f40c181ce35e458480bf83aa027e85c81e10ea61c64676809f05ee38542448d9e817b00e423b85c106da0944765873b15fe2c044e3895b166a2cdc37381c1016e04840a58180800703c440484e50a0e13b421b84ef242a47a409d918111521cd408d80bd0a4a13fc6dd8ee71d96023c4e3895b166e11dc04b81c10296000a05ec8090a0e47a48c08050816712dc2584053993e524402940af836a0bba04ec0c10576023a016c0d3003309140aa80b301ce4b3c96980290016006432c8c0f008a0dbc81680af0916061a00cc0190166039c96792d30052002c12292d90cba09bc04e8043005a02b401d873a805b00a496c80b3259e4b4c245802d2059006605980e7259e4b4c014800b048a202427284ed015a43ec2458481205a01141e692d9003219741378e4681671acc0738dd4815f095c71c40ad81c200e2025c097019e02cc43b400980124cb401383d6801302bc27480b125061a9435984eb0096009c34c86af015a0fcc06b80090c0a02fc021809d038e0f0412688692322174405e81b68013002405fc153017d035e35786b304d902b61f580ad008502be9c086b30d5e09949c0804b004e02bc05fc1c7008502be35986af292d012e27284ed016202fc27280270d4a1acc357804a801300240574039801200e206ac00906390086004802081a700240f340cd80122a7a065c0090ced03260048374816b002448540ad80122632051c00927f9027600492b2813700245a1409980122e12046c00915f1014e0048ba880974e0427781430b4e068c8c9826927020934004881903ce00a402190c50bb6275404d8e4a804f012c00580270d661abc04680ab1baa52a4029408d8012012c226841b00161acc35781cd07a5014e10f8a10809700c40ba84e50a0e1434025841b0326020c0de404b804e1abc35984e527020994a4b8033a952087c504800107a5009e01384ed094200241ae402780121a9434c86cf01624a0c013835d01624a0c01881750d4a320c34c86cf09ca141c9c083ef023e1ec417080f68063002420e803128d1009e2a68c4102c200440bb4017801a1eb41e983d70012009c00b920519ea0f04018c4e50899005e0588017018e008c01484a5257213fc94186b30d4a1a648ec80311906441401982051bd224f2019c89f1b4a15ec7c94031818e002c280902722a6440c6f490d1040a0cdc0768014804f002c2528137221a005c01186fd02320ccc0d7900301d621b405884ff07961b9488186cb0da61acc8ec826d066e0c5407682050029009601190792952009200bc0230ce9000603280090b2a014c00085350026005c0138e4f02c600c40218e43021e0da472384810072128c70e8d8305860aca018c01300a6009c00b8001005b014c0b18d831c9e085c056802d1c3a01042518333079a2104a0e8e40804f005c00980530002102420180430066009c10b85170ea61d4438c880319da00c41b483cd1f4a3eb42fd8481101900c61e68fa0804f100c0138dcb06d2371a013c4090086009c1e68dc4804f005c0098053000207ac6e940178026014c00080170812100c0218fb31fa20da41e683971f8a3e9c2fd8dcd04ae154c29a8517037233bc3a5401780a63922009c053002639240098c41004e014c00085350b2a10242018043079a4b4ca508dcd00963ecc7d391d70b2e0da41c985531d3a1d2c3a48fc5011a1162009c7ad00a600040098e1d1b2e066c201851700863af43a583cd06d21c0c75d86371d81004e02980010a6a00c400983b307aa026412b801706d234dc6e540178806005c6878dc68133165433a80988027310400980530b2a02747208e47079a1d0c721409d9882004c204840300860f347d287431f4100c600484a100a6000429a80dd090600e4087859b00860f340188e41265e1acc7c140318906037404c8031265e1acc6e040999a7e360a029d32d012900060658e4b03b6010c02991d70e961f347e683bd00020da47e38fd501b212047628c7b0082128c1998f66812b07a4049c0070265021e161805e80cf09b4005924f021a2c2c12f403b8132002c055809309d211f404386ed094619cc32c80e7005200ec2038a21220a51a40338edf030e35d201dc0e70052496c9e182cd0a8a15dc4208edf0076095c8704087801213b400580ab012a0264073809d02c602d405192cf1faa079c043856b018706a402140b58012039c23e813d1f9a079c2b584a323b9028e0738029001602ac32e92d906310276055847d04de393c72385fb0946290c71f4099801213b4073800b0156024c44c82b70d5a1a8404c8043010e26348ca90b7252e513c43f4099801213b4226841100be334c44c800b0156024c19e84e908fa1ab404c83cd11d603343078d1d237619749ba826f0e061fd4322925b109632e4a54409989da12a404ac00909d2126444c9159225a26441e0835b0689024e07393e109da002c03d8dd5063101ee72782bf1c7901c6882808e80d30fd43c98813081614f42d2406581ce00a202fcfd51132339415b80230052001c9678e4f00be0194021405f8046017a032c88d0351017e00485db0cb6079c10294a9201e015a02cc389097d00d600e80070069015e16a80fe806b00bc00e835904b6))) (q (q (ReplayFast.packedGroup 6 0x275c063821d257a464c0fb829680430084013830d00322a2c013809b0012258417286eb02b600bc56e803110ee06640ce80b916624a6c5a28b4711a207941128b0d16060b4c00589d68063258459480970016272a017c06512c2026c172815b0f0e205c3c0877722961e2439480191516009c10280210012230c2e0878d255e236c41f9303044a14d42aa804901120b240318961012e0d8c4e540278012010c00c8a8b23662a2c04d8961145a008400480e705ca056c3c487810f0e1ca43df914b102e00bc56e802707660f3464a8b3108362ca414880a113964a6c7388b4f05aa036c4eb402792c2026c0048a2d05ca056c3c487290f02452c3c38817005e2b743c287730eb61bac01888fd16624a6c0f28027173e1cea018c9610136002451682e502b61e24394878122961e1c40b802f15ba1e143b981c500ba016c018938f16622ca448a809b00120b944b081c5145a208c2cc91ff0b7a1b0c9c7815b0f0a1dcc3f186eb1186078c3a587530ea21c0c16f87ed10060eec013873b06ca06cc39986190016131c4e584b3012e067443b4027804e0082018c021013615ac108873b004f0c2c2dc8027160500be2e0878d11b6084441f4021804204fa013d2df16790086010820512c2026c01382e502b61e24394873d02061cec373800b139603e400488c31652012c0a38bac8043258404d802705ca056c3c388170f121efc081873b0dce002c4e581c11b7e002451688cd0ad6016c1b281b3208217742de85bb0a7a01ac0108b29012e00bc71d40218e762ce42668619004212dc817402780322f3c5454021813625841d983c1192a2cc2008c0191515002600180b4800b000488240038012001417680e70032000c07c84e509da20242778445002201d40268027061a40ac1898091022a16c40104027800a000c40484e5088a004403a84ed011e13bc02682ed01f2009c022831101fa02ec2d883790f121cf40238170804f13b4002800310121394222801100ea023c0048019004e46cc5408a091572187c4464027804e0c540024027800a000c40484e5088a004403a84ef009a002417680e7003203e421b830b226a02442d880530f121e1c39e8817239202fc30989d524b22d9a010c0530c261e244ea873d24b247245b340118a1a020c28040098006005c002c0e70032000c4048005001202c401386b30f5a0e2c815821504da23fc03b40098022001400c80031012139428384ed09de1154222867312360fc4674902b228e314c39a829b011e1cb406381c8800b0014359880900061114272850709da13bc035914718a651d4130873510e21154439810307e206ac14d872d011d00160028021257a0022010c00328ea4342004c0050006085400880e700120e2c00c84ef004209b403940219cba275418d40058022039c001800907161bc4272800501e213b42778b17197a439422a886b123648ac04e81ab1cba2752008c00309da13bc22a82a8800b54b490286850d6d000e0018809027e001c85c85070276049c8f484ed09ca485439a86f1000a06c48c088290d661a8419e843709de11140c98021008a00c401983e9114a0d7c008403381ce35e417a813f05da08141868033117a05cc1138d2c80671cec17281e1022e1ba41be87530f121c643bf8ced019600cc4af895d12b2245c1ed88468067045c1be87891ce223f44e24031804213b4000808e80432024283813b000600144148445033d0016404803100061acc07384e50a0e13b4002813f242a47a400387351dce01c2002c0030d42202428386f123d204ec8c08125024e001440e803300420042019c4211dd5008640484ed008a04fc001835f07d20814283813b024e0d641b08245000a001c85c91e909ca485439a82ed0d660cf4073843700420b9401982f51af2077c3a98719088a33b40658279119d00ce27284ed101210dc222808f0072233c0cb82e8804305cc6978d3f1a590016001813f000e0114073800506be0fa410f827b04cd00164048507027604948f491cf000a09ec008c01900650016404850709da04ec09291e9239e174c2e7812709ca485439a8003027e001c176804500621b6c35986a1067a039c21b84ef04560ebc8218615085e0d5c1f48205000a023c12e80c902de02b440c8895154a06ec4a04005a1720bb407382f51af2001489880a700de466a002c819127a0424172816b1c522aaa001c80901ce139428384ed09de03c40018051027e48548f4813b23021cd40928123024e11141e68009000a4a0c9968c41015e00448cf81cd0482093440c83c9004201e408081091d6e05ac15380971c3d01e60698a9515762b2455090171585008639d8249115a0a52002c8090a0e13b4272873501e2039c37884ef0d6e439458b80050cf21cec010823d05ea01e404f8f0325aa09b4415409f8a76091c098809f0ad609b40694079815642f425f803f0a363b7403c402180720084047405181e2014405e40bf81a62ab455c9041141102f640480e70012111427284ed0de213bc35b8b17017a11d420940bd8d6e19e48728039011e02f49b187311d960082004c809001200c465e8194817b02f45b140519012460428391e909da13fc02840bd857600e435b8e7d0cf20b04010c9c712b62cdc13a8b2e800703c427688090de2000c05e928309fe15342228020817b202428384ed0006) (ReplayFast.packedGroup 6 0x6e00782230046004c136800919ca010401d83328027088c00d86b3000e004a00dc00f0446087c16a945d008203a4023804c8027088c004821f05aa008c1028019217200bc3a5875d003a04bc009831700350076111821f05aa008c8078887046e099c13d86ad10fd006e01480871d5a4dcc70e4015894e0cca009c32714ed003e00980190012010c011801b002e003c10294a91c5e454415e833e801f010c011801b20f2005c0048013001e00b48a883d2801f010c00d80170012003c009901b225a006400a82bd1d863ae48b98c1e80370024009801b1c5e0afc446401b80260024021801b19ca002c00e807f134a01ea00ec0130012010c00d8ce5001603a4066801d2175006e0218023001200640078013040a406c10f912d03e6006c121807f00ce005200dc0090072013a007c0090086008c01485410026006c007847d005a005c199803d00ce0092016c019004a0af40e940258032370462f8f0a803700240188043004600a42a080190026006c07480171512012c016401b803200c40048043002633940128457003631d2025c2bf1e5e3fcc028402d9b8236ac7f9802c8063010c009804b043e003e23e800901ea0b541a38053006203a4199800f0475014e07892b080a337d462f8f228097010c0258017003208140048013043e03d484a8014809f3fcc636404b8032081400480131fe6012c15e8eb8809700648ba40438026010c00490210c12095492f4043802600241119021027e4f5c03580e7201e3b4c913402d98be3c7a009c043005a004c9508327146e18348968525230609cc1e940478e221402021c00b005a004c021945d21a2012c280804700760022026ca370a4a5174101804f0a01012e021801301ce001c11b4043805a004c51b90d1044614940fe82208027002c009804305aa00b400b80e7009244d409793b90532153c5de404985aa03a4063833305021c4409b84e90101004e0058043005a005c0048137226a004c097803b0652011e80181a6802700b4021813705ae03a41e7801301ce031c1998359006a3e144144043802600b403580c7066611f400c8009226a004402182b11ede11847f94043805a004c03580c720120cca009c307043a07c4102802d00860ccc063801280870814009802d08fa081400c8ff30d660d649ea85f504b23dba016c6b305b604fc0118043003200b410280190012008c014808700be183c70e806922923ab41938056805b00b47f9404385ce0022019cf351fa900b6144852b14d5009e2958e1c802700640018a1100da00cc01680190006004c565800b0012010c85f9181242a009c1e082cb251226440a880850209009e00c8003038e009a021c0190006004c56581c7008601541e082cb03160f4a009c0090076006400180e70052004c67b402d8006039c0148019005a11f4004803b01e6004e0098ab4805b00cc01680190006002c40c80a9000a011c00c8003060e3de4553804915a9011e4a3804705da00245538ad5152e329c5624047816e2a9c5ad896304ed00ce00191b323de00645084005800600140268ae6800b000c0198afb0012002c17e83770152011c0028951116a26f4575815b0f121ca4375843f0096051c0ad87890e521cf41a686eb087e025c052804a806700140368032809b0064001800500660c345e78a7880930bf400440058006081400291b3003229e2023c003011900e63de8008800b000c0468aeb002200e40e2843f000a03c419e92090f1203c419e800b007239c44de4005801626f40088039038a1bac01980191e620e043c487290e7a10fc073809701a229e457d819906ca06cc0028477091e2eb201cc00312a100ce0018a1c805f35e40ef4011800600bc00c8aa712d20044019857916f602e4078833d06b22d840a4804d0c2100ce004802f0006006455380110066059c5c180f1114e0d645a68b6105e208e4143402f8006022a010c2ab1bb9004600189690022070404540118006022c0018b8701460124019856b00a22df44b48047002247040108b7b2082206c41088310f7e32541d98ecd24fe484c31e802e804301440018b7d170e00448e080a3009200cc2b58969008e4a241e09477012218f45a692130eca2b9c87783d9004220dc017c0530cc9008604b873d0e521ecc068840f033212345d64011800601240198b8700a22df44b4804700222e0c31f802f0822016c10785dd0b7616f401c88370fca1ca401080910b32025c0c880d108a606740594039800600cc0248b8700a22df40088b83014615ac01c405b814615ac40d8831007100be4b48b7b005e0242008c003170e25a4024803300b6206c41088310f7e00445a694771d9a40545bd405b80062e1c0198049008e41045bd947724260c547bc40538c3e002201cc0391f61014600180e7003202445538005806a001401a84e92702099a026c097012101260018098808f000c04c800312d210fc048403985fe0022019c003148d00c645f82f2805f04d48be90408013000c004402780aa010a010c05b00c1004632082f90ad6349a004c01100420bb45e782e512c2071404d86eb004e0dfc3c4873d16520084176800906c60d644e58b0d012e05241b9400981360b943758b2900420bb4004896101e2240c7988a2d0272002c56e833b1395009e172802105da0cf407889031e6228b48bd800b027e)) (q (ReplayFast.packedGroup 4 0x640968d3d0ea61e5c29d800f203e00a4295801f1b05004e0098009001e007400b802a803b004c004801b801e0412009c0070026005c00e80230012081400ac00f005221042958ede8027001c00c8205003a04b469e87530f2e008c00480210036005400983090a5612346bf40218032081400e812d1a7a1d4c3cb80090a76008c00fc00f203e00a44639167004d0076003801d002e002400f82ad1ba60074004801f055a005c0118205001e00a4420819b0185007e00e818b002e008c004801f001e053a00fc01922361d44401800f1ed600a41e18f651ec622c4240935a803b0024359800f1131006e007817e802b003c6d14013801e00846cf400f80260e1c00a800f0036025401681548037003c00d854d003a1acc00dc009001e006c0098015003e0e0c1c280090032183c475911b0ea60c1438c817d10ce17a200ad1ef0027003c009803f004a0054049813e805b003c2a6803f002a04fc003803500a5009600780950027003c0098025003f002400780e319c9004e35981e90012003c009801b80820ccc01d80e90046099c8079113254214a416b8137001601240ae40138012004c007860f11d6021c10b8037008a0742009c223043e004c00d8c7523b631d400f8059001d006e04a800e8027004c007801b004b153400ec4a100a5) (q (ReplayFast.packedGroup 3 0xe0f480018002003c004801f002e053c10b80228003002400c80130002000c5084001800209b4006801a8003001c16280070002001400b8014800b001c00e400180260354176833d00220dec3c48729000e099c11280190002249c0e292af00fa001452685d5018a009409b80c7008a03940fc8314804b004c06a82ed0022001c13382250002249c9578005001e22642a6802480433694010401f801e007c5e8821703ad007600e801e804b099c11a82330462004c00780b10d361a9c18a8285111607d2009c013044500860078f5b054a3dba009c0090026008400b8023801e00ca010c0090026007e007882e803b) (ReplayFast.packedGroup 1 0x738003000e002c0f68013000201ac002826c800f000409f40058006004c000846100d604fc13387ad000a0f4c10983d6800b006400480010041)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29487 : (runProg 6 (evenMask 217) (s29487,get4 s29487 0) p29487).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H3_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z3 := (m.upC 0 0 [1, 2] (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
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
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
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
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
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
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2529 := (m.upC 48 1 [49, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2533 := (m.upC 48 1 [50, 16] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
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
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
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
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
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
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2975 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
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
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3149 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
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
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4611 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6017 := (m.poolC false [3, 51] [30] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6069 := (m.poolC false [5, 36] [30] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6111 := (m.poolC false [9, 20] [46] 0 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6117 := (m.poolC false [9, 24] [30] 0 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6295 := (m.poolC false [20, 23] [46] 0 0 (by decide))
  have Z6296 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6359 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6360 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6383 := (m.poolC false [23, 43] [46] 0 0 (by decide))
  have Z6384 := (m.poolC false [23, 43] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6407 := (m.poolC false [24, 29] [46] 0 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6511 := (m.poolC false [29, 40] [46] 0 0 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6589 := (m.poolC false [34, 51] [30] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [20, 24, 43] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [23, 24, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [23, 24, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [23, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [23, 36, 40] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [24, 29, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [24, 36, 39] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [24, 36, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h18 h24 h48 h68 h72 h76 h82 h88 h90 h100 h102 h108 h110 h116 h126
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u36 := (R u100 Z1818 100)
  have u46 := (R u110 Z2348 110)
  have u49 := Z2507
  have u113 := Z2508
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R u49 (R u18 (R u1 Z821 1) 18) 49)
  have good : Claims4 f s29487 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3773,Z7610,(R u1 Z3 1)⟩,⟨Z967,(R Z5194 u90 90),Z967,Z967⟩,⟨Z1931,(R Z6006 u68 68),Z1931,Z1931⟩,⟨(R u49 Z2932 49),(R (R Z6860 u68 68) u116 116),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u65 Z237 65),Z4191,(R Z7782 u108 108),(R u65 Z237 65)⟩,⟨(R Z1176 u88 88),(R (R Z5331 u90 90) u102 102),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2139,Z6272,Z2139,Z2139⟩,⟨(R u63 Z3140 63),(R Z7006 u116 116),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z478,(R Z4636 u48 48),Z478,Z478⟩,⟨Z1412,(R Z5515 u90 90),Z1412,Z1412⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6495,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3317,(R Z7166 u108 108),Z3317,Z3317⟩⟩,⟨⟨(R u110 Z712 110),(R (R Z4885 u48 48) u72 72),(R u110 Z712 110),(R u110 Z712 110)⟩,⟨(R Z1631 u24 24),Z5736,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u113 Z2727 113),(R Z6715 u68 68),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3614,(R (R Z7512 u24 24) u88 88),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3831,Z7641,(R u65 Z29 65)⟩,⟨(R (R (R Z1021 u68 68) u88 88) u116 116),(R Z5222 u90 90),(R (R (R Z1021 u68 68) u88 88) u116 116),(R (R (R Z1021 u68 68) u88 88) u116 116)⟩,⟨Z2009,Z6043,Z2009,Z2009⟩,⟨(R Z2986 u62 62),Z6891,(R Z2986 u62 62),(R Z2986 u62 62)⟩⟩,⟨⟨Z281,Z4294,(R (R Z7824 u108 108) u116 116),Z281⟩,⟨(R Z1286 u90 90),Z5356,(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R u110 Z2179 110),Z6348,(R u110 Z2179 110),(R u110 Z2179 110)⟩,⟨(R u126 (R u110 Z3213 110) 126),(R Z7030 u108 108),(R u126 (R u110 Z3213 110) 126),(R u126 (R u110 Z3213 110) 126)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4768 u72 72),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1468,(R Z5540 u90 90),Z1468,Z1468⟩,⟨(R u113 Z2529 113),Z6563,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3380,(R Z7350 u116 116),Z3380,Z3380⟩⟩,⟨⟨(R u15 Z741 15),Z5070,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1712,(R (R Z5803 u48 48) u102 102),Z1712,Z1712⟩,⟨Z2776,(R (R Z6745 u68 68) u116 116),Z2776,Z2776⟩,⟨Z3647,(R (R Z7531 u24 24) u88 88),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3875,Z7687,(R u65 Z70 65)⟩,⟨Z1074,Z5260,Z1074,Z1074⟩,⟨(R (R Z2051 u36 36) u48 48),Z6095,(R (R Z2051 u36 36) u48 48),(R (R Z2051 u36 36) u48 48)⟩,⟨(R u63 Z3025 63),(R (R Z6950 u24 24) u88 88),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u79 Z343 79),(R (R Z4406 u48 48) u90 90),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1307,Z5395,Z1307,Z1307⟩,⟨Z2241,(R (R Z6380 u24 24) u88 88),Z2241,Z2241⟩,⟨(R u63 Z3238 63),(R (R Z7089 u24 24) u88 88),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R (R u76 (R Z616 u68 68) 76) u108 108),(R Z4792 u72 72),(R (R u76 (R Z616 u68 68) 76) u108 108),(R (R u76 (R Z616 u68 68) 76) u108 108)⟩,⟨Z1502,(R Z5579 u90 90),Z1502,Z1502⟩,⟨(R u49 (R u18 Z2548 18) 49),Z6600,(R u49 (R u18 Z2548 18) 49),(R u49 (R u18 Z2548 18) 49)⟩,⟨Z3460,(R (R (R Z7408 u24 24) u88 88) u116 116),Z3460,Z3460⟩⟩,⟨⟨(R u15 Z760 15),(R Z5104 u90 90),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u100 Z1796 100),Z5840,(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u63 Z2815 63),(R (R (R Z6795 u24 24) u68 68) u88 88),(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3688,(R (R Z7550 u24 24) u88 88),Z3688,Z3688⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),(R Z4030 u72 72),(R (R Z7724 u108 108) u116 116),(R Z164 u36 36)⟩,⟨Z1122,Z5295,Z1122,Z1122⟩,⟨Z2108,(R Z6151 u108 108),Z2108,Z2108⟩,⟨Z3087,Z6980,Z3087,Z3087⟩⟩,⟨⟨(R u1 Z426 1),(R Z4519 u102 102),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1387,Z5436,Z1387,Z1387⟩,⟨Z2339,Z6414,Z2339,Z2339⟩,⟨(R u127 Z3260 127),(R Z7123 u108 108),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z660 79),(R (R (R Z4822 u48 48) u72 72) u90 90),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u126 Z1542 126),(R Z5659 u48 48),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u113 Z2636 113),(R Z6662 u116 116),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3524,(R (R Z7494 u24 24) u88 88),Z3524,Z3524⟩⟩,⟨⟨(R u18 (R Z888 u17 17) 18),(R Z5157 u102 102),(R u18 (R Z888 u17 17) 18),(R u18 (R Z888 u17 17) 18)⟩,⟨Z1893,(R Z5968 u68 68),Z1893,Z1893⟩,⟨(R Z2884 u24 24),(R Z6816 u68 68),(R Z2884 u24 24),(R Z2884 u24 24)⟩,⟨Z3718,Z7580,Z3718,Z3718⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3797,(R Z7615 u116 116),(R u1 Z9 1)⟩,⟨(R u18 Z973 18),(R Z5199 u102 102),(R u18 Z973 18),(R u18 Z973 18)⟩,⟨Z1940,(R (R Z6011 u68 68) u108 108),Z1940,Z1940⟩,⟨(R u113 Z2947 113),(R Z6867 u68 68),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z247,(R Z4218 u102 102),(R Z7794 u116 116),Z247⟩,⟨Z1181,(R Z5335 u90 90),Z1181,Z1181⟩,⟨Z2146,Z6292,Z2146,Z2146⟩,⟨(R u127 (R u126 Z3153 126) 127),(R Z7011 u108 108),(R u127 (R u126 Z3153 126) 127),(R u127 (R u126 Z3153 126) 127)⟩⟩,⟨⟨(R Z483 u12 12),Z4682,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1429,(R Z5525 u90 90),Z1429,Z1429⟩,⟨(R Z2505 u108 108),(R Z6516 u108 108),(R Z2505 u108 108),(R Z2505 u108 108)⟩,⟨Z3323,(R (R Z7308 u24 24) u88 88),Z3323,Z3323⟩⟩,⟨⟨(R u110 Z716 110),(R (R Z4890 u48 48) u72 72),(R u110 Z716 110),(R u110 Z716 110)⟩,⟨(R Z1654 u88 88),(R Z5789 u102 102),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2738 113),(R Z6722 u68 68),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3618,(R (R Z7516 u24 24) u88 88),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3847,(R Z7647 u108 108),(R u1 Z36 1)⟩,⟨Z1027,(R Z5228 u90 90),Z1027,Z1027⟩,⟨Z2016,Z6059,Z2016,Z2016⟩,⟨(R Z2990 u62 62),Z6900,(R Z2990 u62 62),(R Z2990 u62 62)⟩⟩,⟨⟨(R (R Z296 u72 72) u102 102),Z4318,(R (R Z7834 u108 108) u116 116),(R (R Z296 u72 72) u102 102)⟩,⟨Z1295,Z5370,Z1295,Z1295⟩,⟨(R Z2186 u108 108),(R (R Z6359 u24 24) u88 88),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u126 (R u110 Z3217 110) 126),Z7062,(R u126 (R u110 Z3217 110) 126),(R u126 (R u110 Z3217 110) 126)⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),(R Z4776 u72 72),(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨Z1479,(R (R (R Z5555 u48 48) u90 90) u102 102),Z1479,Z1479⟩,⟨(R u113 Z2534 113),Z6578,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3397,(R Z7380 u116 116),Z3397,Z3397⟩⟩,⟨⟨(R u79 Z745 79),Z5077,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1737,(R Z5814 u102 102),Z1737,Z1737⟩,⟨(R u126 Z2781 126),(R Z6767 u68 68),(R u126 Z2781 126),(R u126 Z2781 126)⟩,⟨Z3663,(R (R (R Z7536 u24 24) u88 88) u116 116),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3884,(R Z7694 u116 116),(R u1 Z91 1)⟩,⟨(R u18 Z1082 18),Z5265,(R u18 Z1082 18),(R u18 Z1082 18)⟩,⟨Z2064,(R (R Z6115 u24 24) u88 88),Z2064,Z2064⟩,⟨(R u127 Z3050 127),(R (R (R Z6954 u24 24) u88 88) u108 108),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z354,(R Z4434 u102 102),Z354,Z354⟩,⟨Z1343,Z5401,Z1343,Z1343⟩,⟨(R (R (R Z2267 u12 12) u36 36) u48 48),(R (R (R Z6390 u24 24) u88 88) u116 116),(R (R (R Z2267 u12 12) u36 36) u48 48),(R (R (R Z2267 u12 12) u36 36) u48 48)⟩,⟨(R u127 Z3248 127),(R (R Z7094 u24 24) u88 88),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4796 u72 72),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1508,(R Z5599 u102 102),Z1508,Z1508⟩,⟨(R u113 Z2572 113),(R Z6611 u108 108),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3467,Z7437,Z3467,Z3467⟩⟩,⟨⟨(R u79 Z787 79),(R Z5109 u90 90),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1808,Z5850,Z1808,Z1808⟩,⟨(R u127 Z2840 127),(R (R (R Z6799 u24 24) u68 68) u88 88),(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3692,(R (R Z7555 u24 24) u88 88),Z3692,Z3692⟩⟩⟩,⟨⟨⟨Z194,Z4130,(R Z7731 u116 116),Z194⟩,⟨(R Z1126 u88 88),Z5301,(R Z1126 u88 88),(R Z1126 u88 88)⟩,⟨Z2115,Z6163,Z2115,Z2115⟩,⟨Z3096,(R Z6987 u108 108),Z3096,Z3096⟩⟩,⟨⟨(R u65 Z440 65),(R Z4538 u48 48),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1392,(R Z5474 u102 102),Z1392,Z1392⟩,⟨(R u126 (R u110 Z2380 110) 126),(R Z6431 u108 108),(R u126 (R u110 Z2380 110) 126),(R u126 (R u110 Z2380 110) 126)⟩,⟨(R u63 Z3271 63),(R Z7132 u108 108),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z692,(R (R Z4855 u48 48) u72 72),Z692,Z692⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5690,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2658,Z6670,Z2658,Z2658⟩,⟨Z3542,(R (R Z7499 u24 24) u88 88),Z3542,Z3542⟩⟩,⟨⟨Z934,(R Z5162 u102 102),Z934,Z934⟩,⟨Z1911,(R (R (R Z5975 u24 24) u68 68) u88 88),Z1911,Z1911⟩,⟨(R Z2906 u116 116),(R (R Z6826 u68 68) u116 116),(R Z2906 u116 116),(R Z2906 u116 116)⟩,⟨Z3726,Z7587,Z3726,Z3726⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3811,Z7622,(R u65 Z20 65)⟩,⟨Z980,(R Z5204 u48 48),Z980,Z980⟩,⟨Z1977,(R (R Z6019 u68 68) u116 116),Z1977,Z1977⟩,⟨(R u113 Z2956 113),(R (R (R Z6875 u68 68) u108 108) u116 116),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z258,Z4254,Z7801,Z258⟩,⟨Z1254,Z5341,Z1254,Z1254⟩,⟨Z2156,Z6298,Z2156,Z2156⟩,⟨(R u127 Z3164 127),Z7016,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u76 Z489 76),Z4722,(R u76 Z489 76),(R u76 Z489 76)⟩,⟨(R u76 Z1439 76),(R Z5530 u90 90),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u49 Z2514 49),Z6535,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3327,(R (R Z7313 u24 24) u88 88),Z3327,Z3327⟩⟩,⟨⟨(R u15 Z727 15),(R Z4901 u72 72),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5793 u102 102),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2745 113),(R (R Z6728 u68 68) u116 116),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3633,(R (R Z7521 u24 24) u88 88),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3860,Z7665,(R u1 Z40 1)⟩,⟨Z1051,Z5236,Z1051,Z1051⟩,⟨Z2027,Z6068,Z2027,Z2027⟩,⟨(R u126 Z2997 126),Z6935,(R u126 Z2997 126),(R u126 Z2997 126)⟩⟩,⟨⟨Z300,Z4342,(R (R Z7847 u108 108) u116 116),Z300⟩,⟨(R u18 Z1299 18),(R Z5384 u102 102),(R u18 Z1299 18),(R u18 Z1299 18)⟩,⟨Z2214,(R (R Z6364 u24 24) u88 88),Z2214,Z2214⟩,⟨(R u126 Z3221 126),(R Z7079 u116 116),(R u126 Z3221 126),(R u126 Z3221 126)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4781 u72 72),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1490,(R (R Z5562 u48 48) u90 90),Z1490,Z1490⟩,⟨(R u113 Z2540 113),(R Z6583 u108 108),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3417,(R (R Z7398 u24 24) u88 88),Z3417,Z3417⟩⟩,⟨⟨(R u79 Z749 79),Z5083,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R Z1763 u102 102),Z5823,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨Z2792,(R Z6777 u68 68),Z2792,Z2792⟩,⟨Z3671,(R (R Z7540 u24 24) u88 88),Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z3986 u72 72),(R Z7709 u116 116),(R u65 Z127 65)⟩,⟨Z1086,(R Z5280 u102 102),Z1086,Z1086⟩,⟨Z2084,Z6120,Z2084,Z2084⟩,⟨(R u127 Z3061 127),Z6960,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R Z377 u24 24),Z4458,(R Z377 u24 24),(R Z377 u24 24)⟩,⟨Z1364,Z5409,Z1364,Z1364⟩,⟨(R Z2318 u46 46),(R (R Z6395 u24 24) u88 88),(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨(R u127 Z3252 127),Z7100,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z4809 u48 48) u72 72),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1517,(R Z5617 u102 102),Z1517,Z1517⟩,⟨Z2594,Z6623,Z2594,Z2594⟩,⟨Z3493,(R Z7471 u116 116),Z3493,Z3493⟩⟩,⟨⟨(R u79 Z794 79),(R Z5118 u102 102),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R (R u100 (R Z1866 u68 68) 100) u108 108),Z5860,(R (R u100 (R Z1866 u68 68) 100) u108 108),(R (R u100 (R Z1866 u68 68) 100) u108 108)⟩,⟨(R u127 Z2849 127),(R (R (R Z6804 u24 24) u68 68) u88 88),(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3701,(R (R (R Z7560 u24 24) u88 88) u108 108),Z3701,Z3701⟩⟩⟩,⟨⟨⟨(R u1 Z211 1),(R Z4154 u102 102),Z7747,(R u1 Z211 1)⟩,⟨Z1141,(R Z5307 u48 48),Z1141,Z1141⟩,⟨Z2128,(R (R Z6238 u24 24) u88 88),Z2128,Z2128⟩,⟨(R Z3120 u108 108),Z6993,(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4595 u102 102),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1396,Z5489,Z1396,Z1396⟩,⟨(R u126 (R u110 Z2393 110) 126),Z6443,(R u126 (R u110 Z2393 110) 126),(R u126 (R u110 Z2393 110) 126)⟩,⟨(R u127 (R u126 Z3293 126) 127),(R Z7140 u108 108),(R u127 (R u126 Z3293 126) 127),(R u127 (R u126 Z3293 126) 127)⟩⟩,⟨⟨(R Z696 u46 46),(R (R Z4873 u72 72) u102 102),(R Z696 u46 46),(R Z696 u46 46)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5719 u102 102),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R Z2671 u36 36),(R Z6683 u108 108),(R Z2671 u36 36),(R Z2671 u36 36)⟩,⟨Z3566,(R (R Z7503 u24 24) u88 88),Z3566,Z3566⟩⟩,⟨⟨Z948,(R Z5168 u48 48),Z948,Z948⟩,⟨(R Z1919 u102 102),(R Z5987 u68 68),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R (R Z2910 u88 88) u116 116),(R Z6840 u68 68),(R (R Z2910 u88 88) u116 116),(R (R Z2910 u88 88) u116 116)⟩,⟨Z3733,(R Z7600 u108 108),Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3826,Z7633,(R u65 Z24 65)⟩,⟨Z990,(R Z5213 u102 102),Z990,Z990⟩,⟨Z2002,(R Z6026 u68 68),Z2002,Z2002⟩,⟨Z2968,(R (R Z6882 u68 68) u116 116),Z2968,Z2968⟩⟩,⟨⟨Z263,Z4270,(R Z7811 u108 108),Z263⟩,⟨Z1274,Z5349,Z1274,Z1274⟩,⟨(R u110 Z2169 110),Z6342,(R u110 Z2169 110),(R u110 Z2169 110)⟩,⟨(R u126 (R u110 Z3209 110) 126),Z7021,(R u126 (R u110 Z3209 110) 126),(R u126 (R u110 Z3209 110) 126)⟩⟩,⟨⟨(R Z510 u90 90),(R (R Z4759 u72 72) u102 102),(R Z510 u90 90),(R Z510 u90 90)⟩,⟨Z1452,(R Z5536 u90 90),Z1452,Z1452⟩,⟨(R u49 (R Z2524 u17 17) 49),Z6547,(R u49 (R Z2524 u17 17) 49),(R u49 (R Z2524 u17 17) 49)⟩,⟨Z3357,(R (R Z7319 u24 24) u88 88),Z3357,Z3357⟩⟩,⟨⟨(R u15 Z732 15),(R Z5064 u102 102),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5798 u48 48) u102 102),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2765,(R Z6735 u68 68),Z2765,Z2765⟩,⟨Z3641,(R (R (R Z7526 u24 24) u88 88) u108 108),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3864,(R Z7675 u116 116),(R u1 Z44 1)⟩,⟨Z1058,Z5251,Z1058,Z1058⟩,⟨Z2033,Z6079,Z2033,Z2033⟩,⟨(R u126 Z3008 126),(R (R Z6946 u24 24) u88 88),(R u126 Z3008 126),(R u126 Z3008 126)⟩⟩,⟨⟨(R u15 Z309 15),Z4362,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u18 Z1303 18),(R Z5388 u102 102),(R u18 Z1303 18),(R u18 Z1303 18)⟩,⟨(R Z2236 u108 108),(R (R Z6372 u24 24) u88 88),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u63 Z3232 63),(R (R Z7085 u24 24) u88 88),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u76 (R Z612 u68 68) 76),(R Z4787 u72 72),(R u76 (R Z612 u68 68) 76),(R u76 (R Z612 u68 68) 76)⟩,⟨Z1497,(R (R Z5568 u48 48) u90 90),Z1497,Z1497⟩,⟨(R u49 Z2544 49),(R Z6591 u116 116),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3452,(R (R Z7402 u24 24) u88 88),Z3452,Z3452⟩⟩,⟨⟨(R u79 Z753 79),(R Z5093 u102 102),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R Z1787 u36 36),(R Z5833 u48 48),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2806,(R (R Z6790 u68 68) u116 116),Z2806,Z2806⟩,⟨Z3682,(R (R Z7545 u24 24) u88 88),Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),(R Z4006 u72 72),Z7717,(R Z139 u68 68)⟩,⟨Z1096,(R Z5288 u48 48),Z1096,Z1096⟩,⟨Z2099,Z6139,Z2099,Z2099⟩,⟨Z3071,Z6970,Z3071,Z3071⟩⟩,⟨⟨(R u1 Z408 1),Z4490,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1371,(R Z5423 u90 90),Z1371,Z1371⟩,⟨(R u110 Z2328 110),(R (R Z6400 u24 24) u88 88),(R u110 Z2328 110),(R u110 Z2328 110)⟩,⟨(R u127 Z3256 127),Z7106,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z4818 u72 72) u90 90),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u126 Z1535 126),Z5636,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u113 Z2632 113),(R Z6643 u116 116),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3505,(R (R Z7490 u24 24) u88 88),Z3505,Z3505⟩⟩,⟨⟨(R u18 Z875 18),Z5135,(R u18 Z875 18),(R u18 Z875 18)⟩,⟨Z1871,(R Z5955 u68 68),Z1871,Z1871⟩,⟨Z2859,(R Z6810 u68 68),Z2859,Z2859⟩,⟨Z3707,Z7567,Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4170,(R Z7766 u116 116),(R u65 Z226 65)⟩,⟨Z1167,(R Z5323 u48 48),Z1167,Z1167⟩,⟨Z2134,Z6255,Z2134,Z2134⟩,⟨Z3124,(R Z6998 u116 116),Z3124,Z3124⟩⟩,⟨⟨Z459,(R Z4611 u102 102),Z459,Z459⟩,⟨Z1403,(R Z5503 u48 48),Z1403,Z1403⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6455,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3297 127),Z7157,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u110 Z706 110),(R Z4878 u72 72),(R u110 Z706 110),(R u110 Z706 110)⟩,⟨(R Z1627 u24 24),(R Z5723 u102 102),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u49 Z2705 49),(R Z6706 u116 116),(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3591,(R (R (R Z7507 u24 24) u88 88) u108 108),Z3591,Z3591⟩⟩,⟨⟨Z960,Z5176,Z960,Z960⟩,⟨Z1925,(R Z5994 u68 68),Z1925,Z1925⟩,⟨(R u49 Z2917 49),(R Z6854 u68 68),(R u49 Z2917 49),(R u49 Z2917 49)⟩,⟨Z3756,Z7605,Z3756,Z3756⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3774,Z7611,(R u1 Z4 1)⟩,⟨Z969,Z5195,Z969,Z969⟩,⟨Z1934,(R Z6007 u68 68),Z1934,Z1934⟩,⟨(R u113 Z2940 113),(R Z6861 u68 68),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u65 Z238 65),Z4194,Z7786,(R u65 Z238 65)⟩,⟨(R Z1177 u88 88),(R Z5332 u90 90),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2140,(R Z6276 u108 108),Z2140,Z2140⟩,⟨(R Z3149 u62 62),Z7008,(R Z3149 u62 62),(R Z3149 u62 62)⟩⟩,⟨⟨(R Z480 u12 12),Z4638,(R Z480 u12 12),(R Z480 u12 12)⟩,⟨Z1425,(R (R Z5517 u48 48) u90 90),Z1425,Z1425⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6499,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3318,(R Z7171 u116 116),Z3318,Z3318⟩⟩,⟨⟨(R u110 Z713 110),(R Z4886 u72 72),(R u110 Z713 110),(R u110 Z713 110)⟩,⟨Z1644,(R Z5739 u48 48),Z1644,Z1644⟩,⟨(R u113 Z2731 113),(R (R (R Z6717 u24 24) u68 68) u88 88),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3615,(R (R Z7513 u24 24) u88 88),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3832,Z7642,(R u65 Z31 65)⟩,⟨(R (R (R (R Z1022 u68 68) u82 82) u88 88) u116 116),(R Z5224 u90 90),(R (R (R (R Z1022 u68 68) u82 82) u88 88) u116 116),(R (R (R (R Z1022 u68 68) u82 82) u88 88) u116 116)⟩,⟨Z2010,(R (R Z6046 u24 24) u88 88),Z2010,Z2010⟩,⟨(R Z2987 u62 62),Z6893,(R Z2987 u62 62),(R Z2987 u62 62)⟩⟩,⟨⟨Z290,(R Z4298 u48 48),(R Z7825 u108 108),Z290⟩,⟨Z1287,(R Z5364 u102 102),Z1287,Z1287⟩,⟨(R u110 Z2180 110),(R (R Z6350 u24 24) u88 88),(R u110 Z2180 110),(R u110 Z2180 110)⟩,⟨(R u126 Z3214 126),(R Z7034 u116 116),(R u126 Z3214 126),(R u126 Z3214 126)⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),(R (R Z4770 u72 72) u90 90),(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨Z1470,(R (R Z5551 u90 90) u102 102),Z1470,Z1470⟩,⟨(R u113 Z2530 113),Z6566,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3392,Z7361,Z3392,Z3392⟩⟩,⟨⟨(R u79 Z742 79),Z5071,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z1733 u36 36),(R (R Z5807 u48 48) u102 102),(R Z1733 u36 36),(R Z1733 u36 36)⟩,⟨(R Z2777 u62 62),(R Z6746 u68 68),(R Z2777 u62 62),(R Z2777 u62 62)⟩,⟨Z3649,(R (R Z7532 u24 24) u88 88),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u82 82),Z3880,Z7689,(R (R Z87 u68 68) u82 82)⟩,⟨Z1075,Z5261,Z1075,Z1075⟩,⟨(R (R Z2052 u36 36) u48 48),Z6100,(R (R Z2052 u36 36) u48 48),(R (R Z2052 u36 36) u48 48)⟩,⟨(R u63 Z3037 63),(R (R Z6951 u24 24) u88 88),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 Z344 79),(R (R Z4407 u48 48) u90 90),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u18 Z1308 18),Z5398,(R u18 Z1308 18),(R u18 Z1308 18)⟩,⟨Z2245,(R (R (R Z6382 u24 24) u88 88) u108 108),Z2245,Z2245⟩,⟨(R u63 Z3241 63),(R (R (R Z7090 u24 24) u88 88) u108 108),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R (R u76 (R Z617 u68 68) 76) u108 108),(R Z4793 u72 72),(R (R u76 (R Z617 u68 68) 76) u108 108),(R (R u76 (R Z617 u68 68) 76) u108 108)⟩,⟨Z1503,(R (R Z5581 u48 48) u90 90),Z1503,Z1503⟩,⟨(R u49 Z2549 49),Z6603,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3462,(R (R Z7409 u24 24) u88 88),Z3462,Z3462⟩⟩,⟨⟨(R u15 Z761 15),(R (R Z5106 u90 90) u102 102),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u100 Z1797 100),(R Z5843 u48 48),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u63 Z2826 63),(R (R (R Z6796 u24 24) u68 68) u88 88),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3689,(R (R Z7551 u24 24) u88 88),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u36 36),(R (R Z4034 u48 48) u72 72),(R Z7725 u108 108),(R (R Z165 u12 12) u36 36)⟩,⟨(R (R Z1123 u82 82) u88 88),Z5296,(R (R Z1123 u82 82) u88 88),(R (R Z1123 u82 82) u88 88)⟩,⟨Z2109,(R Z6152 u108 108),Z2109,Z2109⟩,⟨Z3091,Z6982,Z3091,Z3091⟩⟩,⟨⟨Z429,Z4522,Z429,Z429⟩,⟨Z1388,(R Z5455 u102 102),Z1388,Z1388⟩,⟨Z2347,Z6416,Z2347,Z2347⟩,⟨(R u127 Z3261 127),Z7127,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z669,(R (R Z4824 u72 72) u90 90),Z669,Z669⟩,⟨(R u126 Z1546 126),Z5660,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R Z2645 u116 116),(R Z6663 u116 116),(R Z2645 u116 116),(R Z2645 u116 116)⟩,⟨Z3525,(R (R Z7495 u24 24) u88 88),Z3525,Z3525⟩⟩,⟨⟨(R u18 (R Z889 u17 17) 18),(R Z5158 u102 102),(R u18 (R Z889 u17 17) 18),(R u18 (R Z889 u17 17) 18)⟩,⟨Z1894,(R Z5970 u68 68),Z1894,Z1894⟩,⟨(R Z2885 u24 24),(R Z6817 u68 68),(R Z2885 u24 24),(R Z2885 u24 24)⟩,⟨Z3719,Z7581,Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3799,Z7617,(R u1 Z12 1)⟩,⟨(R u18 Z974 18),Z5200,(R u18 Z974 18),(R u18 Z974 18)⟩,⟨Z1943,(R (R Z6012 u68 68) u108 108),Z1943,Z1943⟩,⟨(R u113 Z2952 113),(R (R Z6871 u68 68) u116 116),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z249,(R Z4238 u48 48),Z7796,Z249⟩,⟨Z1235,(R (R Z5336 u48 48) u90 90),Z1235,Z1235⟩,⟨Z2150,(R (R Z6294 u24 24) u88 88),Z2150,Z2150⟩,⟨(R u127 (R u126 Z3154 126) 127),(R Z7013 u116 116),(R u127 (R u126 Z3154 126) 127),(R u127 (R u126 Z3154 126) 127)⟩⟩,⟨⟨Z484,(R Z4694 u48 48),Z484,Z484⟩,⟨(R u76 Z1430 76),(R Z5526 u90 90),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u49 Z2509 49),(R Z6523 u116 116),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3324,(R (R Z7309 u24 24) u88 88),Z3324,Z3324⟩⟩,⟨⟨(R u110 Z717 110),(R (R Z4894 u48 48) u72 72),(R u110 Z717 110),(R u110 Z717 110)⟩,⟨Z1655,(R Z5790 u102 102),Z1655,Z1655⟩,⟨(R u113 Z2739 113),(R Z6723 u68 68),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3619,(R (R (R Z7517 u24 24) u88 88) u108 108),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3848,Z7650,(R u1 Z37 1)⟩,⟨Z1037,(R Z5230 u90 90),Z1037,Z1037⟩,⟨Z2022,Z6060,Z2022,Z2022⟩,⟨(R Z2991 u62 62),Z6921,(R Z2991 u62 62),(R Z2991 u62 62)⟩⟩,⟨⟨(R (R Z297 u72 72) u102 102),Z4322,(R Z7840 u116 116),(R (R Z297 u72 72) u102 102)⟩,⟨(R u18 Z1296 18),Z5371,(R u18 Z1296 18),(R u18 Z1296 18)⟩,⟨Z2189,(R (R Z6360 u24 24) u88 88),Z2189,Z2189⟩,⟨(R u126 Z3218 126),(R Z7065 u116 116),(R u126 Z3218 126),(R u126 Z3218 126)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4777 u72 72),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1480,(R (R Z5556 u90 90) u102 102),Z1480,Z1480⟩,⟨(R u113 Z2536 113),Z6579,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3399,(R Z7385 u116 116),Z3399,Z3399⟩⟩,⟨⟨(R u79 Z746 79),(R Z5079 u102 102),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u100 Z1752 100),Z5818,(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨Z2783,(R Z6768 u68 68),Z2783,Z2783⟩,⟨Z3665,(R (R Z7537 u24 24) u88 88),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3885,Z7695,(R u1 Z92 1)⟩,⟨(R u18 Z1083 18),Z5266,(R u18 Z1083 18),(R u18 Z1083 18)⟩,⟨(R u100 Z2073 100),(R (R Z6116 u24 24) u88 88),(R u100 Z2073 100),(R u100 Z2073 100)⟩,⟨(R u127 Z3051 127),(R (R (R Z6956 u24 24) u88 88) u116 116),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z364,Z4438,Z364,Z364⟩,⟨Z1355,(R Z5404 u48 48),Z1355,Z1355⟩,⟨Z2295,(R (R (R Z6391 u24 24) u88 88) u116 116),Z2295,Z2295⟩,⟨(R u127 Z3249 127),Z7096,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4797 u72 72),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1511,Z5601,Z1511,Z1511⟩,⟨(R u113 Z2573 113),(R Z6612 u108 108),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3488,(R Z7441 u116 116),Z3488,Z3488⟩⟩,⟨⟨(R u79 Z788 79),(R (R Z5111 u48 48) u90 90),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1817,(R Z5853 u48 48),Z1817,Z1817⟩,⟨(R u127 Z2841 127),(R (R (R Z6800 u24 24) u68 68) u88 88),(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3694,(R (R Z7556 u24 24) u88 88),Z3694,Z3694⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),(R Z4134 u90 90),Z7741,(R u1 Z199 1)⟩,⟨(R Z1127 u82 82),(R Z5303 u48 48),(R Z1127 u82 82),(R Z1127 u82 82)⟩,⟨Z2116,Z6164,Z2116,Z2116⟩,⟨Z3101,(R Z6989 u116 116),Z3101,Z3101⟩⟩,⟨⟨(R u65 Z441 65),Z4542,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1393,(R (R Z5477 u48 48) u102 102),Z1393,Z1393⟩,⟨(R u126 (R u110 Z2384 110) 126),(R Z6432 u108 108),(R u126 (R u110 Z2384 110) 126),(R u126 (R u110 Z2384 110) 126)⟩,⟨(R u63 Z3273 63),Z7135,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R Z693 u46 46),(R (R Z4868 u72 72) u102 102),(R Z693 u46 46),(R Z693 u46 46)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5698 u48 48),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2665,Z6672,Z2665,Z2665⟩,⟨Z3543,(R (R Z7500 u24 24) u88 88),Z3543,Z3543⟩⟩,⟨⟨(R Z939 u17 17),(R Z5163 u102 102),(R Z939 u17 17),(R Z939 u17 17)⟩,⟨Z1912,(R (R (R Z5976 u24 24) u68 68) u88 88),Z1912,Z1912⟩,⟨(R (R Z2907 u88 88) u116 116),(R Z6833 u68 68),(R (R Z2907 u88 88) u116 116),(R (R Z2907 u88 88) u116 116)⟩,⟨Z3729,Z7596,Z3729,Z3729⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3813,(R (R Z7624 u108 108) u116 116),(R u65 Z21 65)⟩,⟨(R u18 Z984 18),Z5205,(R u18 Z984 18),(R u18 Z984 18)⟩,⟨Z1989,(R Z6022 u68 68),Z1989,Z1989⟩,⟨(R u113 Z2958 113),(R (R Z6876 u68 68) u108 108),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z260,(R Z4258 u90 90),Z7802,Z260⟩,⟨(R Z1259 u17 17),(R Z5343 u102 102),(R Z1259 u17 17),(R Z1259 u17 17)⟩,⟨(R Z2159 u46 46),Z6311,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u127 Z3165 127),(R Z7017 u108 108),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u76 Z496 76),(R Z4751 u72 72),(R u76 Z496 76),(R u76 Z496 76)⟩,⟨(R u76 Z1440 76),(R (R Z5533 u90 90) u102 102),(R u76 Z1440 76),(R u76 Z1440 76)⟩,⟨(R u49 Z2515 49),Z6536,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3351,(R (R (R Z7315 u24 24) u88 88) u108 108),Z3351,Z3351⟩⟩,⟨⟨(R u15 Z728 15),Z5057,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5794 u102 102),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2750,(R Z6729 u68 68),Z2750,Z2750⟩,⟨Z3635,(R (R Z7523 u24 24) u88 88),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z41 1) 18),Z3861,(R Z7670 u116 116),(R u18 (R u1 Z41 1) 18)⟩,⟨Z1052,Z5240,Z1052,Z1052⟩,⟨Z2028,Z6069,Z2028,Z2028⟩,⟨(R u126 Z3002 126),Z6939,(R u126 Z3002 126),(R u126 Z3002 126)⟩⟩,⟨⟨(R u15 Z302 15),(R Z4354 u48 48),(R Z7848 u108 108),(R u15 Z302 15)⟩,⟨Z1300,(R Z5385 u102 102),Z1300,Z1300⟩,⟨Z2215,(R (R Z6367 u24 24) u88 88),Z2215,Z2215⟩,⟨(R u126 (R u110 Z3222 110) 126),(R (R Z7082 u24 24) u88 88),(R u126 (R u110 Z3222 110) 126),(R u126 (R u110 Z3222 110) 126)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4782 u72 72),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1492,(R Z5564 u90 90),Z1492,Z1492⟩,⟨Z2541,(R Z6584 u108 108),Z2541,Z2541⟩,⟨Z3418,(R (R Z7399 u24 24) u88 88),Z3418,Z3418⟩⟩,⟨⟨(R u79 Z750 79),(R Z5084 u48 48),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1765,(R Z5824 u48 48),Z1765,Z1765⟩,⟨(R u126 Z2794 126),(R Z6778 u68 68),(R u126 Z2794 126),(R u126 Z2794 126)⟩,⟨Z3677,(R (R (R Z7541 u24 24) u88 88) u108 108),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z3990 u72 72),Z7710,(R u65 Z128 65)⟩,⟨(R u18 Z1093 18),(R (R Z5281 u48 48) u102 102),(R u18 Z1093 18),(R u18 Z1093 18)⟩,⟨Z2086,Z6128,Z2086,Z2086⟩,⟨(R u127 Z3062 127),Z6962,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R Z378 u24 24),Z4470,(R Z378 u24 24),(R Z378 u24 24)⟩,⟨Z1366,(R Z5412 u48 48),Z1366,Z1366⟩,⟨(R Z2319 u46 46),(R (R Z6396 u24 24) u88 88),(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨(R u127 Z3253 127),Z7101,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z646 79),(R (R Z4814 u72 72) u90 90),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R Z1522 u62 62),(R Z5618 u102 102),(R Z1522 u62 62),(R Z1522 u62 62)⟩,⟨(R u49 Z2597 49),Z6628,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3495,(R Z7481 u108 108),Z3495,Z3495⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z5127,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R (R (R u100 (R Z1868 u68 68) 100) u108 108) u116 116),(R Z5863 u48 48),(R (R (R u100 (R Z1868 u68 68) 100) u108 108) u116 116),(R (R (R u100 (R Z1868 u68 68) 100) u108 108) u116 116)⟩,⟨(R u127 Z2850 127),(R (R (R Z6805 u24 24) u68 68) u88 88),(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3703,(R (R (R Z7564 u24 24) u88 88) u116 116),Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4158,Z7752,(R u1 Z213 1)⟩,⟨Z1142,(R Z5308 u48 48),Z1142,Z1142⟩,⟨Z2130,(R (R Z6240 u24 24) u88 88),Z2130,Z2130⟩,⟨(R (R Z3121 u108 108) u116 116),Z6994,(R (R Z3121 u108 108) u116 116),(R (R Z3121 u108 108) u116 116)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4602 u102 102),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1398,(R Z5490 u48 48),Z1398,Z1398⟩,⟨(R u110 (R Z2396 u102 102) 110),Z6444,(R u110 (R Z2396 u102 102) 110),(R u110 (R Z2396 u102 102) 110)⟩,⟨(R u127 (R u126 Z3294 126) 127),Z7144,(R u127 (R u126 Z3294 126) 127),(R u127 (R u126 Z3294 126) 127)⟩⟩,⟨⟨(R Z697 u46 46),(R (R Z4874 u72 72) u102 102),(R Z697 u46 46),(R Z697 u46 46)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5720 u102 102),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R Z2672 u36 36),(R Z6686 u108 108),(R Z2672 u36 36),(R Z2672 u36 36)⟩,⟨Z3575,(R (R Z7504 u24 24) u88 88),Z3575,Z3575⟩⟩,⟨⟨Z949,Z5170,Z949,Z949⟩,⟨(R Z1920 u102 102),(R Z5988 u68 68),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R (R Z2911 u88 88) u116 116),(R Z6846 u68 68),(R (R Z2911 u88 88) u116 116),(R (R Z2911 u88 88) u116 116)⟩,⟨Z3735,(R Z7602 u116 116),Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3828,Z7636,(R u65 Z25 65)⟩,⟨(R Z995 u24 24),Z5215,(R Z995 u24 24),(R Z995 u24 24)⟩,⟨Z2004,(R Z6028 u68 68),Z2004,Z2004⟩,⟨Z2975,(R Z6883 u68 68),Z2975,Z2975⟩⟩,⟨⟨Z267,(R Z4278 u102 102),(R Z7815 u116 116),Z267⟩,⟨(R Z1282 u90 90),Z5350,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2170,Z6343,Z2170,Z2170⟩,⟨(R u126 Z3210 126),(R Z7022 u108 108),(R u126 Z3210 126),(R u126 Z3210 126)⟩⟩,⟨⟨Z512,(R Z4761 u72 72),Z512,Z512⟩,⟨Z1457,(R Z5537 u90 90),Z1457,Z1457⟩,⟨(R u113 Z2525 113),(R Z6551 u108 108),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3359,(R Z7329 u116 116),Z3359,Z3359⟩⟩,⟨⟨(R u15 Z734 15),Z5065,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5799 u102 102),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2769,(R Z6738 u68 68),Z2769,Z2769⟩,⟨Z3642,(R (R (R Z7528 u24 24) u88 88) u116 116),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z45 1) 18),Z3866,Z7677,(R u18 (R u1 Z45 1) 18)⟩,⟨Z1070,(R Z5254 u48 48),Z1070,Z1070⟩,⟨Z2034,(R Z6083 u108 108),Z2034,Z2034⟩,⟨(R Z3015 u90 90),(R (R Z6947 u24 24) u88 88),(R Z3015 u90 90),(R Z3015 u90 90)⟩⟩,⟨⟨(R u15 Z320 15),(R Z4374 u90 90),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1304,Z5390,Z1304,Z1304⟩,⟨(R Z2237 u108 108),(R (R Z6375 u24 24) u88 88),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u63 Z3234 63),(R (R Z7086 u24 24) u88 88),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R (R u76 (R Z613 u68 68) 76) u108 108),(R Z4788 u72 72),(R (R u76 (R Z613 u68 68) 76) u108 108),(R (R u76 (R Z613 u68 68) 76) u108 108)⟩,⟨Z1499,(R Z5569 u90 90),Z1499,Z1499⟩,⟨(R u49 (R u18 Z2545 18) 49),Z6595,(R u49 (R u18 Z2545 18) 49),(R u49 (R u18 Z2545 18) 49)⟩,⟨Z3455,(R (R Z7403 u24 24) u88 88),Z3455,Z3455⟩⟩,⟨⟨(R u79 Z754 79),Z5095,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R Z1788 u36 36),Z5835,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u63 Z2808 63),(R Z6791 u68 68),(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3683,(R (R Z7546 u24 24) u88 88),Z3683,Z3683⟩⟩⟩,⟨⟨⟨Z147,(R (R Z4014 u72 72) u102 102),(R Z7718 u108 108),Z147⟩,⟨Z1110,Z5289,Z1110,Z1110⟩,⟨Z2104,Z6143,Z2104,Z2104⟩,⟨Z3083,Z6971,Z3083,Z3083⟩⟩,⟨⟨(R u1 Z414 1),Z4494,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1375,(R Z5424 u90 90),Z1375,Z1375⟩,⟨(R u110 Z2329 110),Z6407,(R u110 Z2329 110),(R u110 Z2329 110)⟩,⟨(R u127 Z3257 127),(R Z7115 u116 116),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z657 79),(R (R Z4819 u72 72) u90 90),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u126 Z1536 126),(R Z5648 u48 48),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R u113 Z2633 113),Z6647,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3510,(R (R Z7491 u24 24) u88 88),Z3510,Z3510⟩⟩,⟨⟨(R u18 (R Z885 u17 17) 18),(R Z5139 u102 102),(R u18 (R Z885 u17 17) 18),(R u18 (R Z885 u17 17) 18)⟩,⟨Z1873,(R Z5956 u68 68),Z1873,Z1873⟩,⟨Z2871,(R Z6812 u68 68),Z2871,Z2871⟩,⟨Z3712,(R Z7575 u116 116),Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z4174 u48 48),Z7768,(R u65 Z227 65)⟩,⟨Z1168,(R Z5327 u90 90),Z1168,Z1168⟩,⟨Z2135,Z6256,Z2135,Z2135⟩,⟨(R u63 Z3136 63),Z6999,(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨Z465,Z4622,Z465,Z465⟩,⟨Z1405,(R Z5504 u48 48),Z1405,Z1405⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6475 u108 108),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3298 127),(R Z7158 u108 108),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u110 Z707 110),(R (R Z4879 u48 48) u72 72),(R u110 Z707 110),(R u110 Z707 110)⟩,⟨(R Z1628 u24 24),(R Z5728 u48 48),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u49 Z2706 49),Z6710,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3595,(R (R (R Z7509 u24 24) u88 88) u116 116),Z3595,Z3595⟩⟩,⟨⟨Z964,(R Z5179 u48 48),Z964,Z964⟩,⟨Z1927,(R Z5995 u68 68),Z1927,Z1927⟩,⟨(R u49 Z2920 49),(R Z6856 u68 68),(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3763,Z7606,Z3763,Z3763⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3793,Z7612,(R u1 Z5 1)⟩,⟨Z970,Z5196,Z970,Z970⟩,⟨Z1936,(R Z6008 u68 68),Z1936,Z1936⟩,⟨(R u113 Z2943 113),(R Z6862 u68 68),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u65 Z239 65),Z4202,(R Z7789 u108 108),(R u65 Z239 65)⟩,⟨(R Z1179 u88 88),(R Z5333 u90 90),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2144,(R Z6283 u116 116),Z2144,Z2144⟩,⟨(R u127 (R u126 Z3151 126) 127),Z7009,(R u127 (R u126 Z3151 126) 127),(R u127 (R u126 Z3151 126) 127)⟩⟩,⟨⟨(R Z481 u12 12),(R Z4658 u48 48),(R Z481 u12 12),(R Z481 u12 12)⟩,⟨(R u76 Z1426 76),(R Z5521 u90 90),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R u110 Z2494 110),Z6511,(R u110 Z2494 110),(R u110 Z2494 110)⟩,⟨Z3319,(R (R Z7293 u24 24) u88 88),Z3319,Z3319⟩⟩,⟨⟨Z714,(R Z4887 u72 72),Z714,Z714⟩,⟨Z1645,(R Z5747 u48 48),Z1645,Z1645⟩,⟨(R u113 Z2732 113),(R Z6720 u68 68),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3616,(R (R Z7514 u24 24) u88 88),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3842,Z7644,(R u65 Z34 65)⟩,⟨Z1023,(R (R Z5226 u90 90) u102 102),Z1023,Z1023⟩,⟨Z2013,(R (R Z6047 u24 24) u88 88),Z2013,Z2013⟩,⟨(R Z2988 u62 62),(R Z6896 u108 108),(R Z2988 u62 62),(R Z2988 u62 62)⟩⟩,⟨⟨(R Z294 u72 72),Z4302,(R Z7831 u116 116),(R Z294 u72 72)⟩,⟨(R u18 Z1290 18),Z5366,(R u18 Z1290 18),(R u18 Z1290 18)⟩,⟨(R u110 Z2181 110),(R (R Z6354 u24 24) u88 88),(R u110 Z2181 110),(R u110 Z2181 110)⟩,⟨(R u126 (R u110 Z3215 110) 126),Z7036,(R u126 (R u110 Z3215 110) 126),(R u126 (R u110 Z3215 110) 126)⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),(R Z4773 u72 72),(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨Z1471,(R (R Z5552 u90 90) u102 102),Z1471,Z1471⟩,⟨(R u113 Z2531 113),Z6571,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3393,Z7371,Z3393,Z3393⟩⟩,⟨⟨(R u79 Z743 79),(R Z5074 u90 90),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z1735 u36 36),(R (R Z5811 u48 48) u102 102),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R Z2778 u62 62),(R Z6747 u68 68),(R Z2778 u62 62),(R Z2778 u62 62)⟩,⟨Z3651,(R (R Z7533 u24 24) u88 88),Z3651,Z3651⟩⟩⟩,⟨⟨⟨Z88,Z3881,Z7691,Z88⟩,⟨Z1076,Z5263,Z1076,Z1076⟩,⟨(R u100 Z2061 100),Z6111,(R u100 Z2061 100),(R u100 Z2061 100)⟩,⟨(R u127 Z3045 127),(R (R Z6952 u24 24) u88 88),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u79 Z346 79),(R Z4410 u90 90),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1311,(R Z5399 u48 48),Z1311,Z1311⟩,⟨(R (R Z2263 u36 36) u48 48),(R (R (R Z6383 u24 24) u88 88) u108 108),(R (R Z2263 u36 36) u48 48),(R (R Z2263 u36 36) u48 48)⟩,⟨(R u63 Z3244 63),(R (R (R Z7092 u24 24) u88 88) u116 116),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨Z618,(R Z4794 u72 72),Z618,Z618⟩,⟨Z1505,(R (R Z5582 u48 48) u90 90),Z1505,Z1505⟩,⟨(R u49 (R u18 Z2550 18) 49),Z6607,(R u49 (R u18 Z2550 18) 49),(R u49 (R u18 Z2550 18) 49)⟩,⟨Z3464,(R (R Z7410 u24 24) u88 88),Z3464,Z3464⟩⟩,⟨⟨(R u15 Z766 15),(R Z5107 u90 90),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u100 Z1798 100),Z5844,(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R u127 Z2834 127),(R (R (R Z6797 u24 24) u68 68) u88 88),(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3690,(R (R (R Z7552 u24 24) u88 88) u108 108),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u36 36),(R Z4038 u72 72),(R Z7726 u108 108),(R (R Z166 u12 12) u36 36)⟩,⟨(R (R Z1124 u82 82) u88 88),(R Z5299 u48 48),(R (R Z1124 u82 82) u88 88),(R (R Z1124 u82 82) u88 88)⟩,⟨Z2110,(R Z6158 u116 116),Z2110,Z2110⟩,⟨Z3093,Z6984,Z3093,Z3093⟩⟩,⟨⟨(R u65 Z434 65),Z4526,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1389,Z5457,Z1389,Z1389⟩,⟨(R u126 (R u110 Z2377 110) 126),Z6426,(R u126 (R u110 Z2377 110) 126),(R u126 (R u110 Z2377 110) 126)⟩,⟨(R u127 Z3263 127),Z7129,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z671,(R (R Z4829 u72 72) u102 102),Z671,Z671⟩,⟨(R Z1547 u90 90),(R Z5673 u102 102),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨Z2652,Z6667,Z2652,Z2652⟩,⟨Z3536,(R (R (R Z7496 u24 24) u88 88) u108 108),Z3536,Z3536⟩⟩,⟨⟨Z917,(R Z5159 u102 102),Z917,Z917⟩,⟨Z1896,(R Z5972 u68 68),Z1896,Z1896⟩,⟨Z2888,(R Z6818 u68 68),Z2888,Z2888⟩,⟨Z3722,(R Z7583 u108 108),Z3722,Z3722⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u17 17),Z3800,(R Z7618 u108 108),(R (R u1 Z18 1) u17 17)⟩,⟨Z978,Z5201,Z978,Z978⟩,⟨(R Z1945 u46 46),(R (R Z6017 u68 68) u116 116),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u113 Z2953 113),(R Z6872 u68 68),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z251,Z4242,(R Z7798 u108 108),Z251⟩,⟨Z1236,(R Z5337 u90 90),Z1236,Z1236⟩,⟨Z2151,(R (R Z6295 u24 24) u88 88),Z2151,Z2151⟩,⟨(R u127 Z3162 127),Z7014,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R Z485 u12 12),Z4698,(R Z485 u12 12),(R Z485 u12 12)⟩,⟨(R u76 Z1437 76),(R (R Z5528 u48 48) u90 90),(R u76 Z1437 76),(R u76 Z1437 76)⟩,⟨(R u49 Z2510 49),Z6527,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3325,(R (R Z7310 u24 24) u88 88),Z3325,Z3325⟩⟩,⟨⟨Z718,(R (R Z4898 u48 48) u72 72),Z718,Z718⟩,⟨(R Z1656 u88 88),(R Z5791 u102 102),(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u113 Z2743 113),(R Z6725 u68 68),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3620,(R (R (R Z7519 u24 24) u88 88) u116 116),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z38 1) 18),Z3849,Z7651,(R u18 (R u1 Z38 1) 18)⟩,⟨(R Z1046 u17 17),(R (R Z5231 u48 48) u90 90),(R Z1046 u17 17),(R Z1046 u17 17)⟩,⟨Z2024,Z6063,Z2024,Z2024⟩,⟨(R u126 Z2992 126),(R Z6929 u116 116),(R u126 Z2992 126),(R u126 Z2992 126)⟩⟩,⟨⟨(R Z298 u102 102),Z4326,(R Z7841 u116 116),(R Z298 u102 102)⟩,⟨(R u18 Z1297 18),(R Z5382 u102 102),(R u18 Z1297 18),(R u18 Z1297 18)⟩,⟨Z2191,(R (R Z6362 u24 24) u88 88),Z2191,Z2191⟩,⟨(R u126 (R u110 Z3219 110) 126),(R (R Z7068 u24 24) u88 88),(R u126 (R u110 Z3219 110) 126),(R u126 (R u110 Z3219 110) 126)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4779 u72 72),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1481,(R (R Z5557 u90 90) u102 102),Z1481,Z1481⟩,⟨(R u113 Z2537 113),Z6580,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3403,(R Z7395 u116 116),Z3403,Z3403⟩⟩,⟨⟨(R u79 Z747 79),Z5080,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u100 Z1753 100),(R Z5819 u48 48),(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R u126 Z2788 126),(R Z6771 u68 68),(R u126 Z2788 126),(R u126 Z2788 126)⟩,⟨Z3668,(R (R Z7538 u24 24) u88 88),Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z3978 u72 72),Z7696,(R u1 Z104 1)⟩,⟨Z1084,(R Z5277 u102 102),Z1084,Z1084⟩,⟨(R (R Z2080 u72 72) u102 102),Z6117,(R (R Z2080 u72 72) u102 102),(R (R Z2080 u72 72) u102 102)⟩,⟨(R u127 Z3056 127),(R (R Z6957 u24 24) u88 88),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z366,Z4442,Z366,Z366⟩,⟨Z1356,Z5405,Z1356,Z1356⟩,⟨Z2314,(R (R (R Z6392 u24 24) u88 88) u116 116),Z2314,Z2314⟩,⟨(R u127 Z3250 127),Z7098,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u15 Z630 15),(R (R Z4799 u72 72) u90 90),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1512,(R Z5604 u48 48),Z1512,Z1512⟩,⟨(R u113 Z2575 113),(R Z6619 u116 116),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3489,Z7442,Z3489,Z3489⟩⟩,⟨⟨(R u79 (R u76 Z790 76) 79),(R Z5112 u90 90),(R u79 (R u76 Z790 76) 79),(R u79 (R u76 Z790 76) 79)⟩,⟨(R u100 Z1845 100),Z5854,(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨(R u127 Z2846 127),(R (R (R (R Z6801 u24 24) u68 68) u88 88) u108 108),(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3697,(R (R (R (R Z7558 u24 24) u88 88) u108 108) u116 116),Z3697,Z3697⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4142,(R Z7743 u108 108),(R u1 Z200 1)⟩,⟨(R (R Z1128 u82 82) u88 88),Z5304,(R (R Z1128 u82 82) u88 88),(R (R Z1128 u82 82) u88 88)⟩,⟨Z2121,Z6168,Z2121,Z2121⟩,⟨Z3110,Z6990,Z3110,Z3110⟩⟩,⟨⟨(R u65 Z446 65),(R Z4590 u102 102),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1394,Z5481,Z1394,Z1394⟩,⟨(R u126 (R u110 Z2386 110) 126),(R Z6438 u116 116),(R u126 (R u110 Z2386 110) 126),(R u126 (R u110 Z2386 110) 126)⟩,⟨(R u127 (R u126 Z3291 126) 127),Z7136,(R u127 (R u126 Z3291 126) 127),(R u127 (R u126 Z3291 126) 127)⟩⟩,⟨⟨(R Z694 u46 46),(R (R Z4869 u72 72) u102 102),(R Z694 u46 46),(R Z694 u46 46)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5717 u102 102),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R Z2668 u36 36),(R (R Z6678 u108 108) u116 116),(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3553,(R (R Z7501 u24 24) u88 88),Z3553,Z3553⟩⟩,⟨⟨(R Z940 u17 17),Z5166,(R Z940 u17 17),(R Z940 u17 17)⟩,⟨Z1917,(R Z5978 u68 68),Z1917,Z1917⟩,⟨(R (R Z2908 u88 88) u116 116),(R (R Z6836 u68 68) u116 116),(R (R Z2908 u88 88) u116 116),(R (R Z2908 u88 88) u116 116)⟩,⟨Z3730,Z7597,Z3730,Z3730⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3817,(R Z7626 u108 108),(R u65 Z22 65)⟩,⟨(R u18 Z985 18),Z5206,(R u18 Z985 18),(R u18 Z985 18)⟩,⟨Z1998,(R Z6023 u68 68),Z1998,Z1998⟩,⟨Z2961,(R (R Z6877 u68 68) u108 108),Z2961,Z2961⟩⟩,⟨⟨Z261,Z4262,Z7807,Z261⟩,⟨(R Z1260 u17 17),Z5345,(R Z1260 u17 17),(R Z1260 u17 17)⟩,⟨(R u110 Z2167 110),Z6318,(R u110 Z2167 110),(R u110 Z2167 110)⟩,⟨(R u127 Z3166 127),(R Z7019 u116 116),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u76 Z498 76),(R Z4752 u72 72),(R u76 Z498 76),(R u76 Z498 76)⟩,⟨(R Z1442 u90 90),(R Z5534 u90 90),(R Z1442 u90 90),(R Z1442 u90 90)⟩,⟨(R u49 Z2516 49),Z6539,(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨Z3352,(R (R (R Z7317 u24 24) u88 88) u116 116),Z3352,Z3352⟩⟩,⟨⟨(R u15 Z730 15),(R Z5059 u90 90),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5796 u102 102),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2753,(R Z6730 u68 68),Z2753,Z2753⟩,⟨Z3637,(R (R Z7524 u24 24) u88 88),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3862,Z7672,(R u1 Z42 1)⟩,⟨Z1053,(R Z5243 u48 48),Z1053,Z1053⟩,⟨Z2029,Z6071,Z2029,Z2029⟩,⟨(R u126 Z3003 126),(R Z6941 u108 108),(R u126 Z3003 126),(R u126 Z3003 126)⟩⟩,⟨⟨(R u15 Z305 15),(R Z4355 u48 48),(R Z7852 u116 116),(R u15 Z305 15)⟩,⟨Z1301,(R (R Z5386 u48 48) u102 102),Z1301,Z1301⟩,⟨Z2229,(R (R Z6368 u24 24) u88 88),Z2229,Z2229⟩,⟨(R u126 (R u110 Z3223 110) 126),(R (R Z7083 u24 24) u88 88),(R u126 (R u110 Z3223 110) 126),(R u126 (R u110 Z3223 110) 126)⟩⟩,⟨⟨(R u76 Z594 76),(R (R Z4785 u72 72) u90 90),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨Z1495,(R Z5566 u90 90),Z1495,Z1495⟩,⟨(R u49 Z2542 49),(R Z6589 u116 116),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3420,(R (R Z7400 u24 24) u88 88),Z3420,Z3420⟩⟩,⟨⟨(R u79 Z751 79),Z5085,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1783,(R Z5828 u48 48),Z1783,Z1783⟩,⟨(R u126 Z2797 126),(R (R (R Z6779 u24 24) u68 68) u88 88),(R u126 Z2797 126),(R u126 Z2797 126)⟩,⟨Z3679,(R (R (R Z7543 u24 24) u88 88) u116 116),Z3679,Z3679⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z3994 u72 72) u90 90),Z7711,(R u65 Z129 65)⟩,⟨(R u18 Z1094 18),(R Z5282 u102 102),(R u18 Z1094 18),(R u18 Z1094 18)⟩,⟨Z2095,Z6131,Z2095,Z2095⟩,⟨(R u127 Z3063 127),Z6965,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R Z379 u24 24),(R Z4478 u102 102),(R Z379 u24 24),(R Z379 u24 24)⟩,⟨Z1369,(R Z5413 u48 48),Z1369,Z1369⟩,⟨(R u110 Z2326 110),(R (R Z6398 u24 24) u88 88),(R u110 Z2326 110),(R u110 Z2326 110)⟩,⟨(R u127 Z3254 127),(R Z7102 u108 108),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z647 79),(R (R Z4815 u72 72) u90 90),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1528,(R Z5622 u102 102),Z1528,Z1528⟩,⟨(R u49 Z2598 49),Z6631,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3496,Z7488,Z3496,Z3496⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z5129 u102 102),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R (R (R u100 (R Z1869 u68 68) 100) u108 108) u116 116),(R Z5864 u48 48),(R (R (R u100 (R Z1869 u68 68) 100) u108 108) u116 116),(R (R (R u100 (R Z1869 u68 68) 100) u108 108) u116 116)⟩,⟨(R u127 Z2852 127),(R Z6807 u68 68),(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3704,(R (R (R Z7565 u24 24) u88 88) u116 116),Z3704,Z3704⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4162,(R Z7754 u108 108),(R u65 Z221 65)⟩,⟨(R Z1153 u24 24),Z5310,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2131,Z6244,Z2131,Z2131⟩,⟨(R (R Z3122 u108 108) u116 116),Z6995,(R (R Z3122 u108 108) u116 116),(R (R Z3122 u108 108) u116 116)⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4606 u48 48) u102 102),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1399,Z5491,Z1399,Z1399⟩,⟨Z2401,Z6446,Z2401,Z2401⟩,⟨(R u127 Z3295 127),Z7150,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨Z702,(R Z4876 u72 72),Z702,Z702⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z5721 u48 48) u102 102),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R Z2673 u36 36),(R Z6688 u108 108),(R Z2673 u36 36),(R Z2673 u36 36)⟩,⟨Z3578,(R (R Z7505 u24 24) u88 88),Z3578,Z3578⟩⟩,⟨⟨Z950,Z5172,Z950,Z950⟩,⟨(R Z1922 u102 102),(R Z5991 u68 68),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2912,(R Z6847 u68 68),Z2912,Z2912⟩,⟨Z3739,Z7603,Z3739,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3829,(R Z7638 u108 108),(R u65 Z26 65)⟩,⟨(R (R (R Z1017 u68 68) u82 82) u88 88),(R Z5218 u48 48),(R (R (R Z1017 u68 68) u82 82) u88 88),(R (R (R Z1017 u68 68) u82 82) u88 88)⟩,⟨Z2006,Z6031,Z2006,Z2006⟩,⟨Z2980,(R (R Z6887 u24 24) u88 88),Z2980,Z2980⟩⟩,⟨⟨Z270,Z4282,Z7817,Z270⟩,⟨(R Z1283 u90 90),Z5352,(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2171,Z6344,Z2171,Z2171⟩,⟨(R u126 (R u110 Z3211 110) 126),Z7026,(R u126 (R u110 Z3211 110) 126),(R u126 (R u110 Z3211 110) 126)⟩⟩,⟨⟨(R u15 Z524 15),(R (R Z4764 u48 48) u72 72),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1464,(R (R Z5538 u48 48) u90 90),Z1464,Z1464⟩,⟨(R u113 Z2526 113),(R Z6552 u108 108),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3375,(R Z7340 u116 116),Z3375,Z3375⟩⟩,⟨⟨(R u15 Z735 15),Z5068,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5800 u102 102),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R Z2774 u62 62),(R Z6742 u68 68),(R Z2774 u62 62),(R Z2774 u62 62)⟩,⟨Z3644,(R (R Z7529 u24 24) u88 88),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3868,(R Z7681 u108 108),(R u65 Z66 65)⟩,⟨Z1071,Z5256,Z1071,Z1071⟩,⟨Z2040,(R Z6084 u108 108),Z2040,Z2040⟩,⟨Z3018,(R (R Z6948 u24 24) u88 88),Z3018,Z3018⟩⟩,⟨⟨(R u79 Z340 79),(R Z4378 u90 90),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u18 Z1305 18),(R Z5393 u48 48),(R u18 Z1305 18),(R u18 Z1305 18)⟩,⟨(R Z2238 u108 108),(R (R Z6378 u24 24) u88 88),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u63 Z3235 63),(R (R Z7087 u24 24) u88 88),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R (R u76 Z614 76) u108 108),(R (R Z4790 u72 72) u102 102),(R (R u76 Z614 76) u108 108),(R (R u76 Z614 76) u108 108)⟩,⟨Z1500,(R (R Z5573 u48 48) u90 90),Z1500,Z1500⟩,⟨(R u49 Z2546 49),Z6596,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3456,(R (R Z7404 u24 24) u88 88),Z3456,Z3456⟩⟩,⟨⟨(R u79 Z757 79),(R Z5098 u48 48),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R Z1789 u36 36),Z5838,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u63 Z2811 63),(R (R (R Z6793 u24 24) u68 68) u88 88),(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3684,(R (R (R Z7547 u24 24) u88 88) u108 108),Z3684,Z3684⟩⟩⟩,⟨⟨⟨Z153,(R Z4018 u72 72),(R Z7720 u116 116),Z153⟩,⟨Z1111,Z5290,Z1111,Z1111⟩,⟨Z2105,Z6147,Z2105,Z2105⟩,⟨Z3085,Z6972,Z3085,Z3085⟩⟩,⟨⟨(R u1 Z415 1),(R Z4498 u48 48),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1376,(R (R Z5427 u48 48) u90 90),Z1376,Z1376⟩,⟨(R u110 Z2330 110),Z6410,(R u110 Z2330 110),(R u110 Z2330 110)⟩,⟨(R u127 Z3258 127),Z7118,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z4820 u72 72) u90 90),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1540,(R Z5654 u102 102),Z1540,Z1540⟩,⟨(R u113 Z2634 113),(R Z6655 u108 108),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3517,(R (R Z7492 u24 24) u88 88),Z3517,Z3517⟩⟩,⟨⟨(R u18 (R Z886 u17 17) 18),(R Z5144 u48 48),(R u18 (R Z886 u17 17) 18),(R u18 (R Z886 u17 17) 18)⟩,⟨Z1885,(R Z5959 u68 68),Z1885,Z1885⟩,⟨(R Z2882 u24 24),(R (R Z6813 u68 68) u108 108),(R Z2882 u24 24),(R Z2882 u24 24)⟩,⟨Z3715,Z7577,Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4178,(R Z7771 u108 108),(R u65 Z232 65)⟩,⟨Z1171,(R Z5328 u90 90),Z1171,Z1171⟩,⟨Z2136,Z6260,Z2136,Z2136⟩,⟨(R u63 Z3137 63),Z7000,(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨Z466,Z4626,Z466,Z466⟩,⟨Z1407,(R Z5510 u90 90),Z1407,Z1407⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6483 u116 116),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3299 127),(R Z7160 u116 116),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨Z708,(R Z4881 u72 72),Z708,Z708⟩,⟨Z1629,(R Z5734 u48 48),Z1629,Z1629⟩,⟨(R u49 Z2707 49),Z6712,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3602,(R (R Z7510 u24 24) u88 88),Z3602,Z3602⟩⟩,⟨⟨Z965,(R Z5183 u48 48),Z965,Z965⟩,⟨Z1928,(R Z5996 u68 68),Z1928,Z1928⟩,⟨(R u49 Z2921 49),(R Z6857 u68 68),(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z3765,(R Z7607 u108 108),Z3765,Z3765⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3794,(R Z7613 u108 108),(R u1 Z8 1)⟩,⟨(R u18 Z972 18),Z5197,(R u18 Z972 18),(R u18 Z972 18)⟩,⟨Z1937,(R (R Z6010 u68 68) u108 108),Z1937,Z1937⟩,⟨(R u113 Z2946 113),(R (R Z6866 u68 68) u116 116),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z244,Z4210,(R Z7790 u108 108),Z244⟩,⟨(R Z1180 u88 88),(R Z5334 u90 90),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2145,Z6288,Z2145,Z2145⟩,⟨(R u127 (R u126 Z3152 126) 127),Z7010,(R u127 (R u126 Z3152 126) 127),(R u127 (R u126 Z3152 126) 127)⟩⟩,⟨⟨(R Z482 u12 12),(R Z4678 u48 48),(R Z482 u12 12),(R Z482 u12 12)⟩,⟨(R u76 Z1428 76),(R (R Z5523 u90 90) u102 102),(R u76 Z1428 76),(R u76 Z1428 76)⟩,⟨(R u110 Z2495 110),(R Z6515 u108 108),(R u110 Z2495 110),(R u110 Z2495 110)⟩,⟨Z3320,(R (R Z7307 u24 24) u88 88),Z3320,Z3320⟩⟩,⟨⟨(R u110 Z715 110),(R Z4889 u72 72),(R u110 Z715 110),(R u110 Z715 110)⟩,⟨(R Z1653 u88 88),(R Z5748 u48 48),(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u113 Z2733 113),(R Z6721 u68 68),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3617,(R (R Z7515 u24 24) u88 88),Z3617,Z3617⟩⟩⟩,⟨⟨⟨Z35,Z3843,Z7646,Z35⟩,⟨Z1025,(R Z5227 u90 90),Z1025,Z1025⟩,⟨Z2015,Z6051,Z2015,Z2015⟩,⟨Z2989,Z6899,Z2989,Z2989⟩⟩,⟨⟨(R (R Z295 u72 72) u102 102),(R Z4314 u90 90),Z7832,(R (R Z295 u72 72) u102 102)⟩,⟨(R u18 Z1293 18),(R Z5369 u48 48),(R u18 Z1293 18),(R u18 Z1293 18)⟩,⟨Z2182,(R (R Z6358 u24 24) u88 88),Z2182,Z2182⟩,⟨(R u126 Z3216 126),(R (R Z7054 u24 24) u88 88),(R u126 Z3216 126),(R u126 Z3216 126)⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),(R (R Z4775 u72 72) u102 102),(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨Z1478,(R (R Z5554 u90 90) u102 102),Z1478,Z1478⟩,⟨(R u113 Z2533 113),Z6572,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3395,(R Z7374 u116 116),Z3395,Z3395⟩⟩,⟨⟨(R u79 Z744 79),Z5076,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z1736 u36 36),(R (R Z5812 u48 48) u102 102),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R Z2779 u62 62),(R (R (R Z6765 u24 24) u68 68) u88 88),(R Z2779 u62 62),(R Z2779 u62 62)⟩,⟨Z3661,(R (R (R Z7534 u24 24) u88 88) u108 108),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3882,(R Z7692 u108 108),(R u1 Z90 1)⟩,⟨(R u18 Z1081 18),(R Z5264 u48 48),(R u18 Z1081 18),(R u18 Z1081 18)⟩,⟨(R u100 Z2062 100),(R (R Z6114 u24 24) u88 88),(R u100 Z2062 100),(R u100 Z2062 100)⟩,⟨(R u127 Z3049 127),(R (R Z6953 u24 24) u88 88),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R Z349 u72 72),Z4426,(R Z349 u72 72),(R Z349 u72 72)⟩,⟨Z1341,Z5400,Z1341,Z1341⟩,⟨(R (R (R Z2264 u12 12) u36 36) u48 48),(R (R (R Z6384 u24 24) u88 88) u108 108),(R (R (R Z2264 u12 12) u36 36) u48 48),(R (R (R Z2264 u12 12) u36 36) u48 48)⟩,⟨(R u63 Z3247 63),(R (R Z7093 u24 24) u88 88),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u15 Z619 15),(R (R Z4795 u48 48) u72 72),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1506,(R Z5584 u90 90),Z1506,Z1506⟩,⟨(R u49 (R u18 Z2551 18) 49),Z6608,(R u49 (R u18 Z2551 18) 49),(R u49 (R u18 Z2551 18) 49)⟩,⟨Z3465,(R Z7418 u108 108),Z3465,Z3465⟩⟩,⟨⟨(R u79 (R u76 Z785 76) 79),(R Z5108 u90 90),(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨(R u100 Z1799 100),(R Z5847 u48 48),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u127 Z2837 127),(R (R (R Z6798 u24 24) u68 68) u88 88),(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3691,(R (R (R Z7554 u24 24) u88 88) u116 116),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R (R Z167 u12 12) u36 36),Z4126,(R Z7730 u116 116),(R (R Z167 u12 12) u36 36)⟩,⟨(R (R Z1125 u82 82) u88 88),Z5300,(R (R Z1125 u82 82) u88 88),(R (R Z1125 u82 82) u88 88)⟩,⟨Z2112,(R Z6159 u116 116),Z2112,Z2112⟩,⟨Z3094,Z6985,Z3094,Z3094⟩⟩,⟨⟨(R u65 Z437 65),Z4534,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1390,(R Z5460 u48 48),Z1390,Z1390⟩,⟨(R u110 Z2378 110),(R Z6430 u108 108),(R u110 Z2378 110),(R u110 Z2378 110)⟩,⟨(R u63 Z3269 63),Z7131,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z688,(R (R Z4850 u72 72) u102 102),Z688,Z688⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5675 u102 102),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2654,Z6668,Z2654,Z2654⟩,⟨Z3538,(R (R (R Z7498 u24 24) u88 88) u116 116),Z3538,Z3538⟩⟩,⟨⟨Z922,(R (R Z5161 u48 48) u102 102),Z922,Z922⟩,⟨Z1897,(R (R (R Z5974 u24 24) u68 68) u88 88),Z1897,Z1897⟩,⟨Z2899,(R Z6822 u68 68),Z2899,Z2899⟩,⟨Z3725,(R Z7585 u116 116),Z3725,Z3725⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3810,(R Z7620 u116 116),(R u65 Z19 65)⟩,⟨Z979,Z5202,Z979,Z979⟩,⟨(R Z1946 u46 46),(R (R Z6018 u68 68) u116 116),(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u113 Z2955 113),(R Z6873 u68 68),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z256,Z4247,(R Z7800 u116 116),Z256⟩,⟨Z1238,(R Z5338 u90 90),Z1238,Z1238⟩,⟨Z2152,(R (R Z6296 u24 24) u88 88),Z2152,Z2152⟩,⟨(R u127 Z3163 127),Z7015,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u76 Z486 76),(R Z4710 u48 48),(R u76 Z486 76),(R u76 Z486 76)⟩,⟨Z1438,(R Z5529 u90 90),Z1438,Z1438⟩,⟨(R u49 Z2511 49),Z6530,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3326,(R (R Z7311 u24 24) u88 88),Z3326,Z3326⟩⟩,⟨⟨(R u15 Z726 15),(R (R Z4899 u48 48) u72 72),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R Z1657 u88 88),(R (R Z5792 u48 48) u102 102),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u113 Z2744 113),(R (R Z6726 u68 68) u108 108),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3632,(R (R Z7520 u24 24) u88 88),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3854,(R Z7657 u116 116),(R u1 Z39 1)⟩,⟨(R Z1048 u17 17),(R Z5232 u90 90),(R Z1048 u17 17),(R Z1048 u17 17)⟩,⟨Z2025,Z6067,Z2025,Z2025⟩,⟨Z2994,(R (R Z6932 u24 24) u88 88),Z2994,Z2994⟩⟩,⟨⟨(R (R Z299 u72 72) u102 102),(R Z4334 u102 102),(R (R Z7846 u108 108) u116 116),(R (R Z299 u72 72) u102 102)⟩,⟨Z1298,(R Z5383 u102 102),Z1298,Z1298⟩,⟨Z2212,(R (R Z6363 u24 24) u88 88),Z2212,Z2212⟩,⟨(R u126 (R u110 Z3220 110) 126),Z7069,(R u126 (R u110 Z3220 110) 126),(R u126 (R u110 Z3220 110) 126)⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z4780 u48 48) u72 72),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1482,(R Z5559 u90 90),Z1482,Z1482⟩,⟨(R u113 Z2538 113),(R Z6582 u108 108),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3412,(R Z7396 u116 116),Z3412,Z3412⟩⟩,⟨⟨(R u79 Z748 79),Z5081,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u100 Z1754 100),Z5820,(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨(R u126 Z2790 126),(R (R Z6776 u68 68) u116 116),(R u126 Z2790 126),(R u126 Z2790 126)⟩,⟨Z3670,(R (R Z7539 u24 24) u88 88),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z3982 u72 72),(R Z7707 u108 108),(R u65 Z126 65)⟩,⟨Z1085,(R Z5278 u102 102),Z1085,Z1085⟩,⟨Z2083,Z6119,Z2083,Z2083⟩,⟨(R u127 Z3057 127),(R (R Z6958 u24 24) u88 88),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R Z376 u24 24),(R Z4454 u48 48),(R Z376 u24 24),(R Z376 u24 24)⟩,⟨Z1363,(R Z5408 u48 48),Z1363,Z1363⟩,⟨(R Z2317 u46 46),(R (R Z6394 u24 24) u88 88),(R Z2317 u46 46),(R Z2317 u46 46)⟩,⟨(R u127 Z3251 127),Z7099,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4806 u72 72),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1514,Z5606,Z1514,Z1514⟩,⟨(R (R Z2593 u82 82) u116 116),Z6622,(R (R Z2593 u82 82) u116 116),(R (R Z2593 u82 82) u116 116)⟩,⟨Z3491,(R Z7458 u116 116),Z3491,Z3491⟩⟩,⟨⟨(R u79 (R u76 Z791 76) 79),(R Z5113 u90 90),(R u79 (R u76 Z791 76) 79),(R u79 (R u76 Z791 76) 79)⟩,⟨(R (R (R u100 Z1865 100) u108 108) u116 116),(R Z5857 u48 48),(R (R (R u100 Z1865 100) u108 108) u116 116),(R (R (R u100 Z1865 100) u108 108) u116 116)⟩,⟨(R u127 Z2847 127),(R (R (R (R Z6803 u24 24) u68 68) u88 88) u116 116),(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3699,(R (R (R Z7559 u24 24) u88 88) u108 108),Z3699,Z3699⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4146,Z7746,(R u1 Z201 1)⟩,⟨Z1129,Z5305,Z1129,Z1129⟩,⟨Z2122,Z6236,Z2122,Z2122⟩,⟨(R (R Z3118 u108 108) u116 116),Z6991,(R (R Z3118 u108 108) u116 116),(R (R Z3118 u108 108) u116 116)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4591 u102 102),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1395,Z5488,Z1395,Z1395⟩,⟨(R u126 (R u110 Z2390 110) 126),Z6442,(R u126 (R u110 Z2390 110) 126),(R u126 (R u110 Z2390 110) 126)⟩,⟨(R u127 (R u126 Z3292 126) 127),Z7139,(R u127 (R u126 Z3292 126) 127),(R u127 (R u126 Z3292 126) 127)⟩⟩,⟨⟨(R Z695 u46 46),(R (R (R Z4872 u48 48) u72 72) u102 102),(R Z695 u46 46),(R Z695 u46 46)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5718 u102 102),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R Z2670 u36 36),(R (R Z6679 u108 108) u116 116),(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨Z3557,(R (R Z7502 u24 24) u88 88),Z3557,Z3557⟩⟩,⟨⟨(R Z941 u17 17),Z5167,(R Z941 u17 17),(R Z941 u17 17)⟩,⟨(R Z1918 u102 102),(R Z5980 u68 68),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R Z2909 u88 88),(R Z6837 u68 68),(R Z2909 u88 88),(R Z2909 u88 88)⟩,⟨Z3732,Z7599,Z3732,Z3732⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3823,(R Z7631 u116 116),(R u65 Z23 65)⟩,⟨(R u18 Z986 18),(R Z5208 u90 90),(R u18 Z986 18),(R u18 Z986 18)⟩,⟨Z2001,(R Z6024 u68 68),Z2001,Z2001⟩,⟨Z2965,(R (R Z6881 u68 68) u116 116),Z2965,Z2965⟩⟩,⟨⟨Z262,Z4266,(R Z7810 u108 108),Z262⟩,⟨Z1273,(R Z5348 u48 48),Z1273,Z1273⟩,⟨(R u110 Z2168 110),(R Z6332 u108 108),(R u110 Z2168 110),(R u110 Z2168 110)⟩,⟨(R u126 Z3208 126),Z7020,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u76 Z500 76),(R (R Z4754 u72 72) u90 90),(R u76 Z500 76),(R u76 Z500 76)⟩,⟨Z1447,(R Z5535 u90 90),Z1447,Z1447⟩,⟨(R u49 Z2518 49),Z6543,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3353,(R (R Z7318 u24 24) u88 88),Z3353,Z3353⟩⟩,⟨⟨(R u15 Z731 15),Z5062,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5797 u102 102),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2756,(R (R (R Z6734 u24 24) u68 68) u88 88),Z2756,Z2756⟩,⟨Z3639,(R (R Z7525 u24 24) u88 88),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z43 1) 18),Z3863,(R Z7673 u108 108),(R u18 (R u1 Z43 1) 18)⟩,⟨Z1057,Z5245,Z1057,Z1057⟩,⟨Z2030,Z6075,Z2030,Z2030⟩,⟨Z3005,Z6945,Z3005,Z3005⟩⟩,⟨⟨(R u15 Z308 15),Z4358,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u18 Z1302 18),(R Z5387 u102 102),(R u18 Z1302 18),(R u18 Z1302 18)⟩,⟨Z2235,(R (R Z6371 u24 24) u88 88),Z2235,Z2235⟩,⟨(R u126 Z3225 126),(R (R Z7084 u24 24) u88 88),(R u126 Z3225 126),(R u126 Z3225 126)⟩⟩,⟨⟨(R u76 Z603 76),(R Z4786 u72 72),(R u76 Z603 76),(R u76 Z603 76)⟩,⟨Z1496,(R Z5567 u90 90),Z1496,Z1496⟩,⟨(R u49 Z2543 49),(R Z6590 u116 116),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3451,(R (R Z7401 u24 24) u88 88),Z3451,Z3451⟩⟩,⟨⟨(R u79 Z752 79),Z5086,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R Z1786 u36 36),(R Z5832 u48 48),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R Z2802 u102 102),(R Z6782 u68 68),(R Z2802 u102 102),(R Z2802 u102 102)⟩,⟨Z3680,(R (R Z7544 u24 24) u88 88),Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4002 u72 72),(R Z7715 u116 116),(R u65 Z130 65)⟩,⟨(R u18 Z1095 18),(R Z5283 u102 102),(R u18 Z1095 18),(R u18 Z1095 18)⟩,⟨Z2096,Z6135,Z2096,Z2096⟩,⟨Z3068,(R Z6966 u108 108),Z3068,Z3068⟩⟩,⟨⟨Z406,Z4482,Z406,Z406⟩,⟨Z1370,Z5415,Z1370,Z1370⟩,⟨(R u110 Z2327 110),(R (R Z6399 u24 24) u88 88),(R u110 Z2327 110),(R u110 Z2327 110)⟩,⟨(R u127 Z3255 127),(R Z7104 u116 116),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u79 Z648 79),(R (R (R Z4817 u72 72) u90 90) u102 102),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u126 Z1530 126),Z5635,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u49 Z2610 49),(R Z6635 u108 108),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3498,(R (R Z7489 u24 24) u88 88),Z3498,Z3498⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z5134 u48 48),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R (R (R u100 (R Z1870 u68 68) 100) u108 108) u116 116),(R Z5869 u48 48),(R (R (R u100 (R Z1870 u68 68) 100) u108 108) u116 116),(R (R (R u100 (R Z1870 u68 68) 100) u108 108) u116 116)⟩,⟨Z2855,(R Z6808 u68 68),Z2855,Z2855⟩,⟨Z3706,(R (R Z7566 u24 24) u88 88),Z3706,Z3706⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4166,(R Z7761 u108 108),(R u65 Z225 65)⟩,⟨(R Z1154 u24 24),(R Z5313 u90 90),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2133,Z6252,Z2133,Z2133⟩,⟨(R (R Z3123 u108 108) u116 116),(R Z6996 u108 108),(R (R Z3123 u108 108) u116 116),(R (R Z3123 u108 108) u116 116)⟩⟩,⟨⟨Z455,(R Z4610 u102 102),Z455,Z455⟩,⟨Z1401,Z5492,Z1401,Z1401⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6448,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3296 127),(R Z7155 u116 116),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u110 Z704 110),(R Z4877 u72 72),(R u110 Z704 110),(R u110 Z704 110)⟩,⟨Z1606,(R Z5722 u102 102),Z1606,Z1606⟩,⟨Z2700,(R Z6703 u116 116),Z2700,Z2700⟩,⟨Z3589,(R (R Z7506 u24 24) u88 88),Z3589,Z3589⟩⟩,⟨⟨Z951,Z5175,Z951,Z951⟩,⟨Z1923,(R Z5992 u68 68),Z1923,Z1923⟩,⟨(R u49 Z2914 49),(R Z6848 u68 68),(R u49 Z2914 49),(R u49 Z2914 49)⟩,⟨Z3741,Z7604,Z3741,Z3741⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3830,(R Z7640 u116 116),(R u65 Z28 65)⟩,⟨(R (R (R (R Z1019 u68 68) u82 82) u88 88) u116 116),Z5220,(R (R (R (R Z1019 u68 68) u82 82) u88 88) u116 116),(R (R (R (R Z1019 u68 68) u82 82) u88 88) u116 116)⟩,⟨Z2007,Z6040,Z2007,Z2007⟩,⟨Z2981,Z6888,Z2981,Z2981⟩⟩,⟨⟨Z272,Z4286,(R Z7820 u116 116),Z272⟩,⟨(R Z1285 u90 90),(R Z5354 u102 102),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2172,Z6346,Z2172,Z2172⟩,⟨(R u126 Z3212 126),(R Z7029 u108 108),(R u126 Z3212 126),(R u126 Z3212 126)⟩⟩,⟨⟨(R u15 Z525 15),(R Z4766 u72 72),(R u15 Z525 15),(R u15 Z525 15)⟩,⟨Z1465,(R Z5539 u90 90),Z1465,Z1465⟩,⟨(R u113 Z2527 113),(R Z6559 u116 116),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3378,Z7343,Z3378,Z3378⟩⟩,⟨⟨(R u15 Z739 15),(R Z5069 u48 48),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5802 u102 102),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R Z2775 u62 62),(R (R Z6743 u68 68) u108 108),(R Z2775 u62 62),(R Z2775 u62 62)⟩,⟨Z3645,(R (R Z7530 u24 24) u88 88),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3872,(R Z7685 u116 116),(R u65 Z68 65)⟩,⟨Z1072,(R Z5259 u102 102),Z1072,Z1072⟩,⟨Z2046,(R Z6091 u116 116),Z2046,Z2046⟩,⟨(R u63 Z3024 63),(R (R Z6949 u24 24) u88 88),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u79 Z341 79),(R (R Z4386 u90 90) u102 102),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u18 Z1306 18),Z5394,(R u18 Z1306 18),(R u18 Z1306 18)⟩,⟨(R Z2240 u108 108),(R (R Z6379 u24 24) u88 88),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u63 Z3237 63),(R (R Z7088 u24 24) u88 88),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R (R u76 (R Z615 u68 68) 76) u108 108),(R Z4791 u72 72),(R (R u76 (R Z615 u68 68) 76) u108 108),(R (R u76 (R Z615 u68 68) 76) u108 108)⟩,⟨Z1501,(R (R Z5577 u48 48) u90 90),Z1501,Z1501⟩,⟨(R u49 Z2547 49),Z6598,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3458,(R (R (R Z7406 u24 24) u88 88) u108 108),Z3458,Z3458⟩⟩,⟨⟨Z758,(R Z5103 u90 90),Z758,Z758⟩,⟨Z1791,(R Z5839 u48 48),Z1791,Z1791⟩,⟨(R u63 Z2814 63),(R (R (R Z6794 u24 24) u68 68) u88 88),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3686,(R (R (R Z7549 u24 24) u88 88) u116 116),Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),(R Z4022 u72 72),Z7722,(R (R Z163 u12 12) u36 36)⟩,⟨Z1112,(R Z5294 u48 48),Z1112,Z1112⟩,⟨Z2107,Z6148,Z2107,Z2107⟩,⟨Z3086,Z6974,Z3086,Z3086⟩⟩,⟨⟨(R u1 Z424 1),Z4502,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1381,(R Z5429 u90 90),Z1381,Z1381⟩,⟨Z2338,Z6411,Z2338,Z2338⟩,⟨(R u127 Z3259 127),Z7121,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 Z659 79),(R (R Z4821 u72 72) u90 90),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u126 Z1541 126),Z5656,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u113 Z2635 113),(R Z6656 u108 108),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3521,(R (R Z7493 u24 24) u88 88),Z3521,Z3521⟩⟩,⟨⟨(R u18 (R Z887 u17 17) 18),Z5145,(R u18 (R Z887 u17 17) 18),(R u18 (R Z887 u17 17) 18)⟩,⟨Z1892,(R Z5960 u68 68),Z1892,Z1892⟩,⟨(R Z2883 u24 24),(R (R Z6815 u68 68) u116 116),(R Z2883 u24 24),(R Z2883 u24 24)⟩,⟨Z3716,Z7578,Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4190,Z7775,(R u65 Z233 65)⟩,⟨Z1174,(R Z5329 u90 90),Z1174,Z1174⟩,⟨Z2138,Z6264,Z2138,Z2138⟩,⟨(R u63 Z3138 63),(R Z7004 u108 108),(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨Z476,(R Z4634 u48 48),Z476,Z476⟩,⟨Z1409,(R Z5514 u90 90),Z1409,Z1409⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6490,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3300 127),(R (R Z7164 u108 108) u116 116),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨(R u110 Z710 110),(R Z4883 u72 72),(R u110 Z710 110),(R u110 Z710 110)⟩,⟨(R Z1630 u24 24),Z5735,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u49 Z2719 49),(R Z6713 u68 68),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3613,(R (R Z7511 u24 24) u88 88),Z3613,Z3613⟩⟩,⟨⟨Z966,Z5193,Z966,Z966⟩,⟨Z1930,(R Z5999 u68 68),Z1930,Z1930⟩,⟨(R u49 Z2929 49),(R (R Z6858 u68 68) u108 108),(R u49 Z2929 49),(R u49 Z2929 49)⟩,⟨Z3767,(R Z7609 u116 116),Z3767,Z3767⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29487 ok29487)
