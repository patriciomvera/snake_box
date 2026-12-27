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
private def s28280 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 89620666875920) (lf 57349) (lf 57349)) (node (lf 1384489) (lf 9150359765465805717532) (lf 1384489) (lf 1384489)) (node (lf 100949364644900102929432590) (lf 8855392031758801862734) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16846315699) (lf 7231970434992514236436) (lf 16846315699) (lf 16846315699))) (node (node (lf 13624254603) (lf 94568939159596) (lf 13624254603) (lf 13624254603)) (node (lf 11289920815357227335731) (lf 9150449844055423057960) (lf 11289920815357227335731) (lf 11289920815357227335731)) (node (lf 16443416773) (lf 1004418175557320724) (lf 16443416773) (lf 16443416773)) (node (lf 2056381) (lf 107764756545596) (lf 2056381) (lf 2056381))) (node (node (lf 10182836931262867980292) (lf 123157785894970) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 136902151184553) (lf 8855401020266358947884) (lf 136902151184553) (lf 136902151184553)) (node (lf 1990885) (lf 108858027212870) (lf 1990885) (lf 1990885)) (node (lf 3326221) (lf 8707746009480191049784) (lf 3326221) (lf 3326221))) (node (node (lf 103914386137229) (lf 774711497837576208) (lf 103914386137229) (lf 103914386137229)) (node (lf 565315) (lf 136354475212852) (lf 565315) (lf 565315)) (node (lf 16040943787) (lf 114358605185036) (lf 16040943787) (lf 16040943787)) (lf 3293511))) (node (node (node (lf 1204363) (lf 116559171977232) (lf 1204363) (lf 1204363)) (node (lf 102815948431499) (lf 7822284264148849655836) (lf 102815948431499) (lf 102815948431499)) (node (lf 44535523155985) (lf 1117015867252473942) (lf 44535523155985) (lf 44535523155985)) (node (lf 16712114405) (lf 93469628776486) (lf 16712114405) (lf 16712114405))) (node (node (lf 95118293049483) (lf 95668450787374) (lf 95118293049483) (lf 95118293049483)) (node (lf 7852171315) (lf 8855401018067335692328) (lf 7852171315) (lf 7852171315)) (node (lf 1108007568553853078) (lf 1062942977796333610) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 1056831) (lf 134153707094086) (lf 1056831) (lf 1056831))) (node (node (lf 1237127) (lf 116559171977292) (lf 1237127) (lf 1237127)) (node (lf 102816351084699) (lf 123156979875886) (lf 102816351084699) (lf 102816351084699)) (node (lf 7315693637) (lf 134155384815704) (lf 7315693637) (lf 7315693637)) (node (lf 3490077) (lf 8707746011679214305340) (lf 3490077) (lf 3490077))) (node (node (lf 1319067) (lf 123156979630096) (lf 1319067) (lf 1319067)) (node (lf 1630279) (lf 7822284280641524072506) (lf 1630279) (lf 1630279)) (node (lf 15906726061) (lf 9002839847275296391180) (lf 15906726061) (lf 15906726061)) (lf 3227987))) (node (node (node (lf 565253) (lf 837759151358033948) (lf 565253) (lf 565253)) (node (lf 59926403964941) (lf 1008926173768138780) (lf 59926403964941) (lf 59926403964941)) (node (lf 102158438020456222074355730) (lf 114355585286152) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16577781943) (lf 7453376409769309945894) (lf 16577781943) (lf 16577781943))) (node (node (lf 11745222795) (lf 107215269134388) (lf 11745222795) (lf 11745222795)) (node (lf 65424633258023) (lf 954857684640104492) (lf 65424633258023) (lf 65424633258023)) (node (lf 138003407855819) (lf 14094426194) (lf 138003407855819) (lf 138003407855819)) (node (lf 1958111) (lf 6936804531906789441586) (lf 1958111) (lf 1958111))) (node (node (lf 1946378259) (lf 963883583041880142) (lf 1946378259) (lf 1946378259)) (node (lf 106115557187741) (lf 864793387331960884) (lf 106115557187741) (lf 106115557187741)) (node (lf 1892519) (lf 13959299080) (lf 1892519) (lf 1892519)) (node (lf 3326251) (lf 8707773037675025088580) (lf 3326251) (lf 3326251))) (node (node (lf 4362346513) (lf 1116998268757737488) (lf 4362346513) (lf 4362346513)) (node (lf 1712325) (lf 981890277923455040) (lf 1712325) (lf 1712325)) (node (lf 16040943823) (lf 8707754992490189996044) (lf 16040943823) (lf 16040943823)) (lf 3514795))) (node (node (node (lf 22541129293831) (lf 1080971123422527516) (lf 22541129293831) (lf 22541129293831)) (node (lf 25841409253391) (lf 819747494782468136) (lf 25841409253391) (lf 25841409253391)) (node (lf 64327403610195) (lf 945832893937762316) (lf 64327403610195) (lf 64327403610195)) (node (lf 2056315) (lf 107764085456946) (lf 2056315) (lf 2056315))) (node (node (lf 5570453523) (lf 927841589735833654) (lf 5570453523) (lf 5570453523)) (node (lf 35737953558581) (lf 8855301941074556616748) (lf 35737953558581) (lf 35737953558581)) (node (lf 1843423) (lf 882806688410271800) (lf 1843423) (lf 1843423)) (node (lf 17248821441) (lf 9002902918560800620594) (lf 17248821441) (lf 17248821441))) (node (node (lf 10477894764999764770828) (lf 1080981571400237142) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 1564855) (lf 119852807847988) (lf 1564855) (lf 1564855)) (node (lf 2040049) (lf 7453151215494289850380) (lf 2040049) (lf 2040049)) (node (lf 3408193) (lf 1062964968028831826) (lf 3408193) (lf 3408193))) (node (node (lf 1368103) (lf 7084306414808068325404) (lf 1368103) (lf 1368103)) (node (lf 1053962173196812426) (lf 1117005965339246668) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16175177937) (lf 93468420816916) (lf 16175177937) (lf 16175177937)) (lf 3178869)))) (node (node (node (node (lf 155655) (lf 94568939094032) (lf 155655) (lf 155655)) (node (lf 1333096278779019272) (lf 864776894657495068) (lf 1333096278779019272) (lf 1333096278779019272)) (node (lf 131405666967751) (lf 1080987069696573518) (lf 131405666967751) (lf 131405666967751)) (node (lf 66528306159701) (lf 9002857866071852417044) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 13624369291) (lf 864785697394393132) (lf 13624369291) (lf 13624369291)) (node (lf 133603213631667) (lf 981877083783921704) (lf 133603213631667) (lf 133603213631667)) (node (lf 1098995421161226388) (lf 1099000914557960212) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 2105581) (lf 129754989428796) (lf 2105581) (lf 2105581))) (node (node (lf 83418980840616371454885892) (lf 927847087293972544) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 1531963) (lf 1117015864433901612) (lf 1531963) (lf 1531963)) (node (lf 1990887) (lf 945866978798223434) (lf 1990887) (lf 1990887)) (node (lf 3490065) (lf 7748542339243313807416) (lf 3490065) (lf 3490065))) (node (node (lf 6936696433977169445004) (lf 954855485616750608) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 1614019) (lf 1008911881861595190) (lf 1614019) (lf 1614019)) (node (lf 9224444023324234301610) (lf 134149814779916) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3244363))) (node (node (node (lf 1597587) (lf 119859854393360) (lf 1597587) (lf 1597587)) (node (lf 129205167055019) (lf 954848888547278876) (lf 129205167055019) (lf 129205167055019)) (node (lf 1513254010252525584) (lf 76972189384712) (lf 1513254010252525584) (lf 1513254010252525584)) (node (lf 1117027414004498644) (lf 107763280150566) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 94567463469188) (lf 878307492130979886) (lf 94567463469188) (lf 94567463469188)) (node (lf 64325524332597) (lf 9150566937645734903848) (lf 64325524332597) (lf 64325524332597)) (node (lf 1549304248486510676) (lf 12819333180) (lf 1549304248486510676) (lf 1549304248486510676)) (node (lf 974959) (lf 129755928952906) (lf 974959) (lf 974959))) (node (node (lf 12282159239) (lf 117660831105100) (lf 12282159239) (lf 12282159239)) (node (lf 9224227823600260169882) (lf 8043735274921919152174) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 827461) (lf 882782497342062600) (lf 827461) (lf 827461)) (node (lf 3473695) (lf 8707773033276978577468) (lf 3473695) (lf 3473695))) (node (node (lf 1826977) (lf 113254932578320) (lf 1826977) (lf 1826977)) (node (lf 12027736550504384708614) (lf 954865381221695546) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 15906676909) (lf 7674692288364302270476) (lf 15906676909) (lf 15906676909)) (lf 3408215))) (node (node (node (lf 107762072780933) (lf 107212853313564) (lf 107762072780933) (lf 107762072780933)) (node (lf 59927477723149) (lf 7084324435803647606824) (lf 59927477723149) (lf 59927477723149)) (node (lf 133605361361107) (lf 6376062984) (lf 133605361361107) (lf 133605361361107)) (node (lf 66528305946681) (lf 129753781469226) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 13892968591) (lf 117660831105076) (lf 13892968591) (lf 13892968591)) (node (lf 101717107957927) (lf 1116987273641361452) (lf 101717107957927) (lf 101717107957927)) (node (lf 15101288605) (lf 1826904) (lf 15101288605) (lf 15101288605)) (node (lf 8658034801) (lf 7748461271151486107698) (lf 8658034801) (lf 8658034801))) (node (node (lf 10537361555) (lf 1080977171206242382) (lf 10537361555) (lf 10537361555)) (node (lf 12685107357) (lf 1080966172666970164) (lf 12685107357) (lf 12685107357)) (node (lf 16577781927) (lf 16375513096) (lf 16577781927) (lf 16577781927)) (node (lf 3506479) (lf 8707809066472044118084) (lf 3506479) (lf 3506479))) (node (node (lf 1581217) (lf 136347495530512) (lf 1581217) (lf 1581217)) (node (lf 99740291233317385855918146) (lf 1008919579114192960) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 16040714415) (lf 909804096448970764) (lf 16040714415) (lf 16040714415)) (lf 3506535))) (node (node (node (lf 1188972292462395396) (lf 107213658423336) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 96218744414351) (lf 123156577026088) (lf 96218744414351) (lf 96218744414351)) (node (lf 64327135158293) (lf 12819005460) (lf 64327135158293) (lf 64327135158293)) (node (lf 2056411) (lf 11946098738) (lf 2056411) (lf 2056411))) (node (node (lf 12013707411) (lf 981891933365026870) (lf 12013707411) (lf 12013707411)) (node (lf 66524816023607) (lf 963864884029259820) (lf 66524816023607) (lf 66524816023607)) (node (lf 17248821457) (lf 891820484734795844) (lf 17248821457) (lf 17248821457)) (node (lf 3260675) (lf 7748569357542543196210) (lf 3260675) (lf 3260675))) (node (node (lf 10478020867438799912972) (lf 1080983768276009050) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 11806492703664705601592) (lf 954876376337989684) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 1117024664420122792) (lf 6936723446222775697420) (lf 1117024664420122792) (lf 1117024664420122792)) (lf 3522881)) (node (node (lf 56628540203047) (lf 9150341751067296202780) (lf 56628540203047) (lf 56628540203047)) (node (lf 44535388921869) (lf 1080980466318344268) (lf 44535388921869) (lf 44535388921869)) (node (lf 1990771) (lf 107762072190996) (lf 1990771) (lf 1990771)) (lf 3424633)))) (node (node (node (node (lf 1138821) (lf 100066497314832) (lf 1138821) (lf 1138821)) (node (lf 32438747504683) (lf 1080949679992504348) (lf 32438747504683) (lf 32438747504683)) (node (lf 131405532684431) (lf 1008926177526235220) (lf 131405532684431) (lf 131405532684431)) (node (lf 13724918087124272316500) (lf 8707745989688981749780) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 15944059559947) (lf 927848737165393964) (lf 15944059559947) (lf 15944059559947)) (node (lf 1089971177395601554) (lf 7822347321140702724136) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 103367511432038939215052822) (lf 882796792805621798) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16443613373) (lf 114362363281476) (lf 16443613373) (lf 16443613373))) (node (node (lf 10537312389) (lf 981890282822516800) (lf 10537312389) (lf 10537312389)) (node (lf 94902964506261946789871642) (lf 123156979679278) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 1925315) (lf 945870277333106768) (lf 1925315) (lf 1925315)) (node (lf 3178773) (lf 945857082723811384) (lf 3178773) (lf 3178773))) (node (node (lf 778273) (lf 94561490010128) (lf 778273) (lf 778273)) (node (lf 1613893) (lf 1080963973643862070) (lf 1613893) (lf 1613893)) (node (lf 62129722466349) (lf 7748434228663000907788) (lf 62129722466349) (lf 62129722466349)) (lf 3490125))) (node (node (node (lf 1409359877) (lf 136350381572112) (lf 1409359877) (lf 1409359877)) (node (lf 8633913990596238000266) (lf 1116978477548535836) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 16175079633) (lf 778248) (lf 16175079633) (lf 16175079633)) (node (lf 7986667575) (lf 11140792358) (lf 7986667575) (lf 7986667575))) (node (node (lf 1171471) (lf 123156980588590) (lf 1171471) (lf 1171471)) (node (lf 4094074901) (lf 783720896652492844) (lf 4094074901) (lf 4094074901)) (node (lf 12765570287405265141786) (lf 13154115652) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 2105595) (lf 129756331606096) (lf 2105595) (lf 2105595))) (node (node (lf 12416458901) (lf 15033983052) (lf 12416458901) (lf 12416458901)) (node (lf 35738222026781) (lf 1008923975952810030) (lf 35738222026781) (lf 35738222026781)) (node (lf 16443613413) (lf 945837291111350280) (lf 16443613413) (lf 16443613413)) (node (lf 3195173) (lf 9002956967253887303740) (lf 3195173) (lf 3195173))) (node (node (lf 1564823) (lf 136347495333904) (lf 1564823) (lf 1564823)) (node (lf 13893165191) (lf 7822347331036307374138) (lf 13893165191) (lf 13893165191)) (node (lf 7584211047) (lf 7305793435686459179020) (lf 7584211047) (lf 7584211047)) (lf 3211609))) (node (node (node (lf 4764803079) (lf 954870333855924252) (lf 4764803079) (lf 4764803079)) (node (lf 130304812884109) (lf 1008900885805629480) (lf 130304812884109) (lf 130304812884109)) (node (lf 133605361344659) (lf 666609717040283660) (lf 133605361344659) (lf 133605361344659)) (node (lf 13872528070710259286072) (lf 7748461266753439596586) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 44531361882121) (lf 15033983028) (lf 44531361882121) (lf 44531361882121)) (node (lf 135802102669479) (lf 8855256905078282829868) (lf 135802102669479) (lf 135802102669479)) (node (lf 15101239453) (lf 16375513183) (lf 15101239453) (lf 15101239453)) (node (lf 2105585) (lf 7453331380370105925682) (lf 2105585) (lf 2105585))) (node (node (lf 12550627475) (lf 123159530725460) (lf 12550627475) (lf 12550627475)) (node (lf 12684992669) (lf 954868679756480564) (lf 12684992669) (lf 12684992669)) (node (lf 16175128745) (lf 945863679390810120) (lf 16175128745) (lf 16175128745)) (node (lf 3506487) (lf 9003074065242245660740) (lf 3506487) (lf 3506487))) (node (node (lf 1400995) (lf 123159530078224) (lf 1400995) (lf 1400995)) (node (lf 99740291233317385788735498) (lf 1008923977160769600) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1657386792662171728) (lf 8707800028486463782924) (lf 1657386792662171728) (lf 1657386792662171728)) (lf 3342701))) (node (node (node (lf 1006739467) (lf 92369916100648) (lf 1006739467) (lf 1006739467)) (node (lf 855780147877691534) (lf 9150404808059149271080) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 64327135043605) (lf 828743701672427540) (lf 64327135043605) (lf 64327135043605)) (node (lf 16846250203) (lf 107764488110136) (lf 16846250203) (lf 16846250203))) (node (node (lf 12013756563) (lf 1116992774085738550) (lf 12013756563) (lf 12013756563)) (node (lf 66524279119913) (lf 1116987273641558060) (lf 66524279119913) (lf 66524279119913)) (node (lf 876645) (lf 1004418178778546244) (lf 876645) (lf 876645)) (node (lf 3178761) (lf 1098976173398622258) (lf 3178761) (lf 3178761))) (node (node (lf 10537361549) (lf 136354475827320) (lf 10537361549) (lf 10537361549)) (node (lf 106115557171361) (lf 963886874261880884) (lf 106115557171361) (lf 106115557171361)) (node (lf 7315742795) (lf 7674611223571009454092) (lf 7315742795) (lf 7315742795)) (lf 3227973)) (node (node (lf 100616656707719) (lf 7084324429206577840156) (lf 100616656707719) (lf 100616656707719)) (node (lf 59928820162629) (lf 1080981565829988428) (lf 59928820162629) (lf 59928820162629)) (node (lf 7718199347) (lf 129752305074196) (lf 7718199347) (lf 7718199347)) (lf 3539321)))) (node (node (node (node (lf 1138823) (lf 10939367440) (lf 1138823) (lf 1138823)) (node (lf 10994736881380184383498) (lf 837755297698627612) (lf 10994736881380184383498) (lf 10994736881380184383498)) (node (lf 8781650092566125265038) (lf 9150666041026793046100) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 13724918087123332661300) (lf 945837291514511380) (lf 13724918087123332661300) (lf 13724918087123332661300))) (node (node (lf 42334217707533) (lf 981891932693938220) (lf 42334217707533) (lf 42334217707533)) (node (lf 31339638579221) (lf 1008922876038512680) (lf 31339638579221) (lf 31339638579221)) (node (lf 135804116066455) (lf 882798991828877354) (lf 135804116066455) (lf 135804116066455)) (node (lf 1056891) (lf 134153572876356) (lf 1056891) (lf 1056891))) (node (node (lf 1237015) (lf 1080969474624847936) (lf 1237015) (lf 1237015)) (node (lf 103916399648923) (lf 864786791067549742) (lf 103916399648923) (lf 103916399648923)) (node (lf 1597603) (lf 1062964968028889170) (lf 1597603) (lf 1597603)) (node (lf 3375389) (lf 7305793462074738245692) (lf 3375389) (lf 3375389))) (node (node (lf 188431) (lf 123156845395984) (lf 188431) (lf 188431)) (node (lf 11953940565910645915652) (lf 1008923976489680950) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 13429720636300764741676) (lf 7453313345080875483148) (lf 13429720636300764741676) (lf 13429720636300764741676)) (lf 3539279))) (node (node (node (lf 106501) (lf 783715955829489692) (lf 106501) (lf 106501)) (node (lf 3020251149) (lf 1008922875233206300) (lf 3020251149) (lf 3020251149)) (node (lf 63227757764691) (lf 107758515421192) (lf 63227757764691) (lf 63227757764691)) (node (lf 16712130743) (lf 7231952430489609371686) (lf 16712130743) (lf 16712130743))) (node (node (lf 5301739535) (lf 1116988376039227438) (lf 5301739535) (lf 5301739535)) (node (lf 93091568025198314593337364) (lf 837764092583641132) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 16846119123) (lf 13556768842) (lf 16846119123) (lf 16846119123)) (node (lf 2056439) (lf 134154512400466) (lf 2056439) (lf 2056439))) (node (node (lf 12349259924) (lf 136352529055820) (lf 12349259924) (lf 12349259924)) (node (lf 35738221977645) (lf 864791188308672564) (lf 35738221977645) (lf 35738221977645)) (node (lf 13208400242012120989734) (lf 11945787400) (lf 13208400242012120989734) (lf 13208400242012120989734)) (node (lf 3326245) (lf 9002902928456405270596) (lf 3326245) (lf 3326245))) (node (node (lf 8191210140627507527822) (lf 954865381221548048) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 8486466157489704943750) (lf 1008926175781404730) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16175194347) (lf 882782498684698636) (lf 16175194347) (lf 16175194347)) (lf 3391835))) (node (node (node (lf 11208417415) (lf 981891931620196380) (lf 11208417415) (lf 11208417415)) (node (lf 1062952877763674252) (lf 783718699239850024) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 8929206032956583854226) (lf 882782499154460684) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 17249018101) (lf 8707800044979138199594) (lf 17249018101) (lf 17249018101))) (node (node (lf 10035389081661512712200) (lf 878304194132918326) (lf 10035389081661512712200) (lf 10035389081661512712200)) (node (lf 9076653869361651925142) (lf 7822257251347178405932) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1826911) (lf 882803389875388466) (lf 1826911) (lf 1826911)) (node (lf 17249018081) (lf 7305793456577180106802) (lf 17249018081) (lf 17249018081))) (node (node (lf 8043618171440365453450) (lf 981902379597906006) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 516151) (lf 1116998268757737524) (lf 516151) (lf 516151)) (node (lf 1974501) (lf 1098993765584617480) (lf 1974501) (lf 1974501)) (node (lf 3440955) (lf 8707809069770579001418) (lf 3440955) (lf 3440955))) (node (node (lf 1315106070263595048) (lf 123159932780560) (lf 1315106070263595048) (lf 1315106070263595048)) (node (lf 129207314768011) (lf 963883575726948428) (lf 129207314768011) (lf 129207314768011)) (node (lf 16175194349) (lf 1062926485121859596) (lf 16175194349) (lf 16175194349)) (lf 3457393))) (node (node (node (lf 80396297311661228071944203) (lf 1080956280485314600) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 8781505959233624260750) (lf 7822284270745919422504) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 14295916693) (lf 891794096455729172) (lf 14295916693) (lf 14295916693)) (node (lf 2056437) (lf 115461069619256) (lf 2056437) (lf 2056437))) (node (node (lf 1220629) (lf 927843788759089210) (lf 1220629) (lf 1220629)) (node (lf 136902151184567) (lf 1008922876306948140) (lf 136902151184567) (lf 136902151184567)) (node (lf 942187) (lf 1098986074036666436) (lf 942187) (lf 942187)) (node (lf 3440907) (lf 7453367412465659838520) (lf 3440907) (lf 3440907))) (node (node (lf 10805813397) (lf 85767007469584) (lf 10805813397) (lf 10805813397)) (node (lf 9445602264933595545760) (lf 123159664312372) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 16846266603) (lf 103363488743436) (lf 16846266603) (lf 16846266603)) (lf 3162439)) (node (node (lf 8486322024707362447522) (lf 7895981168451274506268) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 12248998395249496195084) (lf 131956428636236) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 16443662515) (lf 7305712375291212873748) (lf 16443662515) (lf 16443662515)) (lf 3359103))))) (node (node (node (node (node (lf 90117) (lf 107212852920336) (lf 90117) (lf 90117)) (node (lf 3825541159) (lf 7822203199355556839452) (lf 3825541159) (lf 3825541159)) (node (lf 114912858300615) (lf 8043744299713359953998) (lf 114912858300615) (lf 114912858300615)) (node (lf 16309182643) (lf 7674692292762348781588) (lf 16309182643) (lf 16309182643))) (node (node (lf 11476787339) (lf 107213926858796) (lf 11476787339) (lf 11476787339)) (node (lf 11289920813158069854226) (lf 927833887450169384) (lf 11289920813158069854226) (lf 11289920813158069854226)) (node (lf 14295802005) (lf 81370236518420) (lf 14295802005) (lf 14295802005)) (node (lf 17248985325) (lf 111063291478076) (lf 17248985325) (lf 17248985325))) (node (node (lf 10182981046450943836164) (lf 123158390063162) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 16711688377) (lf 1008926174841880620) (lf 16711688377) (lf 16711688377)) (node (lf 1876163) (lf 122608834773062) (lf 1876163) (lf 1876163)) (node (lf 3375377) (lf 9002893914660080746552) (lf 3375377) (lf 3375377))) (node (node (lf 10537312397) (lf 92362466721808) (lf 10537312397) (lf 10537312397)) (node (lf 581699) (lf 1117024657037197364) (lf 581699) (lf 581699)) (node (lf 16846250187) (lf 115458116829196) (lf 16846250187) (lf 16846250187)) (lf 3342663))) (node (node (node (lf 1335435) (lf 116561319460880) (lf 1335435) (lf 1335435)) (node (lf 129205167038635) (lf 1008911880116764700) (lf 129205167038635) (lf 129205167038635)) (node (lf 62127843434513) (lf 1080987070501879898) (lf 62127843434513) (lf 62127843434513)) (node (lf 16712114389) (lf 97867675353126) (lf 16712114389) (lf 16712114389))) (node (node (lf 95118293049477) (lf 819750800632234030) (lf 95118293049477) (lf 95118293049477)) (node (lf 64324987412501) (lf 9150548923247225389096) (lf 64324987412501) (lf 64324987412501)) (node (lf 9076798001593970114710) (lf 12819251250) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1007735) (lf 114362765934666) (lf 1007735) (lf 1007735))) (node (node (lf 1499287) (lf 116553870311491) (lf 1499287) (lf 1499287)) (node (lf 9224227824150620029098) (lf 1080959575597350958) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 893029) (lf 666609712007053320) (lf 893029) (lf 893029)) (node (lf 3359007) (lf 9002893916859104002108) (lf 3359007) (lf 3359007))) (node (node (lf 1319063) (lf 100059182432272) (lf 1319063) (lf 1319063)) (node (lf 12027736550504854511682) (lf 1008911882130030650) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 16175177957) (lf 7231970430594467725324) (lf 16175177957) (lf 16175177957)) (lf 3277139))) (node (node (node (lf 10000375941) (lf 864780749122306076) (lf 10000375941) (lf 10000375941)) (node (lf 4094009357) (lf 6420241649148895789096) (lf 4094009357) (lf 4094009357)) (node (lf 120410953392339) (lf 115461539381256) (lf 120410953392339) (lf 120410953392339)) (node (lf 16577650871) (lf 101166478721066) (lf 16577650871) (lf 16577650871))) (node (node (lf 13892706443) (lf 10939367476) (lf 13892706443) (lf 13892706443)) (node (lf 93696104730989123407855654) (lf 981879282806980652) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 120410684874907) (lf 14966997074) (lf 120410684874907) (lf 120410684874907)) (node (lf 1958079) (lf 7231952437086679138354) (lf 1958079) (lf 1958079))) (node (node (lf 3959660571) (lf 981897981551394894) (lf 3959660571) (lf 3959660571)) (node (lf 12953559227) (lf 102259682132020) (lf 12953559227) (lf 12953559227)) (node (lf 16040911047) (lf 14093533192) (lf 16040911047) (lf 16040911047)) (node (lf 3359023) (lf 9002920942854914785348) (lf 3359023) (lf 3359023))) (node (node (lf 1319069) (lf 116553870311440) (lf 1319069) (lf 1319069)) (node (lf 13960265924) (lf 123158187835456) (lf 13960265924) (lf 13960265924)) (node (lf 16040943791) (lf 9002902897670079692812) (lf 16040943791) (lf 16040943791)) (lf 3162467))) (node (node (node (lf 22541129293829) (lf 1116999920441557020) (lf 22541129293829) (lf 22541129293829)) (node (lf 61026049810471) (lf 864783491727261736) (lf 61026049810471) (lf 61026049810471)) (node (lf 48933972369429) (lf 76972190007308) (lf 48933972369429) (lf 48933972369429)) (node (lf 8255135803) (lf 108863597101106) (lf 8255135803) (lf 8255135803))) (node (node (lf 82814444134824463330082835) (lf 927848737836482614) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 31339772813353) (lf 9150449846254446313516) (lf 31339772813353) (lf 31339772813353)) (node (lf 1827035) (lf 1098983324787834936) (lf 1827035) (lf 1827035)) (node (lf 3162371) (lf 7674755359649806499890) (lf 3162371) (lf 3162371))) (node (node (lf 10478020867438799962132) (lf 1117010368419266646) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 1564847) (lf 15033008180) (lf 1564847) (lf 1564847)) (node (lf 16712081577) (lf 666609716570521612) (lf 16712081577) (lf 16712081577)) (node (lf 3440961) (lf 9003074072938827055186) (lf 3440961) (lf 3440961))) (node (node (lf 30239724216359) (lf 756690504405811228) (lf 30239724216359) (lf 30239724216359)) (node (lf 8634058124478159274122) (lf 963886874261880908) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 141303419347153) (lf 97866467393556) (lf 141303419347153) (lf 141303419347153)) (lf 3277173)))) (node (node (node (node (lf 155659) (lf 107213926793232) (lf 155659) (lf 155659)) (node (lf 12416524455) (lf 85767007666204) (lf 12416524455) (lf 12416524455)) (node (lf 131405666967695) (lf 1117015866715603022) (lf 131405666967695) (lf 131405666967695)) (node (lf 66528306159669) (lf 7453367392674450538516) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 13624500363) (lf 94568939356204) (lf 13624500363) (lf 13624500363)) (node (lf 133603213598867) (lf 123156577222696) (lf 133603213598867) (lf 133603213598867)) (node (lf 1761367) (lf 12819152934) (lf 1761367) (lf 1761367)) (node (lf 17248919741) (lf 134153036005436) (lf 17248919741) (lf 17248919741))) (node (node (lf 10182981059645553156100) (lf 927848738507571264) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 33539064487979) (lf 9150666019036560490540) (lf 33539064487979) (lf 33539064487979)) (node (lf 1892547) (lf 111057050468426) (lf 1892547) (lf 1892547)) (node (lf 3522833) (lf 8707773031077955321912) (lf 3522833) (lf 3522833))) (node (node (lf 270363) (lf 123156576927760) (lf 270363) (lf 270363)) (node (lf 1630403) (lf 9150449851752004452406) (lf 1630403) (lf 1630403)) (node (lf 1941613) (lf 6789203536828359393292) (lf 1941613) (lf 1941613)) (lf 3293515))) (node (node (node (lf 7158066364012550996100) (lf 15033720848) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 6862972516324592599178) (lf 963856087936237596) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 15101206735) (lf 81370235961352) (lf 15101206735) (lf 15101206735)) (node (lf 2023543) (lf 108862791794726) (lf 2023543) (lf 2023543))) (node (node (lf 94568470126730) (lf 95668450983982) (lf 94568470126730) (lf 94568470126730)) (node (lf 3825639445) (lf 1080987067146436648) (lf 3825639445) (lf 3825639445)) (node (lf 189124053770324) (lf 12617244732) (lf 189124053770324) (lf 189124053770324)) (node (lf 974943) (lf 134153975529546) (lf 974943) (lf 974943))) (node (node (lf 14429642887) (lf 119857706909772) (lf 14429642887) (lf 14429642887)) (node (lf 1548349) (lf 1008922876441165870) (lf 1548349) (lf 1548349)) (node (lf 1941733) (lf 9932275720) (lf 1941733) (lf 1941733)) (node (lf 3490079) (lf 9002920938456868274236) (lf 3490079) (lf 3490079))) (node (node (lf 1269911) (lf 116553870114832) (lf 1269911) (lf 1269911)) (node (lf 98531217821735768159698950) (lf 981886979388571706) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1080994218402152620) (lf 7748479264659274694668) (lf 1080994218402152620) (lf 1080994218402152620)) (lf 3424599))) (node (node (node (lf 1105927) (lf 927831143905607708) (lf 1105927) (lf 1105927)) (node (lf 103915460059277) (lf 774711499985092648) (lf 103915460059277) (lf 103915460059277)) (node (lf 120410819158163) (lf 14965997576) (lf 120410819158163) (lf 120410819158163)) (node (lf 13872528070710259515448) (lf 134151828045866) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 927837190347636870) (lf 119859854393396) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 101717107957911) (lf 7084369473998944649260) (lf 101717107957911) (lf 101717107957911)) (node (lf 1794261) (lf 15839256684) (lf 1794261) (lf 1794261)) (node (lf 8658034753) (lf 8707691962986127622194) (lf 8658034753) (lf 8658034753))) (node (node (lf 10537361547) (lf 1080977173353726030) (lf 10537361547) (lf 10537361547)) (node (lf 106115557073053) (lf 1116994970222805044) (lf 106115557073053) (lf 106115557073053)) (node (lf 15503777959) (lf 945853783786012680) (lf 15503777959) (lf 15503777959)) (node (lf 3162419) (lf 9002956971651933814852) (lf 3162419) (lf 3162419))) (node (node (lf 1843361) (lf 963883575726948368) (lf 1843361) (lf 1843361)) (node (lf 99739700883462732043010058) (lf 1008922877649125440) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 8855513644349823500462) (lf 8707773006888699510796) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3539303))) (node (node (node (lf 1188972292932182022) (lf 819747502097350696) (lf 1188972292932182022) (lf 1188972292932182022)) (node (lf 131403384971431) (lf 1080956277062271016) (lf 131403384971431) (lf 131403384971431)) (node (lf 64327403610181) (lf 9932890132) (lf 64327403610181) (lf 64327403610181)) (node (lf 2056379) (lf 129754318340146) (lf 2056379) (lf 2056379))) (node (node (lf 14161191059) (lf 123157517459510) (lf 14161191059) (lf 14161191059)) (node (lf 66524279136297) (lf 981879282807177260) (lf 66524279136297) (lf 66524279136297)) (node (lf 15101206689) (lf 909834883244310596) (lf 15101206689) (lf 15101206689)) (node (lf 3285391) (lf 936846584934170674) (lf 3285391) (lf 3285391))) (node (node (lf 86322065875085) (lf 1080983770423492698) (lf 86322065875085) (lf 86322065875085)) (node (lf 96718788228421268288241696) (lf 123159127375924) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1925227) (lf 93467883945996) (lf 1925227) (lf 1925227)) (lf 3547567)) (node (node (lf 100617059377319) (lf 774704901304713244) (lf 100617059377319) (lf 100617059377319)) (node (lf 59928551710789) (lf 1117009263874179148) (lf 59928551710789) (lf 59928551710789)) (node (lf 8255348851) (lf 111060607123476) (lf 8255348851) (lf 8255348851)) (lf 3449251)))) (node (node (node (node (lf 1204357) (lf 102265520603152) (lf 1204357) (lf 1204357)) (node (lf 32438747488267) (lf 1116978477548339228) (lf 32438747488267) (lf 32438747488267)) (node (lf 8781650092566125297862) (lf 8855419056655101018196) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 13724918087124272316468) (lf 9002893894868871446548) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 42332338626571) (lf 954857689941966892) (lf 42332338626571) (lf 42332338626571)) (node (lf 1089973376418857106) (lf 1008919577503580200) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 103367511432038389123694614) (lf 122606687289382) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 2007229) (lf 115461874925636) (lf 2007229) (lf 2007229))) (node (node (lf 14295474325) (lf 981891934036115520) (lf 14295474325) (lf 14295474325)) (node (lf 94905178124558541550665754) (lf 1116988373152989230) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1925283) (lf 114355585351760) (lf 1925283) (lf 1925283)) (node (lf 3277077) (lf 9002956965054864048184) (lf 3277077) (lf 3277077))) (node (node (lf 221207) (lf 864785690750451728) (lf 221207) (lf 221207)) (node (lf 11953940565911115702338) (lf 1116992771199696950) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 13429734148749317144620) (lf 9002812825677532119052) (lf 13429734148749317144620) (lf 13429734148749317144620)) (lf 3359055))) (node (node (node (lf 73733) (lf 878294296783290396) (lf 73733) (lf 73733)) (node (lf 8633913991695749628042) (lf 7896134290838605381660) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 131956429430990) (lf 1826824) (lf 131956429430990) (lf 131956429430990)) (node (lf 16712130803) (lf 129753513033766) (lf 16712130803) (lf 16712130803))) (node (node (lf 1140973579) (lf 123156979802158) (lf 1140973579) (lf 1140973579)) (node (lf 7852236853) (lf 7822203208151649861676) (lf 7852236853) (lf 7852236853)) (node (lf 12765696389844703002650) (lf 14966882372) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 2105591) (lf 134154378182736) (lf 2105591) (lf 2105591))) (node (node (lf 101165808402580) (lf 131952334995532) (lf 101165808402580) (lf 101165808402580)) (node (lf 33539064504365) (lf 1008926174976098350) (lf 33539064504365) (lf 33539064504365)) (node (lf 15906676933) (lf 81369766199304) (lf 15906676933) (lf 15906676933)) (node (lf 3227941) (lf 1098981670956761148) (lf 3227941) (lf 3227941))) (node (node (lf 1826967) (lf 864791188308672528) (lf 1826967) (lf 1826967)) (node (lf 15503909063) (lf 8855392020763685584954) (lf 15503909063) (lf 15503909063)) (node (lf 7584211023) (lf 7453367388276404027404) (lf 7584211023) (lf 7584211023)) (lf 3277145))) (node (node (node (lf 4765048839) (lf 963859940924637212) (lf 4765048839) (lf 4765048839)) (node (lf 103365704237196) (lf 8855211866882985787432) (lf 103365704237196) (lf 103365704237196)) (node (lf 8929206034056162730178) (lf 12818939916) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 13872528070710125068344) (lf 7674692304856976687146) (lf 13872528070710125068344) (lf 13872528070710125068344))) (node (node (lf 10035389073414974177288) (lf 131952334995508) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 135801968418983) (lf 9150404810258172526636) (lf 135801968418983) (lf 135801968418983)) (node (lf 1843357) (lf 16376389748) (lf 1843357) (lf 1843357)) (node (lf 2105569) (lf 7674692309255023198258) (lf 2105569) (lf 2105569))) (node (node (lf 14698111123) (lf 123159530987604) (lf 14698111123) (lf 14698111123)) (node (lf 864795044787617948) (lf 981890277923356724) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 2040039) (lf 107758045659144) (lf 2040039) (lf 2040039)) (node (lf 3522871) (lf 8707773038774536716358) (lf 3522871) (lf 3522871))) (node (node (lf 1466531) (lf 1080980466318344208) (lf 1466531) (lf 1466531)) (node (lf 129207314800843) (lf 1080987068757049408) (lf 129207314800843) (lf 129207314800843)) (node (lf 13577380161132323242064) (lf 945832893468000268) (lf 13577380161132323242064) (lf 13577380161132323242064)) (lf 3285391))) (node (node (node (lf 2885787659) (lf 927848736896958504) (lf 2885787659) (lf 2885787659)) (node (lf 1071961176664260774) (lf 9150422822457658785832) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 12544308436063486623764) (lf 846758100181942292) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 16846250171) (lf 108863999754296) (lf 16846250171) (lf 16846250171))) (node (node (lf 14161240211) (lf 1116999922186387510) (lf 14161240211) (lf 14161240211)) (node (lf 66524816023593) (lf 1008919577772015660) (lf 66524816023593) (lf 66524816023593)) (node (lf 942181) (lf 107758515585092) (lf 942181) (lf 942181)) (node (lf 3211529) (lf 7674692312553558081592) (lf 3211529) (lf 3211529))) (node (node (lf 12684861595) (lf 1117024659922944112) (lf 12684861595) (lf 12684861595)) (node (lf 141300197728441) (lf 981901273039798324) (lf 141300197728441) (lf 141300197728441)) (node (lf 7315742763) (lf 7748398199865981878284) (lf 7315742763) (lf 7315742763)) (lf 3260741)) (node (node (lf 100617059360903) (lf 774704902915325980) (lf 100617059360903) (lf 100617059360903)) (node (lf 44535388872717) (lf 1117010363385823308) (lf 44535388872717) (lf 44535388872717)) (node (lf 16577896691) (lf 134150351650836) (lf 16577896691) (lf 16577896691)) (lf 3187075)))) (node (node (node (node (lf 1204359) (lf 13086851088) (lf 1204359) (lf 1204359)) (node (lf 102816082665643) (lf 1008908581581832220) (lf 102816082665643) (lf 102816082665643)) (node (lf 8781650092016033906830) (lf 1008926177660452950) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16712114419) (lf 8707809040083765051412) (lf 16712114419) (lf 16712114419))) (node (node (lf 42334217805837) (lf 123156846370860) (lf 42334217805837) (lf 42334217805837)) (node (lf 4094074931) (lf 8855392010868080934952) (lf 4094074931) (lf 4094074931)) (node (lf 1108007568553951430) (lf 909820589593149482) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 1056887) (lf 114362497499206) (lf 1056887) (lf 1056887))) (node (node (lf 3691175955) (lf 1080971125838446656) (lf 3691175955) (lf 3691175955)) (node (lf 138001394393267) (lf 7822284274044454305838) (lf 138001394393267) (lf 138001394393267)) (node (lf 8929278100447367282850) (lf 1098993770618060882) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3391773) (lf 7453367414664683094076) (lf 3391773) (lf 3391773))) (node (node (lf 778263) (lf 1080958476085461008) (lf 778263) (lf 778263)) (node (lf 97926681115943859833552900) (lf 1008926175512969270) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 13429734148748914294828) (lf 7674674273965792755724) (lf 13429734148748914294828) (lf 13429734148748914294828)) (lf 3211601))) (node (node (node (lf 4630618117) (lf 89620667072540) (lf 4630618117) (lf 4630618117)) (node (lf 7315234859) (lf 8855392004271011168284) (lf 7315234859) (lf 7315234859)) (node (lf 102158438020456222141603906) (lf 122608700391432) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16577880279) (lf 7231970444888118886438) (lf 16577880279) (lf 16577880279))) (node (node (lf 5301723147) (lf 1116999921649516590) (lf 5301723147) (lf 5301723147)) (node (lf 1499191) (lf 864785690750517292) (lf 1499191) (lf 1499191)) (node (lf 14698569883) (lf 13960208464) (lf 14698569883) (lf 14698569883)) (node (lf 2056431) (lf 15838576728) (lf 2056431) (lf 2056431))) (node (node (lf 12349341846) (lf 954876381639639118) (lf 12349341846) (lf 12349341846)) (node (lf 35738221977629) (lf 100060658843700) (lf 35738221977629) (lf 35738221977629)) (node (lf 1958119) (lf 12348489736) (lf 1958119) (lf 1958119)) (node (lf 3424553) (lf 7674755369545411149892) (lf 3424553) (lf 3424553))) (node (node (lf 1318945) (lf 105558217064464) (lf 1318945) (lf 1318945)) (node (lf 14027382981) (lf 927847081589702720) (lf 14027382981) (lf 14027382981)) (node (lf 16175194343) (lf 8707745985290935238668) (lf 16175194343) (lf 16175194343)) (lf 3490139))) (node (node (node (lf 13355901063) (lf 123156242333724) (lf 13355901063) (lf 13355901063)) (node (lf 1062952877763674252) (lf 7822203205952626606120) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 8929206034056095482002) (lf 909804095509356556) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16712114361) (lf 9002956957358282653738) (lf 16712114361) (lf 16712114361))) (node (node (lf 1204243) (lf 864791194952532022) (lf 1204243) (lf 1204243)) (node (lf 9076653869361651826838) (lf 864785691555921964) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 778331) (lf 97862910935090) (lf 778331) (lf 778331)) (node (lf 17249018049) (lf 7748515314347014651954) (lf 17249018049) (lf 17249018049))) (node (node (lf 1286173) (lf 123159664943190) (lf 1286173) (lf 1286173)) (node (lf 516143) (lf 113254932774964) (lf 516143) (lf 516143)) (node (lf 16175112361) (lf 134148203937800) (lf 16175112361) (lf 16175112361)) (node (lf 3506491) (lf 9002956974950468698186) (lf 3506491) (lf 3506491))) (node (node (lf 1315106069726691332) (lf 131956428636176) (lf 1315106069726691332) (lf 1315106069726691332)) (node (lf 1053962173398212802) (lf 981897974504865868) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 132507192107217) (lf 1098955282677694476) (lf 132507192107217) (lf 132507192107217)) (lf 3482023))) (node (node (node (lf 9597722763) (lf 1080971124227833896) (lf 9597722763) (lf 9597722763)) (node (lf 1466419) (lf 8043645199630836695080) (lf 1466419) (lf 1466419)) (node (lf 134704470319301) (lf 909808494965243924) (lf 134704470319301) (lf 134704470319301)) (node (lf 16846332093) (lf 12348751928) (lf 16846332093) (lf 16846332093))) (node (node (lf 29139004465171) (lf 963872585778118714) (lf 29139004465171) (lf 29139004465171)) (node (lf 12416639145) (lf 8855392013067104190508) (lf 12416639145) (lf 12416639145)) (node (lf 13060808272824844976194) (lf 1099000917779185732) (lf 13060808272824844976194) (lf 13060808272824844976194)) (node (lf 3178765) (lf 7674728341350577111096) (lf 3178765) (lf 3178765))) (node (node (lf 103914654638221) (lf 954848888546885648) (lf 103914654638221) (lf 103914654638221)) (node (lf 1153027620231151776) (lf 123159932780596) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 15906726091) (lf 107761535320076) (lf 15906726091) (lf 15906726091)) (lf 3211591)) (node (node (lf 8486285992611741450374) (lf 8043555121041219354652) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1695823) (lf 136354475212876) (lf 1695823) (lf 1695823)) (node (lf 16577880275) (lf 7674647256766074994708) (lf 16577880275) (lf 16577880275)) (lf 3383707))))) (node (node (node (node (node (lf 155653) (lf 92369915805712) (lf 155653) (lf 155653)) (node (lf 2751782921) (lf 1008901984511967260) (lf 2751782921) (lf 2751782921)) (node (lf 131405666967755) (lf 1008923978100293710) (lf 131405666967755) (lf 131405666967755)) (node (lf 9224480056519836713138) (lf 7748479269057321205780) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 13624270987) (lf 819749701120606252) (lf 13624270987) (lf 13624270987)) (node (lf 11289920815357093109778) (lf 954855485617045544) (lf 11289920815357093109778) (lf 11289920815357093109778)) (node (lf 16443416725) (lf 122605479329812) (lf 16443416725) (lf 16443416725)) (node (lf 2105589) (lf 114361826410556) (lf 2105589) (lf 2105589))) (node (node (lf 10182981059645553156114) (lf 1080966176089964602) (lf 10182981059645553156114) (lf 10182981059645553156114)) (node (lf 16711622825) (lf 8855419034664868462636) (lf 16711622825) (lf 16711622825)) (node (lf 1876131) (lf 1062958370959122502) (lf 1876131) (lf 1876131)) (node (lf 3408145) (lf 7453376419664914595896) (lf 3408145) (lf 3408145))) (node (node (lf 12684861589) (lf 864783491727163408) (lf 12684861589) (lf 12684861589)) (node (lf 614467) (lf 864791189114060854) (lf 614467) (lf 614467)) (node (lf 16846250155) (lf 9395961868) (lf 16846250155) (lf 16846250155)) (lf 3162443))) (node (node (node (lf 1597579) (lf 117660831105040) (lf 1597579) (lf 1597579)) (node (lf 129204227498123) (lf 8855301932278463594524) (lf 129204227498123) (lf 129204227498123)) (node (lf 62127843418129) (lf 1117015867520909402) (lf 62127843418129) (lf 62127843418129)) (node (lf 136905641205973) (lf 101166210285606) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 774704907278172292) (lf 837765199141748782) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 4094107701) (lf 1008926174573445160) (lf 4094107701) (lf 4094107701)) (node (lf 66526426882133) (lf 14966734898) (lf 66526426882133) (lf 66526426882133)) (node (lf 1007727) (lf 115462277578826) (lf 1007727) (lf 1007727))) (node (node (lf 1761431) (lf 116561319460940) (lf 1761431) (lf 1761431)) (node (lf 9224227824150620029082) (lf 7822347324439237607470) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 7852564549) (lf 9395339272) (lf 7852564549) (lf 7852564549)) (node (lf 3408159) (lf 7453376421863937851452) (lf 3408159) (lf 3408159))) (node (node (lf 1319055) (lf 105557411659792) (lf 1319055) (lf 1319055)) (node (lf 12027664488512300269574) (lf 8855301948771138011194) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 132507057823917) (lf 7305757406889440149516) (lf 132507057823917) (lf 132507057823917)) (lf 3342675))) (node (node (node (lf 13221601413) (lf 878307490923020316) (lf 13221601413) (lf 13221601413)) (node (lf 7315365933) (lf 774711498374479912) (lf 7315365933) (lf 7315365933)) (node (lf 133605092925651) (lf 115455096930312) (lf 133605092925651) (lf 133605092925651)) (node (lf 9150697582724241866934) (lf 103365502009386) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 11745222791) (lf 13086851124) (lf 11745222791) (lf 11745222791)) (node (lf 93696104730989123407855638) (lf 123156845461548) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9224371956382669815962) (lf 1564760) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 9445859000902036996286) (lf 7305739413381651562546) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 6107144219) (lf 123159128072270) (lf 6107144219) (lf 6107144219)) (node (lf 103916399599773) (lf 954865381221548084) (lf 103916399599773) (lf 103916399599773)) (node (lf 16040911015) (lf 720904) (lf 16040911015) (lf 16040911015)) (node (lf 3408175) (lf 8707800059272789360708) (lf 3408175) (lf 3408175))) (node (node (lf 12953329821) (lf 15033008144) (lf 12953329821) (lf 12953329821)) (node (lf 1663051) (lf 1080969471202000960) (lf 1663051) (lf 1663051)) (node (lf 16040911055) (lf 7674755338759085572108) (lf 16040911055) (lf 16040911055)) (lf 3309923))) (node (node (node (lf 1188959098322862084) (lf 774711505823563816) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 11142328850567594852366) (lf 92364077432872) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 64327135158341) (lf 1062926485121916940) (lf 64327135158341) (lf 64327135158341)) (node (lf 2056435) (lf 111062620389426) (lf 2056435) (lf 2056435))) (node (node (lf 10134659219) (lf 954863187500105782) (lf 10134659219) (lf 10134659219)) (node (lf 66524279136309) (lf 927836086473424940) (lf 66524279136309) (lf 66524279136309)) (node (lf 1827031) (lf 882808887433527356) (lf 1827031) (lf 1827031)) (node (lf 3187075) (lf 7748542335944778924082) (lf 3187075) (lf 3187075))) (node (node (lf 10478020867438799962124) (lf 123159933378650) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 1581121) (lf 131948912148532) (lf 1581121) (lf 1581121)) (node (lf 1974441) (lf 8707529812508821061644) (lf 1974441) (lf 1974441)) (node (lf 3473729) (lf 1099008059235991640) (lf 3473729) (lf 3473729))) (node (node (lf 56628540153895) (lf 1008898685977034780) (lf 56628540153895) (lf 56628540153895)) (node (lf 44535388921925) (lf 981901273039798348) (lf 44535388921925) (lf 44535388921925)) (node (lf 17248952529) (lf 101165002326036) (lf 17248952529) (lf 17248952529)) (lf 3309941)))) (node (node (node (node (lf 9518817189505810874372) (lf 95668450738192) (lf 9518817189505810874372) (lf 9518817189505810874372)) (node (lf 12349415590) (lf 954848888547082268) (lf 12349415590) (lf 12349415590)) (node (lf 131405532717255) (lf 1008923978502946900) (lf 131405532717255) (lf 131405532717255)) (node (lf 66528306044981) (lf 7748515297854340235284) (lf 66528306044981) (lf 66528306044981))) (node (node (lf 7453250302387237781643) (lf 107213927055404) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 837769598262853778) (lf 1080956277062467624) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 48934106587207) (lf 11140849702) (lf 48934106587207) (lf 48934106587207)) (node (lf 2105533) (lf 108864805060676) (lf 2105533) (lf 2105533))) (node (node (lf 10537312403) (lf 954868685058244672) (lf 10537312403) (lf 10537312403)) (node (lf 32439015923739) (lf 95662612316206) (lf 32439015923739) (lf 32439015923739)) (node (lf 1892515) (lf 122609103208522) (lf 1892515) (lf 1892515)) (node (lf 3424531) (lf 8707800052675719594040) (lf 3424531) (lf 3424531))) (node (node (lf 270359) (lf 1080956277062172688) (lf 270359) (lf 270359)) (node (lf 1663171) (lf 954863182198439990) (lf 1663171) (lf 1663171)) (node (lf 62129722712109) (lf 6936777489418304241676) (lf 62129722712109) (lf 62129722712109)) (lf 3342667))) (node (node (node (lf 1089541) (lf 15033982992) (lf 1089541) (lf 1089541)) (node (lf 8633913991695816810658) (lf 123155771916316) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 16174948559) (lf 122605478772744) (lf 16174948559) (lf 16174948559)) (node (lf 8121147479) (lf 114360350015526) (lf 8121147479) (lf 8121147479))) (node (node (lf 774704907278172292) (lf 107214061273134) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 7852204085) (lf 1117015864165466152) (lf 7852204085) (lf 7852204085)) (node (lf 1794139) (lf 14966816828) (lf 1794139) (lf 1794139)) (node (lf 909407) (lf 115462680232016) (lf 909407) (lf 909407))) (node (node (lf 14429905047) (lf 119859854393420) (lf 14429905047) (lf 14429905047)) (node (lf 35738222026805) (lf 8855392014166615818286) (lf 35738222026805) (lf 35738222026805)) (node (lf 2007269) (lf 882786895388639240) (lf 2007269) (lf 2007269)) (node (lf 3522847) (lf 9002947960054632546364) (lf 3522847) (lf 3522847))) (node (node (lf 1269903) (lf 15032811536) (lf 1269903) (lf 1269903)) (node (lf 14430101703) (lf 123157785182266) (lf 14430101703) (lf 14430101703)) (node (lf 1957999) (lf 8707709956493916209164) (lf 1957999) (lf 1957999)) (lf 3490135))) (node (node (node (lf 1543577607) (lf 927848736091652124) (lf 1543577607) (lf 1543577607)) (node (lf 130304812884139) (lf 7600833269868454576168) (lf 130304812884139) (lf 130304812884139)) (node (lf 133605361377491) (lf 129749620613128) (lf 133605361377491) (lf 133605361377491)) (node (lf 113643749955258445950812216) (lf 6789203553321033809962) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 9346855575561) (lf 15033720884) (lf 9346855575561) (lf 9346855575561)) (node (lf 135802102669491) (lf 819749695282135084) (lf 135802102669491) (lf 135802102669491)) (node (lf 1794205) (lf 15838576735) (lf 1794205) (lf 1794205)) (node (lf 8657969217) (lf 9002839868166017318962) (lf 8657969217) (lf 8657969217))) (node (node (lf 12550643867) (lf 963886881576763476) (lf 12550643867) (lf 12550643867)) (node (lf 12953559213) (lf 105558217064500) (lf 12953559213) (lf 12953559213)) (node (lf 16712081639) (lf 1062947375842476040) (lf 16712081639) (lf 16712081639)) (node (lf 3424565) (lf 1062957271447437380) (lf 3424565) (lf 3424565))) (node (node (lf 15101075617) (lf 981897974504865808) (lf 15101075617) (lf 15101075617)) (node (lf 99740291179273090748661770) (lf 8855392024062220468288) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1974385) (lf 9002920912068589207564) (lf 1974385) (lf 1974385)) (lf 3178861))) (node (node (node (lf 1188972292932182020) (lf 878301994170105896) (lf 1188972292932182020) (lf 1188972292932182020)) (node (lf 131403384971407) (lf 7084369471799921393704) (lf 131403384971407) (lf 131403384971407)) (node (lf 48933972254741) (lf 801722103908155412) (lf 48933972254741) (lf 48933972254741)) (node (lf 16846315739) (lf 134152364916786) (lf 16846315739) (lf 16846315739))) (node (node (lf 12013723795) (lf 123158390030390) (lf 12013723795) (lf 12013723795)) (node (lf 35737953542185) (lf 123156845658156) (lf 35737953542185) (lf 35737953542185)) (node (lf 1153045214564843680) (lf 936856481008582724) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3318163) (lf 9002947954557074407474) (lf 3318163) (lf 3318163))) (node (node (lf 10537361557) (lf 131956429054064) (lf 10537361557) (lf 10537361557)) (node (lf 11806492703664705601568) (lf 1080977167783411764) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 7449976939) (lf 6936741460621285212172) (lf 7449976939) (lf 7449976939)) (lf 3178821)) (node (node (lf 96218610196615) (lf 6715389547731715719196) (lf 96218610196615) (lf 96218610196615)) (node (lf 42336231399437) (lf 981902372551442508) (lf 42336231399437) (lf 42336231399437)) (node (lf 7852679251) (lf 114359142055956) (lf 7852679251) (lf 7852679251)) (lf 3473785)))) (node (node (node (node (lf 1335429) (lf 105564055535632) (lf 1335429) (lf 1335429)) (node (lf 10994736881380318609451) (lf 819740899189112860) (lf 10994736881380318609451) (lf 10994736881380318609451)) (node (lf 8191291231262545068174) (lf 1080987070099226708) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 112434528969722038816768052) (lf 8707773011286746021908) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 24740957921293) (lf 954870334929666092) (lf 24740957921293) (lf 24740957921293)) (node (lf 8929061901273685835922) (lf 8855364989270316662824) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 135804116164807) (lf 1062940778773078054) (lf 135804116164807) (lf 135804116164807)) (node (lf 1941693) (lf 13154058308) (lf 1941693) (lf 1941693))) (node (node (lf 14295408773) (lf 123158188548160) (lf 14295408773) (lf 14295408773)) (node (lf 94905178124558541550600218) (lf 7822239238048180518958) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1990851) (lf 1062963868517261392) (lf 1990851) (lf 1990851)) (node (lf 3293461) (lf 1098979471933505592) (lf 3293461) (lf 3293461))) (node (node (lf 221199) (lf 94563100622864) (lf 221199) (lf 221199)) (node (lf 11953868503918561476612) (lf 8855392018564662329398) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 110016382146554406048989228) (lf 7231952416195958210572) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (lf 3408207))) (node (node (node (lf 4630585349) (lf 774708756574732316) (lf 4630585349) (lf 4630585349)) (node (lf 1417261) (lf 8043708243428550230044) (lf 1417261) (lf 1417261)) (node (lf 1728595) (lf 122607492284424) (lf 1728595) (lf 1728595)) (node (lf 16712130791) (lf 134151559610406) (lf 16712130791) (lf 16712130791))) (node (node (lf 1140973575) (lf 123158389964846) (lf 1140973575) (lf 1140973575)) (node (lf 64325524299797) (lf 1008901985585709100) (lf 64325524299797) (lf 64325524299797)) (node (lf 12765696389844702937114) (lf 14966898758) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 2105583) (lf 14093582418) (lf 2105583) (lf 2105583))) (node (node (lf 10738647188) (lf 131948912148547) (lf 10738647188) (lf 10738647188)) (node (lf 33539064504349) (lf 1080987067549089838) (lf 33539064504349) (lf 33539064504349)) (node (lf 16443547845) (lf 11140382728) (lf 16443547845) (lf 16443547845)) (node (lf 3260709) (lf 7453376426261984362564) (lf 3260709) (lf 3260709))) (node (node (lf 1564815) (lf 100060658843664) (lf 1564815) (lf 1564815)) (node (lf 14430036103) (lf 9150539925943575281722) (lf 14430036103) (lf 14430036103)) (node (lf 7584210991) (lf 7674728317161321299980) (lf 7584210991) (lf 7584210991)) (lf 3293529))) (node (node (node (lf 11208351879) (lf 963877533110681628) (lf 11208351879) (lf 11208351879)) (node (lf 129754989961386) (lf 9150359772062875484200) (lf 129754989961386) (lf 129754989961386)) (node (lf 8043744303020015894674) (lf 9396019212) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16712130805) (lf 8707709972986590625834) (lf 16712130805) (lf 16712130805))) (node (node (lf 10035389081661512728588) (lf 136350381572148) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 7010591510958326464662) (lf 7084387488397454164012) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1745053) (lf 846774592856358962) (lf 1745053) (lf 1745053)) (node (lf 2105537) (lf 846774592386596914) (lf 2105537) (lf 2105537))) (node (node (lf 12550627467) (lf 1080980471888609364) (lf 12550627467) (lf 12550627467)) (node (lf 532543) (lf 123158187737140) (lf 532543) (lf 532543)) (node (lf 1892521) (lf 1098986069003108360) (lf 1892521) (lf 1892521)) (node (lf 3359035) (lf 9002920943954426413126) (lf 3359035) (lf 3359035))) (node (node (lf 3557138473) (lf 981902372551442448) (lf 3557138473) (lf 3557138473)) (node (lf 120410416439435) (lf 1117015865776078912) (lf 120410416439435) (lf 120410416439435)) (node (lf 1657395039200723024) (lf 8707809035685718540300) (lf 1657395039200723024) (lf 1657395039200723024)) (lf 3375473))) (node (node (node (lf 5033271307) (lf 123156577935400) (lf 5033271307) (lf 5033271307)) (node (lf 1071961176664260750) (lf 864783492532666408) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 14295916741) (lf 882786897200971796) (lf 14295916741) (lf 14295916741)) (node (lf 16846119099) (lf 111063023042616) (lf 16846119099) (lf 16846119099))) (node (node (lf 14161436819) (lf 864793393975787578) (lf 14161436819) (lf 14161436819)) (node (lf 106115288719529) (lf 8855364991469339918380) (lf 106115288719529) (lf 106115288719529)) (node (lf 876647) (lf 122608700555332) (lf 876647) (lf 876647)) (node (lf 3293449) (lf 9002857885863061717048) (lf 3293449) (lf 3293449))) (node (node (lf 88521223348365) (lf 774704900767711248) (lf 88521223348365) (lf 88521223348365)) (node (lf 869299194305118368) (lf 123159530078260) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 7181262891) (lf 97865930522636) (lf 7181262891) (lf 7181262891)) (lf 3293509)) (node (node (lf 127005875364007) (lf 7600833263271384809500) (lf 127005875364007) (lf 127005875364007)) (node (lf 59928820162573) (lf 123159932780620) (lf 59928820162573) (lf 59928820162573)) (node (lf 16846332147) (lf 6789203541226405904404) (lf 16846332147) (lf 16846332147)) (lf 3219847)))) (node (node (node (node (lf 1335431) (lf 113260637044752) (lf 1335431) (lf 1335431)) (node (lf 96218878664843) (lf 8855274910680699322396) (lf 96218878664843) (lf 96218878664843)) (node (lf 1712209) (lf 8855419057754612645974) (lf 1712209) (lf 1712209)) (node (lf 136905641320661) (lf 9002956945263654748180) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 81000834017446539126980612) (lf 123158389948460) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 64325524299827) (lf 9150539916047970631720) (lf 64325524299827) (lf 64325524299827)) (node (lf 999917328870719638) (lf 93464864423978) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 1056879) (lf 13288276038) (lf 1056879) (lf 1056879))) (node (node (lf 5838921751) (lf 113260637044812) (lf 5838921751) (lf 5838921751)) (node (lf 103916399583387) (lf 1008911881324724270) (lf 103916399583387) (lf 103916399583387)) (node (lf 1876069) (lf 1099000918718709842) (lf 1876069) (lf 1876069)) (node (lf 3440925) (lf 7748515319844572790844) (lf 3440925) (lf 3440925))) (node (node (lf 778255) (lf 1116987273641295888) (lf 778255) (lf 778255)) (node (lf 14295801989) (lf 1117015865104990262) (lf 14295801989) (lf 14295801989)) (node (lf 16175177963) (lf 7748461250260765179916) (lf 16175177963) (lf 16175177963)) (lf 3162451))) (node (node (node (lf 172037) (lf 107212853116956) (lf 172037) (lf 172037)) (node (lf 33538124898317) (lf 9150539909450900865052) (lf 33538124898317) (lf 33538124898317)) (node (lf 102157552558725185994768402) (lf 122608834625544) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16577880247) (lf 7305793449980110340134) (lf 16577880247) (lf 16577880247))) (node (node (lf 5301723143) (lf 102265520603188) (lf 5301723143) (lf 5301723143)) (node (lf 31339772796967) (lf 94563100688428) (lf 31339772796967) (lf 31339772796967)) (node (lf 16846119115) (lf 13959422032) (lf 16846119115) (lf 16846119115)) (node (lf 2023663) (lf 16375513176) (lf 2023663) (lf 2023663))) (node (node (lf 12349341844) (lf 954876383787122766) (lf 12349341844) (lf 12349341844)) (node (lf 35738221912093) (lf 954863182198259764) (lf 35738221912093) (lf 35738221912093)) (node (lf 2023655) (lf 12616957960) (lf 2023655) (lf 2023655)) (node (lf 3162411) (lf 7748542345840383574084) (lf 3162411) (lf 3162411))) (node (node (lf 2214830097) (lf 954868679756480528) (lf 2214830097) (lf 2214830097)) (node (lf 1630405) (lf 954868679756578880) (lf 1630405) (lf 1630405)) (node (lf 16175194319) (lf 9002893890470824935436) (lf 16175194319) (lf 16175194319)) (lf 3539291))) (node (node (node (lf 13356032135) (lf 123158389817372) (lf 13356032135) (lf 13356032135)) (node (lf 129754989961356) (lf 1008901985317273640) (lf 129754989961356) (lf 129754989961356)) (node (lf 1744981) (lf 909804096918732812) (lf 1744981) (lf 1744981)) (node (lf 17249018041) (lf 101167015591986) (lf 17249018041) (lf 17249018041))) (node (node (lf 3422724115) (lf 100066497495094) (lf 3422724115) (lf 3422724115)) (node (lf 9076653868811560468630) (lf 7822284272944942678060) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 778327) (lf 122607492595762) (lf 778327) (lf 778327)) (node (lf 17248952545) (lf 9002893911361545863218) (lf 17248952545) (lf 17248952545))) (node (node (lf 33537050976269) (lf 123159665205334) (lf 33537050976269) (lf 33537050976269)) (node (lf 1581247) (lf 116553870311476) (lf 1581247) (lf 1581247)) (node (lf 2040037) (lf 81373255860236) (lf 2040037) (lf 2040037)) (node (lf 3350935) (lf 1062960569982320714) (lf 3350935) (lf 3350935))) (node (node (lf 1315106070263562244) (lf 136354475212816) (lf 1315106070263562244) (lf 1315106070263562244)) (node (lf 981897982089117834) (lf 123159127375948) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16175194321) (lf 9003074034455920082956) (lf 16175194321) (lf 16175194321)) (lf 3506545))) (node (node (node (lf 10403029131) (lf 1116999921246863400) (lf 10403029131) (lf 10403029131)) (node (lf 32439284441139) (lf 1008911880922071080) (lf 32439284441139) (lf 32439284441139)) (node (lf 117112149942421) (lf 936830092729516052) (lf 117112149942421) (lf 117112149942421)) (node (lf 2056429) (lf 129754720993336) (lf 2056429) (lf 2056429))) (node (node (lf 29139004465157) (lf 963877535123947578) (lf 29139004465157) (lf 29139004465157)) (node (lf 16711622839) (lf 9150539918246993887276) (lf 16711622839) (lf 16711622839)) (node (lf 1892581) (lf 909835982755938374) (lf 1892581) (lf 1892581)) (node (lf 3244301) (lf 7748515317645549535288) (lf 3244301) (lf 3244301))) (node (node (lf 10805813389) (lf 123155771523088) (lf 10805813389) (lf 10805813389)) (node (lf 1153027620231119008) (lf 1117012562409111604) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 15906726059) (lf 108861046964236) (lf 15906726059) (lf 15906726059)) (lf 3227975)) (node (node (lf 8486322021408760414342) (lf 1008900885000323100) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 44535523139655) (lf 1117024657037197388) (lf 44535523139655) (lf 44535523139655)) (node (lf 16577880243) (lf 7748434233061047418900) (lf 16577880243) (lf 16577880243)) (lf 3506559))))) (node (node (node (node (node (lf 90119) (lf 107213658325008) (lf 90119) (lf 90119)) (node (lf 3825541129) (lf 837755296490618908) (lf 3825541129) (lf 3825541129)) (node (lf 114912858300559) (lf 1008926177123582030) (lf 114912858300559) (lf 114912858300559)) (node (lf 2007157) (lf 846758099712180244) (lf 2007157) (lf 2007157))) (node (node (lf 11476885643) (lf 837764099630121004) (lf 11476885643) (lf 11476885643)) (node (lf 102816619585683) (lf 963862685006004264) (lf 102816619585683) (lf 102816619585683)) (node (lf 134704470204565) (lf 1062930883168428052) (lf 134704470204565) (lf 134704470204565)) (node (lf 17248985277) (lf 12617187388) (lf 17248985277) (lf 17248985277))) (node (node (lf 10182981059645083369476) (lf 107215269232704) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 1116998273120780456) (lf 1080987067414872108) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 1925351) (lf 936859779543466058) (lf 1925351) (lf 1925351)) (node (lf 3457297) (lf 7674755362948341383224) (lf 3457297) (lf 3457297))) (node (node (lf 12684861581) (lf 92364077334544) (lf 12684861581) (lf 12684861581)) (node (lf 680003) (lf 7822284278442500816950) (lf 680003) (lf 680003)) (node (lf 15772246187) (lf 129751768203276) (lf 15772246187) (lf 15772246187)) (lf 3195211))) (node (node (node (lf 1335443) (lf 119857706909712) (lf 1335443) (lf 1335443)) (node (lf 102816082649227) (lf 927827290380402716) (lf 102816082649227) (lf 102816082649227)) (node (lf 1513271052884099148) (lf 1117024664016584816) (lf 1513271052884099148) (lf 1513271052884099148)) (node (lf 16443547861) (lf 103365233573926) (lf 16443547861) (lf 16443547861))) (node (node (lf 85771370446980) (lf 864786796906020910) (lf 85771370446980) (lf 85771370446980)) (node (lf 33538930286613) (lf 8855419032465845207080) (lf 33538930286613) (lf 33538930286613)) (node (lf 189121973370964) (lf 12819300408) (lf 189121973370964) (lf 189121973370964)) (node (lf 1007711) (lf 13556711498) (lf 1007711) (lf 1007711))) (node (node (lf 14429642899) (lf 117658683621452) (lf 14429642899) (lf 14429642899)) (node (lf 9224227824150619963546) (lf 7896161322331974303790) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 958565) (lf 801717702841434120) (lf 958565) (lf 958565)) (node (lf 3440927) (lf 7748542341442337062972) (lf 3440927) (lf 3440927))) (node (node (lf 1564833) (lf 5100699664) (lf 1564833) (lf 1564833)) (node (lf 12027736546106338197510) (lf 927843783054819386) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16175177901) (lf 7453331359479384997900) (lf 16175177901) (lf 16175177901)) (lf 3473749))) (node (node (node (lf 13221666949) (lf 89620667269148) (lf 13221666949) (lf 13221666949)) (node (lf 7315234829) (lf 6715389554328785485864) (lf 7315234829) (lf 7315234829)) (node (lf 118211795902611) (lf 122609640030216) (lf 118211795902611) (lf 118211795902611)) (node (lf 2039929) (lf 114360618450986) (lf 2039929) (lf 2039929))) (node (node (lf 13892706439) (lf 116561319460916) (lf 13892706439) (lf 13892706439)) (node (lf 93696104730989123407757334) (lf 1080958476085526572) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1843419) (lf 778328) (lf 1843419) (lf 1843419)) (node (lf 2105473) (lf 7453313365971596410930) (lf 2105473) (lf 2105473))) (node (node (lf 6107389979) (lf 123159128334414) (lf 6107389979) (lf 6107389979)) (node (lf 12685107373) (lf 123157785034804) (lf 12685107373) (lf 12685107373)) (node (lf 16577781959) (lf 15838576648) (lf 16577781959) (lf 16577781959)) (node (lf 3440943) (lf 945863679793578052) (lf 3440943) (lf 3440943))) (node (node (lf 15100813469) (lf 131948912148496) (lf 15100813469) (lf 15100813469)) (node (lf 50033081294923) (lf 1116998268757835840) (lf 50033081294923) (lf 50033081294923)) (node (lf 16040911023) (lf 7748542315054057996300) (lf 16040911023) (lf 16040911023)) (lf 3424615))) (node (node (node (lf 9740061023700435124228) (lf 783718705078321192) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 11142328850567594819598) (lf 954855485616848936) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 46734814781461) (lf 747678908379611156) (lf 46734814781461) (lf 46734814781461)) (node (lf 2056427) (lf 114361155321906) (lf 2056427) (lf 2056427))) (node (node (lf 10403094675) (lf 963877534855512118) (lf 10403094675) (lf 10403094675)) (node (lf 35737953558569) (lf 954857684640301100) (lf 35737953558569) (lf 35737953558569)) (node (lf 1827023) (lf 1062952873400983612) (lf 1827023) (lf 1827023)) (node (lf 3219847) (lf 9002920932959310135346) (lf 3219847) (lf 3219847))) (node (node (lf 10478020865789331144716) (lf 123159933640794) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 11806208975238779568160) (lf 136347495530548) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 2039977) (lf 91268860657676) (lf 2039977) (lf 2039977)) (lf 3506497)) (node (node (lf 30239724199943) (lf 8855193845887406506012) (lf 30239724199943) (lf 30239724199943)) (node (lf 59928820162635) (lf 123159530078284) (lf 59928820162635) (lf 59928820162635)) (node (lf 1153054011731837136) (lf 103364025614356) (lf 1153054011731837136) (lf 1153054011731837136)) (lf 3252619)))) (node (node (node (node (lf 1106053) (lf 10939170832) (lf 1106053) (lf 1106053)) (node (lf 1400875) (lf 123155771719708) (lf 1400875) (lf 1400875)) (node (lf 113813078204559) (lf 8855401042256591503444) (lf 113813078204559) (lf 113813078204559)) (node (lf 66528305913909) (lf 882786896731209748) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 1155085) (lf 927836092177694764) (lf 1155085) (lf 1155085)) (node (lf 1089973376620322978) (lf 1116985074618302504) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 103367511432038939215151126) (lf 14966636582) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2007277) (lf 111063828348996) (lf 2007277) (lf 2007277))) (node (node (lf 14295408787) (lf 954870336271843392) (lf 14295408787) (lf 14295408787)) (node (lf 67623924949035) (lf 954858784151732270) (lf 67623924949035) (lf 67623924949035)) (node (lf 1990891) (lf 1062960569982378058) (lf 1990891) (lf 1990891)) (node (lf 3490067) (lf 9002947957855609290808) (lf 3490067) (lf 3490067))) (node (node (lf 270351) (lf 1116985074618007568) (lf 270351) (lf 270351)) (node (lf 1728707) (lf 963870381587398710) (lf 1728707) (lf 1728707)) (node (lf 62129722662989) (lf 7305712370893166362636) (lf 62129722662989) (lf 62129722662989)) (lf 3375437))) (node (node (node (lf 872488965) (lf 131952334995472) (lf 872488965) (lf 872488965)) (node (lf 8633859947400709554314) (lf 1080949679992700956) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 132506252353743) (lf 1564680) (lf 132506252353743) (lf 132506252353743)) (node (lf 8121147447) (lf 115459861659686) (lf 8121147447) (lf 8121147447))) (node (node (lf 94568470126724) (lf 954858789453594670) (lf 94568470126724) (lf 94568470126724)) (node (lf 64325255864341) (lf 9150666016837537234984) (lf 64325255864341) (lf 64325255864341)) (node (lf 67626072694859) (lf 13154902084) (lf 67626072694859) (lf 67626072694859)) (node (lf 115457138689183988937637950) (lf 13959364688) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 12416376981) (lf 15033720908) (lf 12416376981) (lf 12416376981)) (node (lf 35738222026797) (lf 9150539919346505515054) (lf 35738222026797) (lf 35738222026797)) (node (lf 1876165) (lf 936830091722391560) (lf 1876165) (lf 1876165)) (node (lf 3178789) (lf 945859281747066940) (lf 3178789) (lf 3178789))) (node (node (lf 1237135) (lf 131948911951888) (lf 1237135) (lf 1237135)) (node (lf 15503843527) (lf 1080966172667117626) (lf 15503843527) (lf 15503843527)) (node (lf 7584211051) (lf 9002857861673805905932) (lf 7584211051) (lf 7584211051)) (lf 3178841))) (node (node (node (lf 2617319431) (lf 954852741669879836) (lf 2617319431) (lf 2617319431)) (node (lf 130303739125901) (lf 7895981175048344272936) (lf 130303739125901) (lf 130303739125901)) (node (lf 120410953375891) (lf 134155384815624) (lf 120410953375891) (lf 120410953375891)) (node (lf 13872496543863466033208) (lf 7305739408983605051434) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 18143082815497) (lf 15032934452) (lf 18143082815497) (lf 18143082815497)) (node (lf 101717107859607) (lf 1008906383632285740) (lf 101717107859607) (lf 101717107859607)) (node (lf 1843413) (lf 16376127604) (lf 1843413) (lf 1843413)) (node (lf 2105593) (lf 7231970451485188653106) (lf 2105593) (lf 2105593))) (node (node (lf 14698127515) (lf 981901280086278228) (lf 14698127515) (lf 14698127515)) (node (lf 12953559197) (lf 927847081589604404) (lf 12953559197) (lf 12953559197)) (node (lf 1974503) (lf 1098976173398310920) (lf 1974503) (lf 1974503)) (node (lf 3424567) (lf 1098986069003272260) (lf 3424567) (lf 3424567))) (node (node (lf 1368227) (lf 123159127375888) (lf 1368227) (lf 1368227)) (node (lf 99740291233316286277107722) (lf 9150539929242110165056) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 1657395039200723052) (lf 7748569336651822268428) (lf 1657395039200723052) (lf 1657395039200723052)) (lf 3244397))) (node (node (node (lf 1138699) (lf 864783498371137576) (lf 1138699) (lf 1138699)) (node (lf 131403384938639) (lf 7822239234749645635624) (lf 131403384938639) (lf 131403384938639)) (node (lf 64327403610133) (lf 1004400583371014164) (lf 64327403610133) (lf 64327403610133)) (node (lf 16846315707) (lf 103366441533496) (lf 16846315707) (lf 16846315707))) (node (node (lf 14161207443) (lf 1080963977066709046) (lf 14161207443) (lf 14161207443)) (node (lf 66524816023605) (lf 1080958476085723180) (lf 66524816023605) (lf 66524816023605)) (node (lf 843877) (lf 945863680263340100) (lf 843877) (lf 843877)) (node (lf 3326211) (lf 9002956961756329164850) (lf 3326211) (lf 3326211))) (node (node (lf 103914386186381) (lf 131956429316208) (lf 103914386186381) (lf 103914386186381)) (node (lf 11806492703664705568800) (lf 1117005965339246644) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 8255283307) (lf 7305676342096147333132) (lf 8255283307) (lf 8255283307)) (lf 3195205)) (node (node (lf 127005338443943) (lf 6862963500321660567580) (lf 127005338443943) (lf 127005338443943)) (node (lf 59928551710733) (lf 123159664312396) (lf 59928551710733) (lf 59928551710733)) (node (lf 7852679219) (lf 9932832788) (lf 7852679219) (lf 7852679219)) (lf 3506553)))) (node (node (node (node (lf 1597573) (lf 107215269134352) (lf 1597573) (lf 1597573)) (node (lf 10994736874783114616842) (lf 7084387479601361141788) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 8781650092566125297806) (lf 1117015867118256212) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 13724904574675183108148) (lf 9002947938064399990804) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 42333143965709) (lf 981879287706239020) (lf 42333143965709) (lf 42333143965709)) (node (lf 3825639475) (lf 9150512894450206359592) (lf 3825639475) (lf 3825639475)) (node (lf 118211661586583) (lf 12819185706) (lf 118211661586583) (lf 118211661586583)) (node (lf 1153058959936815292) (lf 129755526299716) (lf 1153058959936815292) (lf 1153058959936815292))) (node (node (lf 954848892909928580) (lf 123158390112320) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 103916399648939) (lf 7822257252446690033710) (lf 103916399648939) (lf 103916399648939)) (node (lf 1990819) (lf 115455096979538) (lf 1990819) (lf 1990819)) (node (lf 3326229) (lf 9003074058645175894072) (lf 3326229) (lf 3326229))) (node (node (lf 778267) (lf 954857684640038928) (lf 778267) (lf 778267)) (node (lf 11953940561512599404548) (lf 9150539923744552026166) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 13429734148749316948012) (lf 7305739392490930634764) (lf 13429734148749316948012) (lf 13429734148749316948012)) (lf 3490127))) (node (node (node (lf 1409392645) (lf 878296495806578716) (lf 1409392645) (lf 1409392645)) (node (lf 4094009387) (lf 1008919576698273820) (lf 4094009387) (lf 4094009387)) (node (lf 50033618231379) (lf 103360468844552) (lf 50033618231379) (lf 50033618231379)) (node (lf 16712130775) (lf 6789203551122010554406) (lf 16712130775) (lf 16712130775))) (node (node (lf 3154255887) (lf 1080959579020197934) (lf 3154255887) (lf 3154255887)) (node (lf 7852171285) (lf 819749693805723692) (lf 7852171285) (lf 7852171285)) (node (lf 14698569931) (lf 13557555274) (lf 14698569931) (lf 14698569931)) (node (lf 2105535) (lf 129756465823826) (lf 2105535) (lf 2105535))) (node (node (lf 101165808402580) (lf 131954482479180) (lf 101165808402580) (lf 101165808402580)) (node (lf 33539064438813) (lf 1117015864568119342) (lf 33539064438813) (lf 33539064438813)) (node (lf 6912794663) (lf 11408850952) (lf 6912794663) (lf 6912794663)) (node (lf 3309861) (lf 8707755023276515573828) (lf 3309861) (lf 3309861))) (node (node (lf 1826959) (lf 1116992771199516688) (lf 1826959) (lf 1826959)) (node (lf 127008023109831) (lf 1008923976758116410) (lf 127008023109831) (lf 127008023109831)) (node (lf 7449731119) (lf 7748515293456293724172) (lf 7449731119) (lf 7449731119)) (lf 3359067))) (node (node (node (lf 13355835527) (lf 981874339434151964) (lf 13355835527) (lf 13355835527)) (node (lf 129753983303820) (lf 783718697629237288) (lf 129753983303820) (lf 129753983303820)) (node (lf 8929188018558074372242) (lf 846753702135431180) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16712130745) (lf 9002902914162754109482) (lf 16712130745) (lf 16712130745))) (node (node (lf 10035389081661512728584) (lf 136352529055796) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 9076653869361651925158) (lf 837764093791649836) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 123159933780124) (lf 882810542271004722) (lf 123159933780124) (lf 123159933780124)) (node (lf 17249018097) (lf 9002857882564526833714) (lf 17249018097) (lf 17249018097))) (node (node (lf 14698373275) (lf 1117009268907638868) (lf 14698373275) (lf 14698373275)) (node (lf 516155) (lf 1080969471201902644) (lf 516155) (lf 516155)) (node (lf 16712081637) (lf 115454627168264) (lf 16712081637) (lf 16712081637)) (node (lf 3391803) (lf 8707800062571324244042) (lf 3391803) (lf 3391803))) (node (node (lf 1315079681447624708) (lf 123159664312336) (lf 1315079681447624708) (lf 1315079681447624708)) (node (lf 129206509461643) (lf 954876376337989708) (lf 129206509461643) (lf 129206509461643)) (node (lf 1657395039200706640) (lf 9002956940865608237068) (lf 1657395039200706640) (lf 1657395039200706640)) (lf 3441009))) (node (node (node (lf 5033517067) (lf 123158389915688) (lf 5033517067) (lf 5033517067)) (node (lf 1071961176664227982) (lf 7600923341861002149928) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 16443416787) (lf 1004410478975811604) (lf 16443416787) (lf 16443416787)) (node (lf 16846332141) (lf 114361557975096) (lf 16846332141) (lf 16846332141))) (node (node (lf 7748434236364146507923) (lf 102265520750650) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12953526455) (lf 8043735273822407524396) (lf 12953526455) (lf 12953526455)) (node (lf 942183) (lf 1062957271447494724) (lf 942183) (lf 942183)) (node (lf 3326217) (lf 7305793459875714990136) (lf 3326217) (lf 3326217))) (node (node (lf 103914654638229) (lf 85765396856848) (lf 103914654638229) (lf 103914654638229)) (node (lf 1153027620231151800) (lf 1080980466318344244) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 16040960235) (lf 101164465455116) (lf 16040960235) (lf 16040960235)) (lf 3342661)) (node (node (lf 6715398561535624495238) (lf 7822194192156302082076) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 59928551661581) (lf 1080983764853276748) (lf 59928551661581) (lf 59928551661581)) (node (lf 16443662547) (lf 6936777493816350752788) (lf 16443662547) (lf 16443662547)) (lf 3416479)))) (node (node (node (node (lf 1597575) (lf 113262784528400) (lf 1597575) (lf 1597575)) (node (lf 129204361732267) (lf 864776895462899740) (lf 129204361732267) (lf 129204361732267)) (node (lf 62127843434573) (lf 1080987070233444438) (lf 62127843434573) (lf 62127843434573)) (node (lf 16443662549) (lf 1062930883168370708) (lf 16443662549) (lf 16443662549))) (node (node (lf 81000834017453136196747268) (lf 1080958479508570156) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 3557187605) (lf 1008923975550156840) (lf 3557187605) (lf 3557187605)) (node (lf 1108007568553951382) (lf 122606955724842) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 1056863) (lf 129755660517446) (lf 1056863) (lf 1056863))) (node (node (lf 1237139) (lf 113262784528460) (lf 1237139) (lf 1237139)) (node (lf 138001394393259) (lf 954858784151928878) (lf 138001394393259) (lf 138001394393259)) (node (lf 7852630117) (lf 129749620613208) (lf 7852630117) (lf 7852630117)) (node (lf 3473693) (lf 882808886963765308) (lf 3473693) (lf 3473693))) (node (node (lf 86441664369572614215221262) (lf 954858784151683088) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1026937276495052932) (lf 864793388137316410) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 132507057873069) (lf 8707691942095406694412) (lf 132507057873069) (lf 132507057873069)) (lf 3195219))) (node (node (node (lf 4630683653) (lf 878301993364799516) (lf 4630683653) (lf 4630683653)) (node (lf 59927477723179) (lf 1008923974744850460) (lf 59927477723179) (lf 59927477723179)) (node (lf 102158438002440724053245970) (lf 111057050353672) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16577781975) (lf 9002893904764476096550) (lf 16577781975) (lf 16577781975))) (node (node (lf 5301985295) (lf 105564055535668) (lf 5301985295) (lf 5301985295)) (node (lf 30239992635415) (lf 927836086473228332) (lf 30239992635415) (lf 30239992635415)) (node (lf 14698504347) (lf 14966980688) (lf 14698504347) (lf 14698504347)) (node (lf 2023615) (lf 134156257230956) (lf 2023615) (lf 2023615))) (node (node (lf 1269787) (lf 963883580894396494) (lf 1269787) (lf 1269787)) (node (lf 33538661785629) (lf 123157516566580) (lf 33538661785629) (lf 33538661785629)) (node (lf 1892551) (lf 13153894408) (lf 1892551) (lf 1892551)) (node (lf 3309867) (lf 909834882774548548) (lf 3309867) (lf 3309867))) (node (node (lf 4362346525) (lf 123158187737104) (lf 4362346525) (lf 4362346525)) (node (lf 1712327) (lf 963875879145537600) (lf 1712327) (lf 1712327)) (node (lf 16175194287) (lf 7453376395475658784780) (lf 16175194287) (lf 16175194287)) (lf 3318163))) (node (node (node (lf 891803995751956615) (lf 1080953531236483100) (lf 891803995751956615) (lf 891803995751956615)) (node (lf 1433647) (lf 9150368779262130241576) (lf 1433647) (lf 1433647)) (node (lf 48933972369477) (lf 936825694683004940) (lf 48933972369477) (lf 48933972369477)) (node (lf 1153058410315284664) (lf 103366038880306) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 5570207763) (lf 107214598144054) (lf 5570207763) (lf 5570207763)) (node (lf 1515577) (lf 1008911881190506540) (lf 1515577) (lf 1515577)) (node (lf 778319) (lf 1099000916571226162) (lf 778319) (lf 778319)) (node (lf 17248952513) (lf 7453376416366379712562) (lf 17248952513) (lf 17248952513))) (node (node (lf 85835946946058649289785356) (lf 1080981569252753494) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 1564859) (lf 117653516156980) (lf 1564859) (lf 1564859)) (node (lf 1876137) (lf 7231790286609372577804) (lf 1876137) (lf 1876137)) (node (lf 3375425) (lf 9003074068540780544074) (lf 3375425) (lf 3375425))) (node (node (lf 1315106070263595012) (lf 6346436651858344083484) (lf 1315106070263595012) (lf 1315106070263595012)) (node (lf 1053955576127045770) (lf 1080977167783411788) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 17248952557) (lf 91269397528596) (lf 17248952557) (lf 17248952557)) (lf 3539313))) (node (node (node (lf 11476770955) (lf 783720904101576748) (lf 11476770955) (lf 11476770955)) (node (lf 30240126951443) (lf 8855301938875533361192) (lf 30240126951443) (lf 30240126951443)) (node (lf 134704470319253) (lf 945837291984273428) (lf 134704470319253) (lf 134704470319253)) (node (lf 16846266557) (lf 134152767569976) (lf 16846266557) (lf 16846266557))) (node (node (lf 46732801187861) (lf 981886984287633466) (lf 46732801187861) (lf 46732801187861)) (node (lf 12953526441) (lf 1008923975818592300) (lf 12953526441) (lf 12953526441)) (node (lf 1925349) (lf 945864779774967878) (lf 1925349) (lf 1925349)) (node (lf 3293453) (lf 882806687940509752) (lf 3293453) (lf 3293453))) (node (node (lf 12684894365) (lf 1116978477548142608) (lf 12684894365) (lf 12684894365)) (node (lf 1597507) (lf 131956428636212) (lf 1597507) (lf 1597507)) (node (lf 16040943819) (lf 111060070252556) (lf 16040943819) (lf 16040943819)) (lf 3260743)) (node (node (lf 8486322024707295297670) (lf 8855211860285916020764) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 100949364644900102929465358) (lf 1008922878588649550) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16846315731) (lf 9002812830075578630164) (lf 16846315731) (lf 16846315731)) (lf 10939293712))))))
set_option maxRecDepth 524288 in
private def p28280 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x40fa28cc51920ad40660e290189f5b13947d64fd983a63f627dbc3611f6d0b3e0e782ce8f17011c3c550a1812e2d9a84fc54103f942760a28b7ca13703ac08b5099807e0e6284bd02507311c563df8715020d1cee3f5873aa12b049409a47ad8f821eb23a7c7eb0e9d424e0918307027142460e18134a11f05340c4508d8c2a422e1cc90898eea1f92843c0dd20cd42160e4837aa107409c3f2508180aa3d1c0fd507f8a660e7a83ec1cb027541ee2ce85a30a3509be362826f037141e602e854b07713d1e06280c100550e661c083989c33142c00f81fa9c1f0d8431c812305b13836707846108de11ac7064e0f9c3211a42328e0e9c3338642388f4688af0e3c22b5077824a0eca83ac1bf0662050c0b15073828e198c21b84b2864719ac1915071894a2f42837c4a5153d41b62dd85b90a3541ae1b0812305a91fa63f587e8a0d315042b44dcd87d60fdc6e64f4f9c263d3c2318f4aa0cf0e0401f8107204a0e6222bc60308ad41961c783890911418e36885a70d2d0ece272863f07661282830ce091e62119c791505f9d3237cc2338eb8a0bb072c09b445781ea115a82dc6d11fb6413428d44b1828a10dc2585059871a161c28d50578a16007c0fe432586be0c9282ac1a120a706ac09947418eba1d02828c0eb08b1413e27184e508a541362a485450d892ed623184671aa528f651e8bb506622f3a825c38f01d6115a824c66b06493f6e3688fdaa08f0e3c22b46f58f7e1bd2822c12305b53e460e7854103f11d0e7c88742a08702dc133432786be0c9a820c35f0cd60c9a81fc587011608c213bc36304ed40f66b58d79047e361a81dc2732073171c2e1851a89531234254439587020e52276c4310dba13b2816c24120590df6370837ca02b15cc039901504323e3c37d50379a7603446bb5035824a127a819c1a1035604d2818c077043140be290839aa05b0fdc2908573070201cc01d82190e7a0e6a3bac7bf0ee940ae0d081ab027540a606f803d056e11a47d38faea04f1efc38a50258eee1c5e3ae87169717152c5c5502381fe058a810c52b0a823d5a1bcc35d0dc207341bc501f8dc240760e6837aa03716d41ad80b704c940661a786d506f53dbe0508f6f00aa00aa80bc38107e214841cb501580e63f1a809c5ef08de037408382830e231d2c38850119eae1b3c362500d8dc24032807c6570cba1b1210bc077042d1d2e3f9874aa01b13840e684eca017149c2918f50827b081471441398272068c09e500981ea116a162c3590589401e01a839700ca1bce379876ea00b00d41cb500385922e2a800c08107b93ffe3fd87429ffb08146ef471b8fee1c6a7fdc12502753fe62ea8ff79f221e4a7abc6670cca146a7a2ce2d040a3502057c57f0b9502ae0558011015d07ee0e781fa9717073c5c54f3b9d620fac7514db59eae3d146da8f3a9eaf3d5c1f683eb1ba13d5e7ab83f71b893fd61ae837c9fe714b432d85689fe3065406a4fef828a12d26dac3ef07d636d27f6c5b50ba93fae2da81e304cd105e27380c9082d3fa604083e09fcf14ac2bd85aa9fcb0d3434b4fe38086039c0154fe18246072417b813a9fbf198c0a383129fbb0d7c3398fdb8b721b127ecc60301ea0a427ebc5f30a3618d43144fc389f63f0c2cc4109854611c406e81089fab14dc02983a89fa708147e8c1db1f9f019c398c7310de71fd43794fcd8b7e179a7e5c2b3048a077a7e4c7cf0e653f1e01783f501a202727e2c6e50ed93f0e3e687f30f853f0601c824703bd1c4e0e181368dd71dcc375871302053efe052816b02ea06e27dec31d03713eee1cb85991f6b1dc43e7c7e70f9d1cf67da873c9f731bac3f186169f6f190c09682d88f0b1e147dac7f30ed93ece28a8501073d3ec623480df02113ebe29382b703bd3eb6321812d093d3eae0848fa98e6a1f4c3894fa78e6a1bac38981068e4b067c3dc87f70e493e9632a86590d893e8e2de85e69f4306940d182770d7a0b6a7cfc5bf04ed3e6e03f80a48b3713842764597871a3e6a167c54104160b3c02c81fc89e3166c27885969f3b04c409781b89f37161c04583de9f3319cc19140e781ce03940dc44998932191220bc5c9082d09d61b182749f2f139c2e4841a9edf05ac0ba80a1037203940e780a7005605ac0ba8f6e9f03074c7c04f9589ce105a3c0c7bf0f013e4e35785d50ff23e463fd87d48ef31fcc3c246e58dca1de23c5c3890f153e3e3f9873c8f0f1b9c3c347a38d6a1aec34b47a1824a06e23bdc6eb0f451b9e373877a8e7f1e243f387a08ddb1bb439f478b8a6a121c1cf427186c609c2376c6ed0f153e3630884a70ca11c1e3ed87069f17049c095802a9f13048408f802a86f70d741bd4b8b80ba07f21a0c341038a0dea1b6c35506d929c6074829094db29b417782e105da29c2536ca6d17160b8c5404a6d85ca0bc45364f879ad6091c7244f85848e36227c1c33317413e0607485f905213dfe0e18f7d824604ea0a5c14b029e0f827bccf791e160fdc77c4f7987de0fb47804f1b87ee3c6a7bac1cf0a120a240ff4ef59eea3de477a4f7b9b1a0a846d74f79855a0a5c76b4f75854a3dd27b9c2a51ee53dde1508e5e9deb3bd47bac2b305363b327b9c2b31cfd3bd676082a11de93dc602a8f6f80b206e27b6c2fb024604e27b5c045073d3da602181169a4700cc01e80391a453d9e124823f1ad5) (ReplayFast.packedGroup 6 0x16dc13251138076027a888d04503822d6480f8b80a14f134c853510f8ce60c9a886c1c30275442e2c58258a21302dc2da9020a14f2e045b38a131362429c5c1842f16fb2df45b750e78be618a25bec9b10172411480f8b5914262d9c04b81bd01aa1c1438d8b7d21ce2d2a5bec1bd208a407c5ac80b9012e0354381879316fa1a742d685b721b22c4c19e8ac9043643540d69040a1cf050c1988164a14f411480f8b59012e06f436690a721b2065487350a7812e441c5899045203e2d640de833d06622b245a5821b208206b486a85ad0b922dbc05c8b7d214e0352883d045203e2d6436681bd016e16d486e910320420cf4381858b15923ffc80d820f04a9441636f9084a20702dc06a5101a08a43fe36a9084a1fb15f411647a189ca1e8287dc1c10132436287cc111021a00aa87bc1850271439637090d0a13b131c84e90e4a1df025487750d38d9a434a87ac0f905be04e2879c27104ee170c1184b7d87fe0f1c2638b7ca1e31ce43bb50ef816e084406a901b21db3ffc38150eb8cc60f1c25a50e9817e1002873d0bb0ece1c840df90e596ce025c0b250e38dbe4342870c675098943460e490d08b4b169428d4133834a06bc09950df82460b6285ac5b32169437605b90d8a1b7010c05350d986da42dc06a50d78b6a434a86ac21b04e9434e85d90af0ba5434617f8ff4a19f091c6b850cd828e198c18a508182ca420406a50cb834a06bc09a50c98e421d427f8cff102c9431e2a081faa18b071c2cd50c3883a4032860c5b307fd41165c086d3208942fe7e48598a17b0eb420c85d78d7a12822e8c5d70d3a174285dc1bf21731b341b650b78e121d9a822d04509a62e02822d045170104de0918136a16b02e41ff50b38f8a1752858c3f11af54116509832b136206f42638b6716fa025c0a281650e3f1c7c38381cb0b361074215904501a942be3b487dea15b39ec2358e70a15716cc2ea50a98e161ef2853c7930e0542962df8274a147172413a509f8b6e099a82fce0d20bd42366a28d3f08d63522840c7070e3d41ce3bd8772a0b7044c09a437d86ba0df2822c0b916dd410e29f903b8a5615a2817c1c91fe91abe0cf86aea04303542e990158e161f7a803c5252119401629590689fdf0eb42504fdb8172035a7e9c09916cd3efe06082709f7716fc1394faf81ea180c1494fa1801e006c08b4f6f839e416a7a7c0431edd09be1b1826e8ffb010c7df47fb87023eea3fcc1cf213d1fde1b090448feb0d8c81d47f38702401a3f5c0331fa51f9e0e790808fc738347a744b189b612c23edc4db20e51f6612090148fa7199c7ed47cb86b6410a3e4c1cf20411f1e1c0902e8f830e0480242178aea085a3dfc4db1fdd1eee0d38fa08ed700f47d74109807e04221b7c35506dd09961ad826487a30e141e843a387060e8a1d4c38307510b1e1ac82c684cf0d6c13343cd870a0f32161c35905850dae1aa836a86d30d541b4436786aa0d9a1cbc381072d0e4e1c0839287370e041cd443f870e10fa1d2c38307490e9e1c183a687570e0c1d5443b870e10ea220c387088110f61c3843c896b136c25a43ff89be0ffa387c76b0e1d1da63b587688ea71dac3a9470b8ed61c2a0cfc7c1033d038e3e080e28e431f0439047918f821e423cbc7c10f2d1d763e087ba8e131f04384400d8eba003239cc75d0e711c063ae87008def1d7437b47b58f7e1ed237fc7bf0dfd1f163ed87d88e571fac39546ef8fd61bba3a6c7eb0e991eae3f587aa8f731fdc3dc47578fee1d5a396c7fb0e591be63fd86f88f6f1fec3db47938ff61e4a3aac7fb0ea91f0e3e987e28f671f4c3d947898fce1e2237ec7e70df91ec63fa87b08f371fd43cd44fb8fe613ea371c7f30dc51e763f9879c8d5f1ff4357472d8ff21aba29cc7cb0a711cae3e385388e531f2429c44fb8f8613ea393c7c509f5067e395819e8e471ca40cf470f8e5a067a386c727033d1be6391819e81c71c3c07146ef8e1a038a03cc6f900f10036377800c8dd31ba400646e38dc600327e5c51f1f9541fe0238483073d0c461ab831086270d5c189431586ae0c52259c4db0965123e26e848e89271374249449189ba1242200c4df08010f2e1c283ca879f0e141e743c9870a0f2283cc38920fd0c8e1af832289db1384276437d839a0df27b5c3891ed540d62729034a0b3074482c504986be4122828c38f20a1400e2a59002a06315d48185001871a4002804c60320113fa61c68fe89f83148c7e04fdf86ae3f7a7eac3831fa93ece0228fb29f3f0d8c7cf4f9986be3e62139c36304e509e61b182788837139c20d422b83a208aa117c1d1045d08b60e8822c873f0e241cf43e3871a0f8a1eec38d07b90f6e1c683da94e3074c538441589ce1052209c4e708251066273841885af0d8416b42db86c20b6a16ec36105b9114e1c7845286530d7c19441fd839e07f20fcc1cf03f107fe0e781fe84630744118428d83a60a32148c1d30521116e1c7845a88ab0e3c22a41f7839e07da251c4e50945128627284a0893f139424f42d586c20b5216cc36105b10d061af8340852b074c14a428f83a60a3a149c1d3052508ce0e8823287730e2c1dc43df871a0f7a1f0c38d07c111661c784588937139424d449d89ca12721bbc35d06ed0dd61ae8374898b138c262414b871a052a82bc38b20f1383e17e8e0ea09f0e3c827503f83a2)) (q (ReplayFast.packedGroup 6 0x1b2c1b742958e2e041a06dc27b01b614a42938cd681b732bc9078c5318d2036c323920923960adc2388041052a08d47d3876a852b02ac660815b0bda18547d840dba396036c233847123ce346a06dc041052a47ec06d82b703ba1cdc8138ce302b6042a8dac0190151338e1af8361241a0a3206dd1fb0082036c67191b4a41b004c01080a699c70d7c1b082ab19c547ee9068c8a852b48241af8361052a17a4147429586c20d7418382b7008208048fd40db81b60a52671d1c519c54856010828ca4130d7c1b092089f4f3e9c6605213991608146174fa788d2037c7d352118bda185a907c35f06c24522906c203194d482e287828ea4130a3c2fc8ccea40f091c0ed51f18f0e0f328f4d1f103b9322e8f48c8aa40b17847f3429581be0d7c1b091cb052a17e468d520384ba094c2be82328f030d841b18f910416329a393c7810e4d48067c78218a3bb0d7c1b08363045a477411551a3a3461d0c3e5508788e2421a8ffc03d040e463a8fec5f701d611fc82351fb83ba3ee439a51f9a26e07728fbc05100d147d6147828d0a1233e600d81fe99af0d7c1b08cf9238a335a8f9c07f046547c639b8775072d47b68f68396a3df161c0458232a3db1ddc37b8068a3c347840ed51e98362069c1b0836323d23e428f5c00f073d47a6105813aa3cf0d7c1b091c4a3cb1dec3bf51e38a4e0a840ee51e18e6201a28efc6e30de201a28eec507003207fa7f4c57b1fd1476e00c80a6a3b314bc83f51d78806165a8eac4b71fd1474e03b8575079d474603a809ea39f0d7c1b1857d20f2004411951cd8a6a4732309c7350f86184a8e6c4811ed5472e1af836101ea180c14a51c98a5e3daa37ec6fd013946f61af83632379471e1af836321f9420e0838615a10618528e2c5f9051d1bf637e8732a38717dc8e0c52d0c5146fe0c18f68a37b01fc11551bb807a46d28dcc649038d46de2f880e1087d1ade35b86bf0cbd46d67d381dca367077c8d8c615235f1f0c39a51ad8bde18528d5ca6705ce2d428d4c1b1034e04ea8d3c5f720a146960d881a70269468e2da85d2a3431b3486cc1c121b1467e87881daa33b07440e78272a233180488c519b8c5e09f417282c2970300ac7a38b80a333025c0de8164a32f187c313903883df09d413b821f03de146a8cac59b034a3e528c9c1c906e9464601982070a4e0ab48c7c0690e6207728c6c6f30729462e36786230cbd42de85b836ea3130d1c82051858c6204741634301860246128c3c5290731461636d8ff49fc701fc0e88fe2a30718bc1635181848e35da8bfc09b1b0d45f675d82471b0945ee09684a29f0b3e1475f51798c5a1932077c0f301de06e27aecf5d1bb20fb47a651778886126a8bac00f003202b28b9c9dd0842302a8b8c35f029a06e289ec0c70b7a44f28b7c14d064d42262e480c9083118468448610a2db35e411c8e44a237047488d516b865e433610890cca2d3452477a5165862a45941b65167862a45963ab8760a2c701fc8b0c57d045d44b61a4912ca2bf198c0a387550629456e8ad89dca2bb0534824515b984e10945fd49b785c226da8acc5f90c51455e0e0901b0d9a3ffc3af836ea2ab05148114e078cc6381a7f8c1bd0e121c847f85135829a44d28a9c0c503e609da8a8c10f022a00aa897d12f01a9450e2e49142a29f09c40d782dca29b0a846a4514b84fa3f7a8a4c0e90519451e09684a0a28b3d1c13b5143819209da703c2112036381c18a511b8c620b12880c417207e26c2851c13b027204547c4509d812a4082822c70f0f313f5e17a8ff516b31acc35a8b588eb71c843ad4e078eae1d125c1c04301492e0610e827496df04947f74b67828a12ca5a5c1eb04e609c435e8b4a96b307ac13b8b4b835e0b6a589c21b13630324851471f813a1c043bb41c793622d9c589842517062e0438f81c709d92b26022907894270d7c88d48d79e66381c2388f1e8e3f26c4589841d16ce10942108b8317022dbc36e85bd0e3e02ac46ac5a70bcd1c7e4d88b1322022d9c2128b8308422dbc2de8b81099e138436e8b591426411446b88d50e3e0cf41988ac91696169c1af866b04b61b1434b82230ab23f5a38fcb13136244045b38b81084a2e0c36e8a13012e2d640df871f213945067c4813a9e773cec748513f89fe143c314428784420a1a89ec3b1083144ee3338230a2230db4853c1651fa71c843b34cbf81720352589c9b1214e411446b88d522022d645898ac9197e32ec742833d065e284c5a5814d0cd641048248fd300fe4444117913b0b7e1b447e686c50bfa14f483d513ba14e2c4c564910116b24114742833d14260cbc5a5814d208244445c18b670b223ac489cc52b0b5544de8788398a22315f4883c2451d613f4e8538ac91fa63602589cb13214e2e04850c6d321892df60e181889627284c8808b591362444485390451d0a0cc45a590a1011e2df4589821b208206b413a85ad0b7e17245c18b6f0d9a02e406a87090fba17525bec9b11426429c850808f17021b4c8838b830b4e179c2de8b7ca143429c50990a11b010a1e143802aa26b086c8205133824a1282898c29321bd44be38387228f2b1ee43ca512d829a4102895c59922531c043e85127878e44963c983fea14f429c5c051238436094a890c2111c89447e1f68e96a23b18ec362511b8cde0c9488cc5fd0d89445e36f837aa22b) (ReplayFast.packedGroup 6 0x21c99e534785363bb29a2ced305423cb2708c54307712e961f68e10944b17e41484a1194222d5c5d2833514494d0e3658bd2a6831aec125832526793f460198fd0a67f00cc7e781d6a67b1604119532b8bf24caa853c1d104ad2d2612c8325046528760df833b214e4c92508ca1d14220cc45a44a1d86760cb450e533b8afe0f7a99cc07d00f606e299bc045014943ce36186c104d609b48795335a03202aa7dec6c30d824ca49878fbc863303c418c828ca6671604117533181d649da997c27d22354cb604381b8a6573f5c24453298b0208b28a7c1d1039e074c8a7532786764552992c1bf06760daa991c1cf04194c76284850f0b952b0e55f83c715852ae699189eb06622ae27b7c6c30d761b0435e906d1ede07440e9931ca6470cec19689ee82530b6416b812903f54c860aa822ea63b4c7416e531f83420dea811c143066a408a98ec1ab06514c6e2c09278a52314ec2b451e78aee16aa794c3ad262917162e292909e433ca48f38f209c37386c22f8e10a63307341805317871e0e2c24d4fd783a60e3c301851a8f770bd47eb81eb0f75227644d889d0a35194e22290348c9f194c34d864ea62b111424d5313839613b2988c0cb0371049e250812709354c3e041822ea61b13140d584a2a6173ebc2445309862e08b2983c1cd09d904b609682dca60b13ec3785303823a123a093c12708b14c060d582dca1e743cc0dc52ff875a172a7bcc0f1037136667bc8d9f1b2a0fac6cc52fd93fe0cec56352fb87d61f1a16dc12d05b54be602081dc82d301040b452f78f721d8297ac0ef08b105a68cf92ba82cf059c0c58168a5e711e48df52f180020e5a4d9c9b305ca2692977c05903f94bb604080a8a5d7055c19452e980ba07ea973c6f500d5019e0278066a1e706b48798270a5b34b6456982e115c54b961f587c0a5c3003c97052e3808604d2970c07d02de02b296fc1cb0b354b763b686e5075143ce18e808721e54b6e18e8230a5b30b941778acaa59710142cb92caa5af135405552d58b9210ca969c18701554b46077845a8e2307ac38852cf880a165a033c03500ce1bcc3e052cd9b4e0fac6d151e787da36b27afc18323cd37767a88f5f07da3772965c5cb1f7e0f7a843c0ed05210a8e1519086a59315c43fd52c7803208ba962c26b04593d3e0e78f4e970346745c041efa07207ba3fdc5210ff548a601c9228a34716d48d151ff855647fa86bc6cd21ad43760e090dca0270a8c80952c388d64ada952c53b254948e62949238a40f00e490352578076495a66bc52119ad43ae0a390ea9fd70d6c7f552bb8a524aea960c6df1fe94afe19e90ba8177117405d471182461c4291bc5bd246d34a60208d28a26b0d1c89a52bd83963fea8b1c24f22c5469e23f91a6a27b10b489e52bb80820e5a7d8c4691f614ae62368398a56f14941cc52b5896e0f82959d0f304554ac60c28116a55f039c08b51478c86451a956c53b0a7a1b12955c07f00f609d2954c021002605f4053505b8386416a953c6bd0d76181483652a58aee14ac28d52a380ae06e2950ceaf1a8a03446c24fab81ba3eaa94fd29f053e0adc776529f9c2e0a846fd529d9e720a8476c529ba09a3dc40fe5299a2320a4a94bc4dd18414a561968331141d0ae613e82b8a527161c04584cd07c14a462e0851aa51f1aec7ca44018172108c2d98400a4ab022425f83e0a473010492a504f80fe08c237dc6db247102ee231846f08da33ec8278cf0813b02e405d86fb01393ec601e82b71f614a3624691b6a517060403f824b17054a2606e829f20cd3eae01e8fab03b946ae8d58b3ca50f00041cc5285883e2a4a941c4e509ce32d482b8c8ea50303a408b527f8a6a3daa93ec03d020d49ee0c080aaa3f301048fc527980fe08ba93bc1811ed1463e027918ea4eb11dc82752738042045a3f5c04f0fd549b627084e324d949c61fe925aa4df1214669526d830a135a935c779079949a62be8230a48f11e49235045a08a0ffa933c79707fd340e27284e71926415c6815265808e41e2931c03903bd49862fc925f81d20a4a92ec2c91f0148262949208a4b7014c29b83a69f6317b47d846e98ef61ba292cc53320fd495e1f6839aa4ab0e6c8789208852b0a543bb40bd8bf20a4a05dc0bb017a1b8a929c31706a54946020919f0735445605f9114a49f06cc0d4813aa49b129c3d8876ea4971b342d981c108464926859836e86d31b341b450b3a1661d92923c4e509c64912827c5f7209d49160758454a4870e647dccfb90ee540261c79008a4830adc0ee523f8af60f6a91ec4ef073148ee6ae8deb07da37a291cc1c906063fd291bc42d08311c4617d82da850b03742f782a3020e1c441424f7585923dd414852358a82487a919c2470ed548a61219228a4630c5c164828ca45b0acc12181de9f6348b47d8522f8afa16aa916d0270fca185a915c50903f948a6158815d1f56077a913c58707c148961a8825ca44701d41f7809c829f053c26243cd80ea15c41e6522180a20e9a90fc2c903f948763358696879b0fbc1e6521b85920a4290cc1250939485e1fb8396a2f7190c8bd52098082077a694c039006634a28f3c043022e472e01080aca22312dc828464d8d960dac634864c9f4f00840544d1b8e961cba671c1bf22211c760b286510fd21c7266bc3eb0ae21662005c00b050931a63b487f08c2b))) (q (q (ReplayFast.packedGroup 6 0x60c5c144f98ef24fe428e94030a02501427c91110d561a7c26e8f8c89f313e43fd540b8ae608ec3fd501788e20adc08242818bde0a841404c658a3a502c01a87c12806405c632540b989a010480b540988f24142888c45d08d6345c8888d0aa80f11e48885405a5761ddc39c876b18d5500e232940298cb0fcc1f28c64a8070e64839940098cb13fc2958c651a1e475468c540189b613742f6843a8f8f136c26e84650bda1f1c839843aa7ff129c02887af0dca0e929fec4dd08c6129c9fa879d0f5d4fee03d80811f294fe626f84db0ae20f229fbc07507954fd626d84dd01be10f29f9c63720694fc602883a4850717c414153ef8976116422a93ed8c7644ca9f5c42316d54fa699491ef1f294f9e1b086390d8916962cf85a4a44f022c91353e58aae153428d4fa780263e9a9f1c015004602a27b8cf7103fd4f869f08991013625da9f0c097013227aa9efc63f094144ee1c784471e8d0c7e18f913aa79716fc7cf93cb04e54f7688c828ea7b70d3480f53d9886a12ca8d9c52723654f5e00c80c103fa3e7a9eac24b01554f4e0a29198a7a317fc2fd86c4a79f18ec36285ff09454f360608274a7970304118475b84fa1d6a2fac5f50be61b128bcc1c10d9645e41b753c98cd60ca284ec1bd2139427e36b8fcc817f02fc84f46358c6a18cc28d535f8b424d7a2e9c5b30846174a85bc1c1216d4f1e7888f1508ca3bfa9e2c2fd0fed4f0e31b93c1875a3fbc0d78418a16f42dc06b427f84fe0b129dfc5530aba3d5a7f5c3ad21111d0e36480b71fda1d0c7f553bd86064af29ddc6a90ba94ece01183e088a311ec1cf406d8c6e1282035c45109890006036800100d54e9e0688d8884f3073c13c539183824e9a7d4c1c106d93e0e85b80d482033ea40804b459f062d14560832d15b12d1619c832f16893e0e56e8f8316a14e3e9d99391271d4ee621191a0a6d7074c08f812326d54ede2c183da83271d8c3af874f0eaa064c16253b5869a43fa9d7c54f0ab23d5a9a1c6bb0d62179a8b2c5570a9a3d5a132c12305b9062e19782110d9a16d40c58265031e06548b2418b8e8a3ffc3ab875f062a062c85c47498f2e1d22085c1cb0db2166a082c10b000a041298ac3030c514ba65bb8b511356492c5b452c58a56141c2bc900f0ad14b0e2389136a57300c495c4fb18a4e3ec2903c6c9268543a631d93148b6f16dc874515d8b024b12867c0352585411629192068ca718ec32942db8c860b6a7a0c54b25d102761a4915c80e301c404e4db589be411238ac0df0e29367e73e8e7107ee35da6cdcdb51e820fc41fa83e71b6536566cf8d9b07e20fd46ca4d9b9b360fdc77d4d9f9e1a3c041f98d9e9f0f17241c693af26753be67da83929b5b0f9c77c4d6d9ada36b272cd3ab1f0e08e46c34dd1a19e396411c8dd0a7674e3c7b3c46b08da37ca6b6cf671ad94ec62bf83daa7032b6c9c089f29e834ec41f483f31e814ec66dd83e51b954ebe01190389adb091c11d8d6c9c3b14ec2e54e0da26e3a423f1c7e31c1a11b422f8e1c9ca708e472951e98a5201048f4508b977a0cf451446198a4a00fc238908b0c314a165559285151539668678e58a75b06fc9bb53a5a74a0b9c1798b9c8a8b15140fc53a9a7524df29bbd37726f9433e11d90cea75708ec7c353a9a15e173a9d3d37721714e965ea82eb17114dde8579376a74714cc8f35137a41214a4020913695970bcc1758aca9a6b081c69a506781be119c83353a1a41243c495d539f87620f0a9cec03300ca1cc40ef539b8a4e3afa9ccc54503f54e5e75f84711be14e5629385291d314e4e2f78616a7233af42388deea71f3a6474a846f1bd1472e00991caa71b35141028e30a7173ac411d8e469cab0cc472a4fcf804e074c19181589ecb09ac9994f6380663f3c0ee40af881a02ba6acc45f08d635627a8cf631e9a3d442308f489ec73d9422f846b1ec53d967b284651ec138ae028804f1c5542fe12390be9367180c4d953898a4607729c2c2471b014e0e9c29382a70f0f9c1f88e8ea70b091411b8e48847b08f47b38e48a707391411d8e88a1671b3485990ba9cab050c6714dad9b5a08e472a538186620cf456b464f8d96193c1b7537f81de1152056c015004602b29bec6cd06dd4dee6c28e951d4e0fb49bcc52902d10b0e31782c2a6ef1b342e945cf8d9a173a9bad0af21714dce3518314a6430c8c9909048a6e30e2c1c483c2a6df03d4244536d84360d1c12a536381d61812204c1cb0d6a1af420452ff8a864bfa8aac14326c51d6e19a8fdf0eb645529b5c2910a2a3e229b4c6b50b36131c9a4408d835606bc0468f88a69315fc20283da9efb072c17d8f7c8d831b0c360858104664d2404181b88327064c18952f781f204e2875d2f721d5499e93387668c9f31a43274f79851a00847bc4dc5878e37129b3c1d104a54d967d7917aa6c746645e14f79851a006c7bc5361884230228bccc6922f1385e1588e16a6bf16a428d4f7981963de24e0c3ad228d26de091907c936703d422c49a3934626cc4e049a3936e0bbc17489a2936f26dc0e3535d823a067a9adc39f07854d662e5935788564b7a204d1330812166a794c6bd1e5217129aac0150046029a9a9c43307854d461d8805ea3b7003c8ed534fa41a0a4a986c6bb0d7a4c327bcc6c30d8203b47bc534d84fa3b329a5c22101194c2e05e930aa693) (ReplayFast.packedGroup 6 0x2e647c08cd504fa2edc394c1570cea0c92355c30306ed1a9e19d8bd10c36188498a83768a3b0f541d784c189ba136c2668c1a889334642338cf687ab107496f43af883a0ebc0d281af07aa11242cd84db184a115e31b8fee88930ebc0d7845d00f2191c29690e71fdd0f561d783d50892115c20e844b096e104a251cc690c95115e1ea841d075e11244ea844b8d7212542074449836a06bc26c841d0d8a0eb425184c108250f561d781af0d7a104425043c99316109455543af883a0ebc1d68418876f17d42fb85f30362127a189c0790a6214d41898d0f07ca33da1d7c6bd16dd0c4e1f383f119d5066e35a86b32781038e284850d076e1d1a03cc7590336334426e841d01c60c4c1ea845d00f20f241d68457075e30843078b78875f0eb422784170ace3d042b384dd16622a7c7078b9903c6323203cccd103360c4c1ea844f01c61074394841d19a2066c18983d5089e038c03c84dd07160eb41d7895b0a72103c7ca85bd0d56307a1eac0e3033613741e483ad099630321e4c41d07860c4e071819b00f2137420e838906260f2428e83ad0762256c606844b08920e7401585c507aa030c7ca451d8712137428e847518191476226844312a21d1a1e4c31319a2137c26e83bd0792312468b851d1a010f2626e831319a20ef426f83c90f3e500462293ff19fd0f2626e8313076b1ec425343138626334403c819b01c60ed41c4841d077a104c20a86bd079206bc7f780e30b7a13743538c1e87b31ad420943c989ba20ac4eb83ad089a1d1a189ccd100f241fc18943b588ba0e7c02384b706270c4c23784691a2d0c4e641846118fd038e59983b5077a137c03c819b09ba30144a28947154a136c29c8b9b089a146c2b580e31a0231246858051074a1df43c483c9042a0f9c64e857d1a3d038e26f8947128a01e426e8c05033633441da83d917fe038c83f831281c7137c03c819b09ba30144a28947076a0f645ff8cd108de038a3c3c047073d038e26f8947128a01e426e8c0503360ed455283d9077a3dac83f8c5118f231ec1f480e300a21e1c1d24b9b898a06ac1de849c87b30e741de83d8954b066c25b8aa49667137426f907718092a961da83bd09be137490c8c04876b137c0cd8cd109962ffc1da844f889e11ac23084b719dd113e6798465096e345a1dac3b509be01e40cd841d078614fc26e8c05128e2514552844d0a36125424b84d917ba04d40d38b32876b137c26e8c0503362a9422784cb076a004426681169667273c3e9842518110ed626e84df180a066c552844f128a251c20e83c3076a00ac021853f00f2113428d8cd109962ffc5ee8d9b0b422dac57981d50c1e2a4c2b38c0a954b137c6688079033610741e1853f09ba30142658bff128a251c29c84c50356127c31b8c0b0c1e2daa1ecc44321d245dc24e86b90c7e06ac7c5851b07b213123a3c5c5082610641e981af27be146a223c1ab035e4a3c262440f835a103c262419b89be136c26e841d088e1d1c60d8c070336275624e849b035e1af420c47c789b6137460d86bd20691d1e3e384dd09b61d1c36e8c1d17da10944ea47c7888e40d420e86b325bd1e6e7e9836a8edf4ecc28d4759883a1caa3a9c6d326ad1d1e26e84db09be4d5c6014447883a111c395c6d325bd111e26d896509be301c26e8c1b071e01e420e819b228e42245cd8b330e5630442238f29082610640d78085018e4f7c4ec83e1005607fc5fa84250af60e746118565154a078c64883f119291cae26d841d19a22fd43958c23084a2762395c4df09b6301c26e8c1b0b7a4f0c612860f16f51ca620984150d761c760d684c48ddf109449746ab93ae1a9e2128bee8ce319a4262463b82ae43822c6d30d082514e633686710a351476028940123ca0e9227cc525280510a629e863b0a35109e02283d18102029a1e5c475073d000e26f84db00050c4e624846f18550a0601d80e30f0a0e5a133c4cd17e9085626f84db00ee15d41e8419b89be136c26e8c1b075a301a0cbc5070b5505a64d98cda80f314bc03c8cb080071df437287890eda0f2c001839681c7137c26d93f680f3334428084ff0a5631943b687770ef21ce403c8c4d07e24fe402087c7187e311425b91d5281230a49198c2a80f31dbc3cd84df199a0fc4214842701a21db43bc93f90a3a00d4a01850109fe01e4030816923d208d411d82b701c6318462e8c5081c7099c63d91d518fd01e601a87770e723f2c3b987b30e2e1474355819703221a7c26e807908e20adc8ff8619202e129c38e407989ba1db437284df074a1de49fc851d006a500c3b987b30f861ddc37b83810a02065c0cd819d0dde46440348201040a08542f7940b18ce01e437180e309f208d463682679f1a020403f8c9a842b1d6426e86e509be0e9439c8fcb0e960e0428e86ad0d561a9c0cb819b042a0a84904823b0b1a0c5427d82810a721d4c16342158e8e067435682670eb2137437284df074a1ce47e5877927f21474a018f8f07021a9c0cb819b06261ca427c80e3001a01e42b9821489f31fbc27c47298d5a1aac0cb819b033a08ec2c6807909f61b8c07187288ddf1fa426e86e509be0e943bc93f90a3a00d4a0186f70702140435686ab032e066c8c880690402081439584f9046a163427d85ef0dde00340378c671f1a31b66308c5da80e3172633cc7918e231b48018c669f1b)) (q (ReplayFast.packedGroup 6 0xd3c1ba51ff84164f2a8fcc0250a221aec335823104e906de014801f004a144428593cb046205640fe90a5034a06dc0d78ff505a209ba8cfc34d04b945c636a8343263e41228b3c6d521a11e5686087950f7d445e48b90ef1216445c6e2c817120e10842188dc4a23b117c6e34dc5920e205c0128017071a42842638845014e244c04b8dc48ba7108c05c83ed07ee43047fb85d2a22f43bc88b8913098e10cc9b85117a1de242c48b8817004a0e2400b838d071e133c48784d3120e029c4229111878e025c884cdc71b92117c6d950ef8b920e2c1c680c9083543a61c5838f2431439e2de84129f2f03247cb50e187da2492862c2fd026d42ee0e19170a12f072436f908385ee3fd2787cf0f054a3cb281ec2b318b93fbe344867d0d893f4e9e884589f1b0d148474f8b85ee41aa7b0c15526953d362bb85790d893ca699c93109e0f14a47044eeda072146c2be82749dd318e48c54373a2864cec774431f863e0dcc3624eeb87d63c1a774c59704e53b8e36c90c49daf17dc22c4ed38c36188428d4e098082467c1cc48d791ae3b4c700846b1c113b4e236846f1e45387e8a185969c371b5490e4e119dfa11847814dd99bb2117c6ea4dd38e8e374c2328dda9bff16141924dfb896e122266dc57d19b537de2108bc89a9f10845494d3584ba01fc12a4d1b8b4e095238ac4630e29002e185800b0431336e934822d010609da66ac52923f132767a08b8b13623edc82b4c9b8b7a384264aceb31d5e11ac7484c918a82323259cc2eb1671323609192ee820b425c082423d865608f481e4c73848a090c6c3412d8c8604b2636ce6d053e37ca350c6a120ad319e23b8c668f4b155c31a4783a44e26c41ee44bd810a101c1ee43a9897a4eda1c3c1fd1f22015413a400d87ee398400683f5078247646fd410387f612b41ed400d801a31cc1dd8e62801b0034636847508ba0fd415b92330e6a1f0c646851f242100366368475090211747788eef1a9e037c1c3803700a212343d284f707521e0c38b86f7001a040c04880648f4b037c01b8051091a10fc64887a498e70fd47334c6d98da004c638c52f073d31b663983f518e20f047748523048e31b2648c7170dee040c04b806498e331c41fa83ef192931ce6398c7107ea0fbc2318c91192b31941e08ee299230fd4646c3c11dd131c61fa83ef0a1e14041cf801118e631c423183c11dc64ad47744c7387ea0f047754c718a020e7c008850f07ea0fbc291824707823b8c95a8ee918db037c81492291dda1a4c7694c678bee319625b845898c30a8415982b71bed317662e829f05623b5a62ece09053637fa62bc639278931462528650986f0bfc8c94c25837a025c88446ab8db61aaa610d3651f6d08ae11580c327d1307625b91a69837143c22c4c0b869a0dea604c4e52239301e1a6911697db14c42d54bb78676071a188c14306210ede0e283b6973717b406f9082973312040c7c535073d0366293922c81a7034c0c780d896671b243b187650fd21f149dd8650966302e49dc4aa5866242ec0a1916686ef1b7c1bb4a9f869a464a544c0c927a24bd2543c22b01064cb24eac203040a34ea4adcd351c4925460de90ee8f8f12e422947b98a0e143c14981288507038468d82828f53074472c888a8e8f117c2358dd68e3f141c27f85688d8f142c28185688d4f1434282856884f3074413c46a19f5a2e2a34dd1471e820b6a312c3630dba16fc362461d8c721fda2f9c5f31c3e3d342338f608be7386c23684631e9116362b985988a7302543f9451d8e3e1f0226cc045014d12ce0e581348897068c54584cf150a06c40d781ab09a6278c3d08a870896131c544444b8d8e068c08c8145089612945458a8f0b360514350869f0d3210c42158a8d130e2a0c0de80b90e1e1ef43cc84b3080210d421b83a1150e18dc24d444b8d361a6421b848f0966111e3dc87a8881f189430e851a87ab0d8c2e386c480f31d6403c40e3812e2f6a03cc0e300f2137c26e8c0507aa0494207849f0be618dc8e0440f81c601e41ea85f72382137c07185611812273c2128bdc87ab137c26d84cb180d0ede1a59116875f136c2668c068627049484840e381c60c4c20e819a8627137418980e317de1b4435343138da6038e03c841d07aa103c07185f70be60c4c1d78447093d0ebe03c85f709b21f1c1db40e380f214b40714313883a147420784b7075d038e20e840f0a3a112c1ea831309b2038c4a88443075d112e1c7838d07161632071c5c501c61d1c29c851b07a63e540da844b0d89147620783d5062601e426d841d182211dc1d7440f86260f5426e8c0d09b6132c60d43af875a2752189c41d25be136c26e83af1836117403c84d9083a19a4266868f17de1474189895b1f2a104c0da840f0bea411c009920d073e366a4adc4dd09b6306c5f78313099a28fc03c868f08ba19a44ad895d083a17142fb8b79098a03fc0a98a9f237e1e2c6cd451d80f214b428e46a7983e10944eb451d89b613741d78c1b00f21474323845d0d4e12fc5f784cd147e1a3c3348aa5153e1e2c8ac8325176e2de419a8ce507e2339a552c4db09ba0ebc60d84cd147e03fc5bc4a9f80f2321c1fa83f118a2473463a46a78d2601e228ec0790d260f5426e83af0a3a28fc5bc80ff252e117403c86a718e62a7c70780e91ed2275c61b80d118ad2a7e26d84dd1836) (ReplayFast.packedGroup 6 0x20f44398d9880a7230400f894d0a7221b41c6864712a6014c34684d3098e4d5c428894f124a208c49e8097078e0adc6b04053a626140c28a86290052246c1488f7d0d8d007e4898185003e133c42e401f8a72121410c88c1003e142c31d8365036e3f840ff805305fe14540148291003e142c1b281b703fe388c39e84cf10ed1cf61028d3880a71454014829107120e2c1c6838f0ea2192471b8ec31b163b1c7628ec900a614dc39e848d25b91d4628a802905223b3448d82e511cd18ee0c280f906560dd417786cb037e0dac45d876684330864489863b05fa133c4b8463b830a21f41ba80f905be0cac3a88855037e18ec3b0c71b0ec20d9a31dc38d071e41d445688fd0c7625623a8c37506560e341c78751223620fc0df83670ece1c8483a88ad11b218ec474475186ea1d4445dc7210656133c265885d12ce22b60df814502c521f628a801f0a160d9417f82f7060606dc43e81fd14e223cc45d81e31c45086629c88c10a2a00a4456829104323ba44b142198d26086239ec52924ad086628a802905260c5c1848389071a0e3c10c88e3091a3d6c6eb8e5b0e7a3d2a471c38907160e347aa8dc31e72395c39ec07507da00e429482390aea1cf41cd421987120e2c1c682190a4e0ab47828d971c9e3bdc03a9257047215d439ed2010ed9086624682ad07120e341c78f091b3a394477e807507da08e42ba82190e7a4aea456c53907160e3c48b88e3090a246c15688ac92370e2c1c78eef091a3b8248bc53907120e3448984850d2a24a46cc82ad1dce364c1f68edc92271a4c83248e387160e3c41e82ab115b3b142468ec8907b0e2c1c78dfd091a37e229cc8c1115a061429c90e9119114e628a8029004a005c29c829126d620f483e88d0907b0bf417d86c72626234229cc38d071e243c41e88e3091a36447728d4b0a5244dc1f680510a71238e1c5838d11c63b7a487c38907160e3c76d848d1db1242e1038cd4915b1a4c46088ac920f025467148e39b1e0fb446248c188ba00a41c48017071e1a4c95887e2915b419446348a99ba636e244ec52925f10b5e31c82d691330a94904444189ba136c22048958a524942448c6ab06e914667ae85191e7e0fbc6dc488d867643fc1ba487385fa0a42436c029002e4ac228cc3eb0a31201e0db822e8a330fdc6e444af8d2612220f2c2fb052105969b8816503ca351428c84ae8adb148497244af87123a5401a8201003e142c10382051cf638c4257921f1cd114662f0881b10da3aea257c38f1d6a17c41c48e950a161b1c7f986471d7a1194162c2a1200d0796162937103ca10c449841e5858a0594874820126e2107436389370ada1bec28c88df06ea38c417381e503c643bc21588b4858b0e249b88503004a144400b838d071e3a5475a8ea710da0fb475d8d850bc216ac34780a7046a3af481481831bdd05969b882c50aca201c2578164908b14a40ed44af8a0614441c4838f1d2a3ad44368ebb0b561a3c11a8ebd272a21120b2c5650ace1074498893908561b24439891f09be206c43d8025002e134c36984c71092029c49684af06ea07346058164895f0e341c783551d6a3a9c2578f9290f716d42d988ad21de247a439c62b0c5a4c5c494486d87120e3474a83eb1d4d21a67e28398900f0b142b29371126e00941c48017071a25bc215894b1d2a3a9c1f683c71b0a25ac26480a68d63148412085951f6a1f021bfc6b90d62197a162d371058a0dfc36386fb06ea15b443682e110d115b63639371106e315c21990ef1c310dfe1bf9370858b0b141bfc43110ed0b16363887b0df60dd4403842b10ed0796366837f0382492c9be891f1282238c3b18765023a18c43d5874f0f8a124424782c7058a17542e8925b03ca17c42b6858f0e4d201e439924b100d21162328e08906f048c17e907c90671ae434b4817811e202e2c593aa876f009400b84d3014d0dd640b891706ea134c1db4375922e131c48981b706ea246c4548817016e134c2678907108a243c21281bd028a0354382871b02c203fc46043b7920e025c4224375922e0dd46e2890a86eb0e2c1c685bd085e104a0dbd11706ea0edc80c81b68683318462e41b7836e0d0437d86c686830bfc28a82bb00520a440128511002e45c48c98a9f0d2a08c441b80a51cb106de15d81b72032438c41941b78dbe007c288850b040207f41a093b5036d0ede1ba83b7222d1c7616881fc876f1b5480c883f0392420a1bad11710160dd41db815b036e43bc36a908506560d0c0de85150a061444285889d128e240c4b780950172108c0a1908086ef1b5481741b7804a14440db92c106ee06941a18231214906de28a80290a2206dc3dd829122e247fa0dbc6d5004a14441c6838f111a0dec1a18681046206dc38e90a4911b16fc1b181a5035247e47cf86c505a21462405d3b5222d0ede0ad837521de009400b9307014e4f6c0b2c4cf098e140c2888389071a0e3c2d581651122226444a91111119059626784c707120e341c7809502ca25ac4a5893712aa0f1c8844165812a133c26381bd076e1644496891f028a02e421180d50e0a1c6c0b2833f11890ede1c4838f1b760edc6ec8924876f0e246dd838d1b960e3c6ec894f078e24f21bac82d06ea0edc2698802876f202c80f80250a22005c0ad80a506861a541188e5886eb4f6c4164341876e0d049e541c5838a)))) (q (q (q (ReplayFast.packedGroup 6 0x1a54406487386d621fc436c1d11cb1219e7298da890bb0a7c0af480d90ba0dac43f880d10c707448b6480da7c60dae406935506d521862c590a686d70dac2d390a69073169c9aa90a6901b0d4442c836b86d6203441c436b90aa0dac452485583a607441a3832286d722c442a88a711420cec0df88b70d9a21841b587670e42408c26788ae90c3215445381cf05de0b8445c8c571145203642e835110aa229c45b880d0d9a3ea43b287c503a209542c585d1084a22aa42ec855114e074c0e8832b0646229419688a090b3074468d485583a6073c42a8f8b1145215637d886110b2215445281d303a222e442e88a104fa0b947668ec11c9a1a441a68ecb047621fa42ec1c905fe2174450486190aa2294450833510c1216642c8861a03220e242cc6d503923fd445081c910b20bfc42ec86703aa21fc60386a690b3228415b88a102b6215445281d3004e073c00a8859022e0c0c62b88a304fa0ab46fa4859899e22c242ac1d303a20d0c19147e382ae1f8a428c5c9267521362c29278909316cc2e9483f830620f604090da905b41bc54c46eb807e1baa414cead1d6640a46f646eb8dd60e62412d0db2129208e97180a6903f3ddc745481b854246ca403c0350ff5200e0df81bd137d1f8e0e981d10cea0ca23a8c1bf037a2052391d35526cd18766bf8e8f07ee3aa22e9c6cd249106de31881b689db27544ad43b78c1e0bbc8bc438f806a47b21c6c66b068e418a1bacddd1b9a3d0c1f78dbc836f10dc98141658392301a0a7c1cd18150096721823b1cf9007e72182391aed005e0b283b7003e1c8c874861d12de005c4b884a50ea2254a00bc025002e159c43b882d014e13b40db84dd071a0e3c0c381710ba61aac47683750c621b340e082e706de1d8c3af874f0e5a446c330827b029e0c944b3866312051d46012801709aa029a391c01f004a005c05384d5076e254c1db90e90c3a12942b089708d8f39c473a83eb1cf918ee9bc8e708c3b0edc4ae45d3830605f486243b7876e007a1ecce1108d6117c789438b8386414c0c44389a056412210cc4850271014e2358e92803f08641c583890d2a0f6410c88d10716007c14d8052836f0d541ad81b71169140e36685d489db16cc2da894721de22d21c5c3d912610e261c4838b071e13b4363875107de1f8c6db44ed87160e3c31d850307da37542468dc087b3086498981cb003e09ec26986d3098e133c9ab859b083a1c8c27683d9104620a440f83c70ea2200c1fb868f0a0513b610c8389071e174c40389430c3a24f21ecc4cf09a60e241c7809709da0f6442848078432007c2e983c7129e230434980530536232a391c4dd126e206c4968849124a247c43d81bd028a10dc25280b91272383c46f8359023a1c8c38787c50f7a2d9c34c85d490071d441c6838f086e11ac7ad47e3891a36c23a8c38907160e341c787508d8f0fdc1f585d28c770e241c5838f1e92123479b461d886e23046db868f07d637622e9c38b071a0e3c6df848d1b8d14560a283c718b636d210cd0e912ba08642698854843308644ae43d98d2621b43f1421987160e349898961104a24a410c894126ae10ac1ec4219884606f404b80b901aa1c0c263879312b20f1c860402987da3caa00fd0e90432007c01488548a233cc422f8f228053134c4ae401f8432007c2768931003e0864276885d09aa00a425289528053007c10c84ed10ba133426a8389071e254c4b88967086e1aac1ba856112de1444416802907de0fac6db4029884a07042668967078e251c87788b5016e16d43668515005240848d1937707da078416f890f0c3a0a42288c389071a0e3c79e8dc707ee11ac7ac868f118d13b61c4838d071e133c36984d3098e21444248859094a072c21b886309da4d5c355880310c221341ba83c70d9a3cf42e98dc68a070e2c1c6838f1eb212347a942198c76201c252801f0a06014c49284cf0431140e10c863b100e1294323801f0a0614444628097099e208a281c15b06760dd41bc84cf0a2a00a42818017022e18a417b82912079086631d8807094a007c4988053043222342884219812e20b2029c05304320fb43634807a1d225741c4838d071e1b4c26384cf125225644a69357104a250404b83c7223a36ca31dd0e9003e18ec41e8963100e133c4a6480782b6201c4398890900f11740148389002e201c41f81171c0121ce19d88c8907b18ec0ad801f00520e2400b838f10e621f441e837506760cf444148c787120e341c78f5b07da3d2a460c389071e22ee3a38db708c236f2441c8c7022e220c3f1868f04b920f60ad85150052005c1bc88bb022e20f417b8290907b0ac441e48bb8d56071a43ec4cf0c7521ce31d801f0432133c0ad86c7107e4384029483f8052005c1c7845d100e117c08b8e04900f0e241c7846308da3c72288c0250a220e241c78807091a36dc89b8235067a08dc0db822f1ae5201e012851107120e2c6d89137046e08d419e88071add1d4679e848d1e691b1e1c4838b071e3c742468f188c7743a400f897112ba1aac1ba863b043220b404b89308c770cec4684539884a309210cc38b071e36942468daa80a70e2c1c6838f1e4a1234793401fa1d21a3434988c1003e014c4ab894d0a2a00a410c891b05220bf4285c6390cbd086634a88c1003e014c4ab894d0a7221b4492851500520e241c682b7055a) (ReplayFast.packedGroup 6 0x216603c8c7c904301e465e47db80f233b23dec07918811dbe03c8c5e8e4701e468a46f980f2341a28bc0791a21143603c8d1286d7005c12f80b11e8d0c8e19a9154861f1424995430d8b023ef2160d34126350afe063935084c706fc993426180620a12056c0ad003a0d4415f40ad803a0d440e9809d015a07540a7c0b1117a084444040ad839e074471082051a6d007605881d1029e0c8c89080ad003a098416e889b10b202b2130c0ad03a2346c00e851300460f7c266814f1116223c44b83c71d0502b600e90190159051e0a38e06815b074416082550b16094c056801d09a620aa056c01d04c207040564261839e053c71381d11c8a023c00e826104c61b340564263803a134c4b6426181620984131814f003a0c3448c90dd083a42844b6430d803a408420e8425214224ba160c14f0a2e0dac19180b106b6074c0e781d11012227c44480b70b6a070436690b91c8a389c655875f061a0c3c37c82c10e5a046443b888486d70c8c0a780b103a24482191c1d303a20c8c1b58887029e4f8c431436b83a209540e981d10646007447b8813029e02c42c585a7120a40642da8425272223d216ec42f21410afe269889a84f308dc6b5414f803a40640a7425b884a02642c89020829f007426981d303a20c8c480814f065a23320a7c01d015b134c48a401d829e02b400e8516815b053c05680271bcd007600e829f1075053e0e981d10646007442080ad0da609e441d832d029e210a00ec7230039009e0138015099e045a0c9c0ff099e208200ec01d03a607441918023002a21f440487db06d50076056901f003a4c4c056401d8ede1ef40568193003a220c0e980b1037a02dc0e8832306b61b3485c875f19563ffc80d82bf0df2050c12d42bf816216d40e981cf06b6046416e862b0e5a21cc0e981d10646096e26388fe803b064c1b080b10ede1ef40de80b7015a1b4c27081d106b6097c00e8023095a136c0a28fcf04b642e43b3819f0232072c9ab931084b7074c0e7825b1f520d9c36582df05ae25ca12dc1d303a20c8c48280b10ebe1d548b58723113d064e058876f0f7a06f405b81d303a20c8c1ad81cf04b6143426d814510c2241447789730cc61b2c174862f1f521d9c0c9819f057e389a430c0b1037a16d436690b90ece1d7c3908fff0eaa406c3e5814509b606f405880b703a60744191835b233223dc46e82c11fbd14363b780ad110602c40de87bd21721d7c7ff901b0d9a074c0e883230a1a23fc108889710fe24aa286c4c70159096e3b780ad04b6162c28688611107131c4b4486181621b3429c84c71255143612d858b01621dbc3de80ad0a1a16d4869841d02151436477814509b612b43de81bd015a005426790790a1a4d5449980971b4621841f28da684b71ef40e8888326aa096c6b6889e91071dbc44681431105223605684c703a60744191890511fe0514441c1bd0f7a42e43b387210f7a07449aa825b1ada4664445476f8e46074c0e8832311ea008c00a80a50ede22223dec87d0f7a0cc419b8723111121fe05881d10a724d5488547bd83a60744191887d11ea1c8c3de487da03e02b639180ac90e70c3c28b40ad815a226a430c0b1016e0d6c0e981cf1ad2363415f912e815b074c0e8832304f202b4431484f812e222a3b7c33710c51b7636e92de8a2f074c72f448b8916389a286c0170a2e1414289850d0edd1abe0e981cf1f15122e1028d3c86d702944314329811e218213cc2790652221c19f884086530ccc19a883484f3220445e8337107501b6092806c816302c41b58279091621f421940b189160dac13c894510e621d443e896d0b66137c0e981cf03a24674138882b109e1af435a86bb016206b48a7832911d6240435790d112291abe1ac81d3039e074436681c11cce391c716830d05830c3c15f82c10d5d21f60e781d11f7521ce1b581cf03a23eec439487ba7920d4a43bc62b05b921ce24581cf12da213c7a24853817242da427c48b1056122c1b58279084625123edc81510260cc440045cf8b9e42bc1b447bd8f7a20d419888868f7b0cbc19e88408f530bcc2e947258b664eb2387c1d104b60cac387882f1292246442f80b90382025c06a90d90e061a743c983ff098e0f1c4b4470f83a2096c263832b068e1c3c40e882710022054409875121d642e2387c70f012e06f4392890911f21b3472a47258b6602e459880d51222449c381470f9096215c42185b301720f1c0e092672171145620f8425103909e606485c904f1122e269848a898b429c3d4448b86d6073c01183730915111e22387da89170dac8ce81cf2286074413880b1034a1af48a78515099e06b435d81af0d6a074c0e883290b36247442388f71032237426f8143037a122c49383bf0941122e0e981d1065223dc1ab89210a2e009c245811d208e1c3c26287bd0fb624aa28ac4cf098e0054282839f06d6073c0e88fbb233a145c7c384d326aa009c22c87251cb2429c6cd8515112d1c96282851303a216ac34a82528a2b136c282836b039e450c0e88fbb233a1aec13881ad0a2e3e1c0e9832909a61af48a781af016216b420e849f10a6145421b8ea5078e238440e88f910960d6408e81bd02861c943ed4515a6aa213c41088e51276025c0de811d0a29214e47d885312be24fc3318795878e1e52406c5130a0a16ac0e893e31cb10dae1b593e310e6)) (q (ReplayFast.packedGroup 6 0x2b600e8023002a094405680a486970d2c1948001062a074c0e786b30dbe0994381434b8ac20002194c56500010af66d082a11b15090615b8df483d31b3400e832b016210940c5c09721b9051e31b865e80030904353818b105e0af416f801d0656090441882ff102a0da43b287c50ec61fa43af8315028e080436480b10b6a1bbc2e7850300f20bec16f88310ffe02c41ad88110c5e07a4396864b000215bc2f5860d26090af612093230d4d09060c583150162074c7078811028e0af40f1869d060a20120c5c1d3039e0904194818b069623c20c5c24103a6073c0c5834ba0d60bec353418b86960ca400e832b0162236c47781c105de0d9c3b287c50316140a1a5c32904821abc47590e50d4d0ca619483150162051c0f1834b057a1a7417f8870857b051c0e982bc86970ca418a801d06961c6c04c809711f60d3441a434b803a008c00a93e30696029a382c1d30de3399c1508eb286530c5412082bb0e0602c40a381e703c6009c1fd81d3039e1bbc10682df03161bc418a87050e36033c04b880d11f2217c19488428e37074c383cd7505423622382c01d004600549f18351014d062e013875303151bc601980690de21bdc372877724b64aec38282a11cc60ef473047059d420ef474c4703860e29b434e42418ace090215ec2bd055a39b2120c3150df6051c0e98e0f0162090420e810b10ea078c4754241816202dc00e832b0e0a078c46d88ef03821c0c2da832922ae4ddc8d0824111091c1605880b7003a0cac437887903821c0c2da832922ae4ddc8d0824110c9051e0e981cf028d1c0e17682e110d51bbe0e981628d3b074c28ace7f05423972282c42d1f450c56349801c83271b648ca418b92da1bbc4154163a29a34e20a3ce23054238d2013c163028e009c0c58163004e4c4c49784211289062e4a484211265058e0a3882f262620aa0a3c0270a2a2064211891c804f02c40b1869d004e0074195818b069e0d341a1885b106a21040a384c710ad062e0588163016e1a7401385b5003a0cac0e8818b109624241a893912342205c447418b8162058c05b869d004e16d400e832b0316210c366939123423ea43b38797216a0fbc423418b816202dc34e85b5003a0cac0e88351113e1b349c891a11f52162c04787671cb21e5c85a83ef1115058e013869d003a02c4400882b069e0d241a8889f102620240c586630992209a013c69d0e0e009c40e882b10260c544048143003a0cac1a68751102a203c366836d03261d9c3908162862b050c058801d0656084488a87450eae0c5433184c7104d009e34e8707004e008c0ad8015014a06f405880b71016035438187051ffe1c6c80d85cd0a0a144c0a785ab10da221c44d9023099e224a405c095109d009e00e834d0d3a056c0e98023002a0ca448a88bf004e202c6f182a118da1a4447f480b81fe133c4864329816202dc2da801d06560ca2387cdf30542378a194d39106524682383c85501621a7438380b702b616d400e832b00460054052870f068622249c891a10b16025c262470f8d3a1c1c0de80b1016e0074195809522064684382871b0046056c00a80a5003a0cac0e981d106864f2409f885d117d1c1e0ad801d065602c401181d1002a0d1c1a180a51012205440590d68d3b1c1c387869d10aa240234ec9050e1e1c1c47a801d0656251444d8901122a1f8c4b2869d125d23d63878707003a0d0c480470f920623d441c870e9207240c482c7071055240e47a87070162251444d885b042206f404a911521da440a47ac01d069e1c1c00e80b1113e25141a483511202226c10891150e8a13343ab916b12c9227e00e832b016224241a4835111ea222410891150e8a13343ab90cd12211c3e4b68707a62620bc269885f037a252400e832b0162008c00a870f014a227c04a91030e061c1c7ff8765222a084448283431232009c469836705563572387d31309a600741a6869526aa1c3c49948ff814e429a42ec85d1ae923f615681c691f70d3c00e48f986a20072406c0b1101a227c44485b50ba523de439813491e7016c95148ed8aba154c28d48e9812e3fc2473c09521b123960458587045d1a7605c81c1013243ec1e380d50d3a4494381450b8d9e142a471c2d10c892386063802a8c5314b423f85f70cb618a246fc47f23851c9e39383a691bb11e482548d98bee11ec82346598a82073c29686591f4a17d42c2851a91a300c40344447888e06da00bc0171dd9232e00b8ed29193005c9af48c7802e45123d2c0170f49103e00b840e8853005c21448c5802e4efa460c01722c918d600b8634917b005c9d748b9802e4f922d2c0170b4922de00b9140811b005c0464287802e0a1a2e2c0170b8922d600b8f6e9163005c95348af802e4a92455c017232d229e00b8b8083df005c0f748a5802e43e2451c01722a1228600b8fe2912f005c81c4891802e428a3f3c0170fcd223600b907a9107005c83647f5802e1fd243fc0171e9d1f2600b87c890fb005c8084877802e3d5a439c0171f1100ae00b802a8a37005c28d419b8856066c9ab47838b2e1e0c9d893cc903700f42f7881a90c7078c710430f8a020c3a422c1c106dd140e2da850285030fb4140427f823609fa186d0f306190b0603f82c08f8f010442245ff8bfe1f1a06cc03901b1218636f8fcc8c4b07049be415389c21892035c15300d5) (ReplayFast.packedGroup 6 0x138a495c76103f924a616884e2924f19bc28d463f981218fc28d489f913e2f52492c50f0461247e2388dda923b06bc0d2813a92371a342714919974a385248bcd5f1aca0fac6b046418c8218f428d49158b06138a489cfd92431244632284e2921f15f428d490d84be02c41b1857d04d623aa484c08301952416332851a9207007436888bd0d2d1c762a4871c85a7078464587e305a620ac28d49018ce2135a47fc6cf0d2d23ee0be817103711c1610590688dd711b495c86eb0eee002438248f580fe23d45c148f9936210ca47ac07f0f3605d402c87e091e711c415b8cd491e3070c3d048ef81d221d2145c28b0a3521e643c8f2c91d718d437948db8d0617d246ac41b0865234e26980aa91a34c7445748cd901e02a2461c0e9005522fe2d990b2914321cc389489f85ca2e2244ed2d9156e2aec17481c691374e14758467f8cfe1ff2449cd8104863a12447c6b30d7a179a445c1590371222615b8c6c910f149c01e9240910b460473e48819f9213c243fc8b10bcd21f66c082391c8d21e615b8e0290eb1f8c14848719bde0a7c73446db86061b6c32f486f85620acc6f9486d8cbe18cc148486b9af63a441f48e8e90cb3cec9c38ea907ca3a5a42fc361024606e20c9c2fd0c721b3c8c5865f0aa615742b388cb0de6170c0c9485d862e3eba301c05900aa06e207ac0f50c06486a42dc47924890d6e01a83f306b5215e294928890ab149484c410988e2042481292b6909f20040b581b8909712148df4847810e06e2421c2b725852106135933c90772d541a18b469073148c0ec483594da29840e382e914c502ee05d88f28cb302ec32c483181764f72417c0bb1e5120ae05d8f4c904f02ec7e9481d817642ea40cc0bb1fdd0c7e05d831e902f02ec54343d581760f5240ac0bb26fd204e05d93ce902302ec94c480f81764ce2406c0bb27a117d605d85f4901702ec7b8480981764b12402c0bb27cd200605d92ae8fff02ec94d47fd81764ab23f1c0bb22311f8605d88a081df02ec07747d38176284a137c0bb04dd1e6e05d87fc8f1f02ec3e94761817641323abc0bb10fd1d4605d900e8de702ec43e46c581763e9229bc0bb1fb9139605d8f9c81cf02ec07344e381761b120dcc0bb037113860df83310f3641d2131c1bf06761d8413141c585fe071221fc0bb27a24b4221ac6350cbd10be3249006852b0a541ca43e3a2e62fea1a5c53709f506ce2468b70835303441f987f28177332492780bb0352313c32d84e0835306cc0d481350696491c623846109c50d2e1a5845d085e149c21f8c3b0082461c3b987c307c6491c9088c4687c7181c21f8c3b185a122421a82a307c510fe293845d090611d46168c470bda037c272843f091a0ef461e44e588ba0d2c3ce87e1242110be6278485090230b461d8529189e49d4623834b20cd02ee92780bb085e13861a581b30352071c09a84e124de138a270c34b09c21394273c4a516f110be217834b0a4e1d2c647442f89ca06cc0d4813509ce415c3799247085d1bce1a584e109ca2de2011c5ed0045138e1a584e116e90da628085688177191c32d855d09c602ec0198368817702ec3798cfb1912117c9238d1c8de702ec235846118ee491c67844e3836606a483f813486d313942718cd30de617bc2f683688e9700cc102918e8547149415147058dee2342379c34b1966401c66943e389ca138c61a9009188d0d2e1f1834b0de61c140d981a9026a120c659845d0a5201041cc8cc30ee61ecc24684a68e5b493486747058de61c140d981a9026a120c659470588ba30cc35392828de71c140d981a924da04d21f1c70509c2138c3968c85030a135c625845d090633d41f18d030d4f00cc379918687c7120c67a845d189600cc3538cdd0e0a493c27184e7230e1db43bb8f8f0dee47dc381820103aa324c16486ef229229c47c88019062e143c12f8c9f07c6085c686472d8e5a0adc69046f38de61c0a3a2c24707ee4de2398c7310e051cb63498705836606a409a87050a5a493c32d86a7090a4564652471b88be3c1a382ccd3056632b2381c033009e081403446ef841648d21a5c43524ea491c1a546afa05a0c241a9469d81d2061434e46a7853632b4150869319a51a7624181168b9f14fc1dc456f891a14748f291b6820b00fc082451d891a3f52289c03923650d6e068851c8697138c272834b20120d6c64044b58a4e0a849c9436986d232921c9c89d0a5243c41c9442f9986123465a4369a012330a1adc2b71a390d2e1a58c89054231ba1a5c2b7053e337a194c50f0a0216aa18ac6f511a10b7629985aa83d3003c8da419385fa315c2a081fb02723dfc7d0414f828a0f1c1fc878f0f261edc1ff86a5096902b62e484e706c62a22052c6d111a9002e2f7851f0ae6185c3f08f8f0e96002a013c0c3018e228a011c5290082119492140018002203c0008027003a008c0e88015015a22040c988bf06860d3c0a7883b014a02546b54193803a008c289836503d21b3436588d3038e23342de82dd085e0d4c0c987e307c107a61b28881003a0cac0e981d11f521d7c7ff81e910760d4c9e4813f120d07a6058801d0692053c80d88d305ba2332056c001015a234c00e834d117e0d4441d81e9118502b600e835110710006000931310560004989832910ea0c540138001085a1c142de834b0bce02b438d80d10ddd))) (q (q (ReplayFast.packedGroup 6 0x195632a86f283ef3eb45c5849b093a1524977412b8d3607dc7a081f902564f7a6d2c0f1064d36867b98e6e9b3b10944d64d978b8a104a613d37d06de481c6134d918e5211526c7cb770ba62d426c6c2b31c2d362e21293609aff37dc4df4bad86ce2eb43af4d738dca496a6b7c52b0aa623aa62fc2b305363b7247acf230d1711ac2308f1c8cff06ac47a417382fe05cc0dc417b8d1619fa005ce851d66399c723800b1d6105be0bd816f037124ee35e893a81db03b462f4919a4060c841294917922e24641f783f71c15245648a83da9adb4ad42878c649ad728942fc8a6d81e203b4536828e9a6f34dc6f282b71cfd35a648a83e0853f0ac414f4d658b2e1872678ce59062e25ba14fc29f1cbd1876678861c9ac33c1c74045838afe160c3a8871e9abf3a447598c95055a48e2661c941252124562bf891496db115482f49af846a330a01bc037007e00ec6ae49a9935e109420f89a8935f26bc2108b6c9a972a0c5468423130d34de15582ad1be534865bf93eb135934761558dec9a373a4475988431bd93456402892a9a2739941508eaa9a2303a49b74d0d882a104c84481a5035e1b02683cc77052522266f682b71d65206e38f913890274de474a470f9036175e444870e87d3175c40943e79a0e0f9c1f48d8687cf0fd41f38d7e9a0f360475183ef1d610fa61f48ea8836306c431f493186c224c265ace71196a44da21ac6cf0869340e1b98cd299f71ca49134cf199e2447c6c34cf187d633c267cd04720bd33d6364853899e30fbc6bd4ced9d2a36141fb8eba845708ac72c41f5843e07d266fc9c517ba108c5fc481ba472206a66ed17d190a11bc7c24cd3a44e1ca48f74cc988321af435d86050b89330e4728e5886d314241b44cbd9f2e10ca65ad0ad1cfd32ce6ef84631c5d15de2bb9138995b225c13b40379af600dc6f44caba3d23a02652d153114d327e9d08e80832f13f40cb40779cee39c47128e731c8601dc73a41f583ea146a649d3a11ce12ae67438ebd056a37ba376ce991d560fb46c44217842e1bb48e948f583460622473d1dd11e9064e1b08192853b0cf4473400b853a002a1dbc4a5076d005e00080168ae70fdc2b941e383c62ae224cc5470931078e19c81e292ab092c4aa48d18bb22342084c03f0211231e8ce88c6861f143c18741ef800207ba3fac0010fe9323e02091868cdb108c85a406b8cda01aa5cdc4b708ea13fc1f080210a0211623b0c5a30b3a000428d46b183c21d8218fc35d063d15ce2b986b088d311a45cd49078d9242aa404c33d120d03ce07993ee8aef15dc404428783a60a1a4b5c4171e8121ae4b5886b1d460fb46c04c899d2e091c6bd4c859be2091c6ae43f1a7423a521f2c3e507e23baa1f2cf0b07ca3c32145c02b02a305441454295807e0a5228ece331d3e147475b494f8002253a4b2ce99056e37a240dce991cc2206c6f442d592ca073c16a4c81990232141778c35151d321653a82f1178d32065328c35169908ce12b8c77046531f663e8d872162360263ecc7d1d220fdc7584c7d87ea0fcc74b4c7784ae0c5c12e4bad97ea457c5d64c7397f62d8c1778bc28b273ed42c94c6f901a127a35bc8eb11961ada630c34704650a2e00e828b064d317e07881b898bb332c1fb8c529437286c62e8b55066a2e8a62ed29506762d1a50dca23252a286a62dc62711050a2e111828b0649315e28785851512138a4a7c883129d31460438232989f18b46284c4b8d82095a522c2e1148922362d186d1111a21dc604463f8c7e138a623c3610da225c42f3488981f222222a2c5bf0a8931061788c3515c5022604483dc987b180c0fd48b98ab2146a29bc537117130ee2fa91c0986b0bb417981c6986711c42348f1c95ff2be458484a515fd2b4e2fc888295972b2c57182e715a530b62908ef90b2930960f081f90ec3322c3b0412d825a3d048bd4a0780b604d219bc2051c4d0cbe19b8a0883c70cbc19e8a06817f078c05f481390264f7c28d42039c5a080c73b4c0b9d320a847304a6d86be06e209ec13d1a7d20d65368834980f00744658696974b010c400405b80b604941dc4949929222da2bac2ad19a9019e294820500cd0ff653e833d13c901de1f2857500ee0ff48f8927097030d8428d86410fc604a25b8c58509c52ce659c92cc96cf314c1238cca96730fbc78d4835906a071c1798b3895330494322423d847a35b2544c53d0c892a1e9eb822c94c31b4434b4a139bce0adc74549d5846e325a13cd16d048609e24b6c235238e25b24b9ce6f048635da4b8c59d0b4621dc498496f98e635e41238e8892db325c11c8c5292d721ac1f983e51afd25a6291939a92cf35d40068e6a92cb190416c496383924b024b0c64121bd257e0d782cf04ed25762ab854d12b7195c3794959810e4b6a4abc0c11121255618b828f0a1e413a4a9c49509c5253e2c4851a929b25141064673810e08c2337c6730cde23b233fc67f2075252e3fe8ff29293010c09c49478d9219424a2c5411015250e2fa880d0911250635e86b50cbd24fe1af84e3124f14dc49341b18d7e06c4250493b8d7224ea49ec57b083524ee2c486408ceb19d49754939901a411a49bc021019520b64168aac926733e4148491b8d02246a498c64109c524be1b1827304ea0154495492d80aa07f2062c0c5114604d212fc5bf04be02c41b186d70c6a) (ReplayFast.packedGroup 6 0x4c4c00b479b82f6005c1be879b0db215842a9907d106e4d5c64684ed1492291c5298981149a2914925479b802e0df40bd92bd205624740e5907d10be04843fc84ed14aa29245238a4f05d2389473d8d3b1ce21294353444b9cde3dcc65a41f38c9223f20bdc0170f3605ec00088d323521abc34a827882f71e6c00b86d90aa6042c09c907d26ae323420e83c10df613b40f9818525a639642cb861d0896278c541898702f629d245fc7b9013602644bd47b9945202544e1479b8f721a543cd47b9802e0df4815891d0396217c3dc879b24f604e2446c6b118791e6e00b8379205624740e5885f0f3620d44b9479b91a6005a35bc18301551a46023880086ef29bc53c82e114cd07ce9c181f312dd08a602388b683e724743cd813882f702e414e401782f607cc11483772352247400b86b700021abc52882790d2222344a08d6f077e24f2446c69112823e542bd8d6e8d6f0004295891d0272010c97680ab038625248f393fb07fb0efc20d4377845207cc0bd81392352005c1fe86fb00021abc1bb81c3022204ec7f3808c86ef4a141bb46af8a5615f431a86cf0cbe19dc3fe88ca87fb08a40f981392352247481580ab038623c4089813b159204842e7935284530ff400b822907fa04e400b80ab03024e0c52843fd82f6157409c891d0f3605ec0f981d1002e0ff435788e50b0e450c2e485410d6d1abe09c801703e624743cd83fd0d5e0ef41e084148d5f187454543fd8b2e0ff229bd3791d210ff694283fd0782226c1f38a4a87fb4a1430e8a4b0866226a1bbca511556279453e83fd117e2a4a16ac1d10ca907ce2b0817a834f000436b8e0f0c72197c93085f90a6d05ee0bd881b02f617842ec8001034e153c62341a786ee05ec2f08139002e069c0f980ab11f107ce089882d106a39ea0d3c00102f617640928ffb0766069c446417b82f6005c0f982299cb229420f9c1f31efe02aa0f9c37702f6005c5288835004905ee48e902b03a20b541b481f3200a40ec8e388af19b609dc29e817b22c21fdc8248021052107ce16a83770272247400b879b0d5e3dfc48689af14a20efc38f81d122fa1964416906b022a043c11481f3197a00aa4d7c017123a04e416a879b14a2226c1e4c3c915152436091907705b6451c2b48dbb077e14b485e8c7d250a226c6af8e7685ab07442a78559121a0d8409189af0afa177c2ec851b0fc60b524d7c90d027224743cd8377002e26bc1e0842d0b2e29446e58884935f3dfc00b888f14a2196486f490d827224743cd86af0bc20ddc00b88f9906a34ec6bb8e7701a2262a357c3770d5d1e6e0e8804300fe46f4439879a8d5f005c3dc8a5085a70efc46a4229a58e431a00bcda7027213b42a08c8d0276070c00b800f00360b4c2ae82290d5e15040e78f91135e24341c3422989da0b4c11486af839e064a32cc96f19e20d4a114cdc723f613b42a082d30aba323409d81c3002e45d400d804b001e073c09c8f910d5e26bc1c3865911f208a41e08dc115be2b3c1738e7d1a7639fc81b851f273926be4a085c3081e045a47ccf910a82323409d81c3039e47ec1c38659045232d455b82e7157508a611488e68d5f13b47c88dc70a820b4c00b8c8d0aba04ec0e19175039e25bc72c826b04530d4c11486b685a713b42a08c8d0276070c00b917500ba00646e382d30e3e15a48028dbb0a5a23e40f99147045e396457f845d158a31044738e431cfa35dc3578e7091f313b400b805d05a636ec1e185410ad214b46e390050e3e323409d81c322ea00647c888f904621ee45658cb51cfe368415083171cb90b4e2768541191a04ec0e1801722ea00640e78dc70ab20b4c2ec85bf0b72220c7b281f905aa17e41448e59158a0d4c47342d3802e13b402e813905a617842b9d25907850b4e2e684ed0a82323409d81c3002e45d40e78dc71bae07cc4d78ac51b9a31047218d3b1aee39f42b982d31ce1373656284ed0a82005c89e8c8d0276070c8ba88e51b9a0f041f38aec9b9b373430e82f115e126be44289af188e0f046e54dd7802e44f42768541191a04ec0e191751b8e3e441c387b9159637341e086d11f9937362cb8d9915d91ee641a8884802f13b48fd81cf0ff2431c00b8e0f0aba37343dc89409b9b18e42a081cf0de5239e7b98da1055a3a2a00bc4ed218e1504646813b0386005c8028dbb11ce26c40558e5926a60efc6eb48e789da150400b85690a5a36ec6e39005218e1fe4646813b038606940e7813911ce37346eb83bf228e2bfc65e88a29baf31f45764dcd910a25bc6448f850c9211ac1a98c35044e228c5e7401789da431c3fc8541191a04ec0d281cf0ab216fc00b8dcd05a70f0462340178b7e15040e785df002e0b4c31e90de9b9b13b42a08c8d0276069409c90c70b7e09d447387f9039e3734623842d0b2e375630e8aec9b9b13b42a08c8d0276069409c90c70b7e09d447387f9039e371c4428c47085a165c6e5c61d190132f60458cbc9b8f072409d81211fc21fe42764dc5a26e34fa6d3cda71cf5370e20c80c7218d37066a082071ced36fe81b8e769b7b1ff428d4dbb8a5e41a26dcd10f0a350e1e2a08386852b002414a4db79a8e091c6924db5806a01926d9c52d0ad136c67a083c286430c840ac4daba5de12824b5c96b20ad1bae0ea86ea9b530acc7794da7840e35123dcc5f9112d1a6e863801b0f71)) (q (ReplayFast.packedGroup 6 0x33d44d645118d16144249bcfa1100224dc08b44b9901a12e252ccb9d151a16d452c4d5f983e1bb42308e929117357c0e5812f01ce134c263888a9abf012447b4a799d023a2c6b0846b1d0d298e2cb8fbe94af26c49138f96930729ac531898322ae295a4c4ca5b14f22a6c8ab89889a9f4e8474c424d8b5209340e88d9116e1352e05080a30055337e7838e9499b702840518ba0997b0b248fa4ba18386229447b4a2196a22e8419a8a20996b1b342704c6f8c82099262fd3791d3123864708cde988f0d047458de70c323a025b8c8c910ee1812084cd2b1a7e34e40848d488feb09cc3fa82710d7a1aec1b580e926c5031613881a5035e03040624acb87421002471c1f711c5276e7bd8b7107da2b2c1508ed091c3362c4e7841f13b5030e06188e098832d3450f8335173d30f67838b711e0e317a132c265060d101e92a8406985b016c5488134983f374c22f846b07da3d6a47acb511b1e07044d54029905e23d4014937891eb20bc62f88f4805311ac60f829b00523dea60fcee707da364a565c0291b5d184695b85250c2121e643c9344952305e40b681b8937b29e4548898924962a6a4dcc2b10566384a4a9d043078512e6a0484b912a62b2a4bdc9bd12f60cc44dc4c099e0e32ba5e7ca2917d22ef45f58ba90d9213825cecd4b13c629d49d68a8c972f1ff481d4b81838e28344d58b0f16ee33d45ae4b719d9e0a847914b3d851a20c414780ed08164c72569c01b243d2b2e406904a94db29b49be4ab7a7e63eb41834a9397960cec51c4a6f94e20a4408f813481a7025c0694a6da15e1742466c4c708a922862448fd9068121e61599346905f20bc159829b1de120be79982a11da91e9653682908e6316945b14713a2b620b42128c15094a307a32fcd8d10f116966ce8b7e8b3f0d047ec905e8b2b2294389456382ea23320b8c17d02e220ba24dc49b0b290e2e450838a82531cc436b80010a9a158c09485d90b3e16943d2865f235217d2094c1290e61158e3988563002d293e52787d305de0b845cb4a4f8fa62e1c1728bce949b27145764a499332025c4fe49c5938a0254516489f913e071c5aa82e9167d25ce9068f688fa7071c5a882e91679088e3e9822312e5232e73e8e710e8a35da398c7310bc2232a523cadf16120ba45674a4587a6135a4efc8770d2d227e44f82e105de2e7202fc87300bd1cc64b1820d13be291441a8730948b00043fb863d0a7a1694447473193be08d43984a438c821fda398c4ed1ce234ec71287310f8d277e106801693bb2af4578899515d22b6c1db8ae6935f22f483148a18146028445048478106211a4b9c7d31b7125264078b82927b03a44084939802624e248fc8830bcd101e20381b88253158c094490d923e358a47ecd5d01a237b247cc08b1a05234e0c190da919708340944539a37a2dc4827449b9f6a0e5a1f2c9f1012e264a1ecc3e515150ece30f86270a3507d640780a6837740ac48e81cb10be20d2094c129086206ea0d8cf071ce1049e29f853d024e126c25c81b083771b7409441a794522ef41988ba882f70f649e3412b8766146c2148c6e8253005c09c891d235205ec2a0812b0aae069c09481f90bba429416a88ca825705ec2a08c8d0276070c8d4891d0272005c0958fa1218e07f42ac90a5043e16fc00081f512c21b443f1412b82f6150400b8139022a043c4b1812b106a1a6c0fd8f41191a04ec0e18483000215641e185dd0bca2e0464091db04ae161c30e412b8272120c2ac8139021e045422e817b0a82323409d81c30002173400b823502561a6c7a081fb078600642ee85e50a722e04053863d0ad6095c82c8d991cfa30b4738412b802e04e408a817b0a8204ac646813b038606ec4b191a9123a2e2c3fc81f9078648dc00c85bf214a43542f2820f18ae0f7c0538d9904ba2f0c19584cb175920b64e889d7094a277234dc5bf194907d600081f5214905ee2b0817a85b73ccc78f84651e5d05ee0bd813912c6005c73d869b106a1fdc835863d01d2341c02186bd0d7200042ac88d30c8105ee09c84ed05b605ec1de83c1111e44cc241882c85b704e427689630002005c34d88350ab2153c3fb906b05b618f4441851b0d7203a44168d07022a234e46980a68adf3b0c1508f0282f704e4276891d235240ac0008017046a1b4445e817b0bba0efc27188f914d220b422e8115021e15bc091906b00be204414391888adf2a2443a85fb0bea3c1c71c8ec31dfa15bc94e48f98da223c490c8c0901d611e46328f691b322a2a0bdc13902f62a2a111c2230a3504a62ab80010a9a1b5c84f888f0bce3e440948ad30cbd232e36b800106fe197c40287a5119607e2469c081044a1622222cd7f178504ae000812b03ee111489d851b043e42922c9c5210b260e62465c21f070d05ee0bd81831b2922068a38daa8f3716fc463417b82f620f46ca46af8a4622040ed469b9efe20d229cc54f000215647c88b81127e1a6a273c1c709ce2dd21f2cd4f131505ee1f28f011b5a3bea00bc017119600043cd858b02f614ac2b0855306fa46a483e8c8d0d5e479c13984ed09a6292452989811496277c52186cd0a71232e3cd80172626206a3cdc0170f360f0408580170f360f0480683bd02f6232c6dd84ed14aa29245298a4b11a60ba4815891d0396217c52348d389da39f469d8e770b1e38ac2128fd09197) (ReplayFast.packedGroup 6 0x1ae30981d880bf094c02f84151a1a054406140498cfa24c4183402b8056134c347812723b64834128824f0056012400093db0da616842958235064e195c2a988c502aa133c2638157218e022c7b491a5271e138c4bd81a70b9610ac0358d1a82af23b42f485530c8e0b7c4d88157137a0cdc6b7813d005a18441d8ce35040a352219bc2df243e4ba48df834082af055c1b18d6f04e2010c0d281af20be166c22a83bf07d10c9e093920d009200ac295823520764a441b4853d098e0c9c3618818864f117422c8819198232bc22f8cc482af20dc3fc41278d2a00ac0248001024e23142a986570cb64f6c36985a105be094c267820f02ae138c9ac802b0da64b7c093865700561b4c0248001118a0b7c9ed865b099e094c107815709c6086c136821d09d6222a0abc363195e484c66281571311049e34a802b009240ec29f83c308560da4295929127b6168416f82530b2e083c29e80010da614ac2c584cf0d1e19f42638819024e0f546579213198a114c52c8c1f13110a2e7598e9100463ab2024c68f00564f6c024824f04a2483410586d305be133c26391bf234a072c17d9357219640cc84a859b04e220548208b3d0bae417c974406b884a28ec5d983311799012601593db0a56155400088771192159c105820100561b4c2d082350b160b7c0e584cf0d1e0bec9ab84c725be1a5491f83bf04a60afc024835f043605442e588cd0fc601ac61e92e880d700a40e3806b1abe0c9a024c253000208d41458049219604d48d288f7102a047c10e905f051a175c5c042bf885244ca145d14901f2491415f828b179e00a40e38327894a2d7a15fc06b1abe4ba44ed8a1114420cb44bd924b17610a2e9c68812849b0eb44704223851a1804193415788d6333a045cd3d066e29e2015d3b50055017e00e91ef01160a2a02dc6770d06252a02bcd5b08ca355a015c5a1000200ac1a880570cd645bc89a809d049e088402d822306be1d440a6916f0aa623b414485cb0ce22df4088815680b7015c0158001041619ac1a8916f0442093c0a6809d226a0d7c2aa88c90bfa2df4088815711a2206202bc02b0002015c05080a302fa060c47b405780560d44000805700b6231432d84d50cba13342a98657046a0b7c129929300be0f0c12682bf24064e54435806b00de1c3c5f383c911c24e3c846813d075a49141ad8746857f0f0c015835104a60d8c8a1881904da070c616424d8f023d0402e826b1a29017e015835100ae094c94985a108660efc7cb920318a20064863805e80d74e349bd405b800214ac802903b252214fc1e18433049a450c1299203018a35fa02bc02b057e028c05085a100021554035820b0786070c0ab805b1742416c09a88e100ae32ec42742bf8b4200ac2aa806b04160d4412980c507860afc9018c510032020c1d888e1077232ec47843b19f2a070c5be812f0d810afe1e183632286070c02d8135022204341b58a9080d7082c000843300d6093605080a302af2e8443982be80d7082c219914306a2094c628805f83862df40978d8a805701ac0ab8641000216840aa83470cd6196c1af87510a56154c0a8865704a6017c10d822107863d042e5841125fe0ec4015824d009105561a3815480bf01ac335835f0c821d4421985c9081610141df8001068e14ac2a981510cae196c0ab8f610dda01b402f46ed8002064c7c8464182ae01ac111c52b25220d7c81d853d103106861118e8482af01ac1a381550a56000403583470aaa23243358151034208d4129822107860804000815711c2165c748886b26f1055e1af83b10056012408a8131025e135c3208157082206e2320c35f0d12135c3f1872884470acc75941a1841601ac1a380010a5610cc1df8555044605561279041034206ac0aa882284471a3c11146198c820a24980904884470d1c12982210cd6054411186bd081644cc02fc24d0092017c015424d868e094c110914306be04c409782bf0372228c48c824c84470d1c12988c90d1208841af87e30446340c0d6841a80d701ac00085a110f22314476861904a2064c90686570cb60a34376860508f23da230cc06b10f2186434a83c30002094c0c98b8b018a21ac3878a1b09160f22387cf4515151bb632d8647051a286c6234619800201ac43c8193077e10cc00085a100d621e446286950c311b0e65792131e0d186632d8647046a0b7c129820f0ce2450c062920318a20084041828d08361b0c2728341271e1c3c4c186ed2476186409e48798a5640ec94883070a7a0d8440c467185be3e443c0826b0ea1031670f91ee80d71a5417d80c50002155410085a1046a01ac22e83b31142452461e406b818a01ac9068f69051a1a3c1a0406b818a094c00085551192082c2d0868f09ae21e4470914323de480c338806b00223f6408b834090f3094c10588790cbe0d042198fd9228619c243cc20b026204bc8a48d8b10f1031600085670416162c6c68d8f049e03143454d8f9b1a00042aa85670b420ecc398820b046a162c6c78d910d15363e22e8731041608d4098812f1b1638326c6cd8d241a3da43478d8e9b1b1a3c6c68d8e9b23450c2198d1a9b1f4e3c5ba4d8d841604c40978d8b0e6232545ba4d8b84a610cc1df914323de480c3608d7f8106106a338d1ef18a219c26b7c36b04e133d60f6802a973b44dc714468b838e2c445078b7f16c6))))) (q (q (q (q (ReplayFast.packedGroup 6 0x325470646ed89ba137c60246c3a0be34dc5ba405f8d2a017a358c42116d5017e347805e8d571ac40ff45a99d0a0ac46f6405f80be169c01145a193a210845ff443f838623da21ad0cb087d017e21a85a70d56017a21ac0010b4216a421a468b84d22422341c5cf078501a637a800900d115561b085548ce30004656465f8686386a329c96d16cd07962c081e48c7f074c4614635837a42022e5c3830e4d15ce2c08c568aab1b444b8453d8086213a299c6cf180d13ee2d785b109f5112e2aa851a87cb26642118af286670cfc0f18333142d0aa61488da5051d0986130833f06762b7a130c9fd0672288a0d3c097132d03c62be932121f900a61548aec8047008c40d8c3701e2008c01480ab032e0ca42c5800104c21b4c3958f7d26ae107433e83e505be069c55d8ac713d61c9455f43e5a57a46a4457891084c3008c078802901562b140d3c2a704f103c661b8023065203c401488e705f629c4055852b227248bc7cc8279103e1c1c0f183e5270103c6011881b02720bfc8d28f6d219640cc10082610052008c0cb832901e2112c29985ab23ce48bc2bd81a70da612cc54c882a834f02ac3988ac50822069a225c44b20be235c7ec9049065d03c67b6802306520d0415380f084c3008c130881a864f43fc18342618046133c193873108ba0ca48658f6d0a7a14cc2d591e7245e15ec078841104c114f601183271eda432c267873108ba0ca400084891fb214ac4578fe705a648bc13043278046133c194834100d60c9c29e853323ce48bc0788361059a206229ec3410912228468884cb1382116a25cc5cb1c6903c6148828f01e24102193c433064d069e0d38866865f078c5a0832f1575112e0558a0d15822d4445f833d19aa368a223c09515790abe04c897683cb09b498740298052060c01180291f4e0ca426a881b09a6070c18981e5055e0a4404e84cd0717139c5ba8b4716f62de42238b3e855f0bec09b41e58682079403542a99332109458340298046206c0118029054f14ac917402980460ca411b84cd28120a9c04e811309a609e45628279040243fc9328fe700522d146b042a7821a044492f824f225a0dac2be930e849f497c5388123103908de33f9090834f090c11b8d70818f0dac44b82748047008c0d39019018d069e0d383630b52008c1538111021a0aa412787570fe90aa608880010386094c10e88b6854f00041c541a7834e008c10681e11916070c8158f7f1289076615382ad1e1d069e01185a911ce03942698a688047008c31a8a9e81cb41a42764023804603940638001034e14cc47381d9106a41a438f8a42854f36a478741d98e620f0473b41a78046031c0d3852b0ad241a429e87f6834f008c41a80c7046a112a011c023018e239a011c58b01ca031c01182a90d15008e01180e5018e04e448e858b041a069c473868a834f157c08a810f0002069c0f789b10ca610cc82b857280d70a9c32f40238b52168407280c7027225cc9328fa12352080411a8001041a15543e481ff1192094c10d826b22d217a400086890c7e2034273802313464a841df806a80473c5477f80231e21069e10e8cf482a30a440a8828e827711e425c40e58da64074072406b94f201ac66f8a3d01171924045406ba72a423401981d90e6e1bd48fb8ea11d3a192403540e5818e239c07286d30cfa031c09d8ca7172d04ee0638001055d039606388e70cfa1b4c072883506c22e5a072c5a10da64d5c26383db0396133c063823504023df409c813b257a1f4c932924501ca3da40d3937a855f08042d485a1046a112c73f83bd0a4e15541e08d3b1ce6146c2678e7700a23ecc81b8f62855307ac10642a7855237cc1538e8a85530aa41578de68cbf39bc73f82b51bc91906076828c8c6b4ed40634619814e01f403d84e48c2706f42128097204118061478361059a20aa22ac4a517dd0afe7d88eac8343432c20d40c78d2a017e30982bf021600ac00082bf0b4214cc31a861308aa017c564804508ea13542a9842723b6029c5b883bd0ace487c03d868280bf094c33e82bf0b42184c0158647000214cc11a860108ba0e742658553244e146c1de85e90342238420b805f018e1052300c253005614cc15f80010b4218d433e86cf0c2611541cf91cf001e004440c856711da0ef4320859b0e620f243008ab9256a122c9498a93196608141588d2a8c03166c47080010c021864686464184d6431a300c92b0d850c9e470865e84c3399c7238ded1d663a146a0830b04c10afe19382bf08aa00ac299861325220ef439590cb08321902193c2bf1b7600aa15fc6950c2600ac338820b05f6115416f857b000214cc2c583bd21961cac15f83271592132c7f44327840208d412983270b2e489c7ec8419099616b43008829105a1c4c5fc8bc303824ea2361d0cb0d07105432046718c26082c22a802b077a432c20a872b0c8323842cd4613878200aa308d0131ccd166e6f68eb3056e3acc6a0859b1c59180655c8d45254238ac99f45cb856e377a289c1cb212906866c08eb30342144a013c0270831166e293874a8a7f07b44534455a4b200aa208c3bb11a9102e45381fe87d335241ead3a71d650ee66378306824f450c093431b859a0c6c27143379c020adc791432791f2094a0d3cd5f00a6353a0abc35f0519055610e8d6e824f298c428408ba26e3a62029c46100a5) (ReplayFast.packedGroup 6 0xcc419d8b4283d3436c09c417183d205c4055459d8aca0c9e34a83268af3175c5ba43cb879611d449c43278b3a17642ef80010a56153c02f80170ac215e4498832687c70f8c22282f307b115e62bc890490ab11c442a47878a5e1e1a4bbc52700660ab410381dc80cf0fcc068806692eb014446b4519821a472a14ac2950a3125c625b9226820b11b40824949830204c40978948912f21bc50946038c061fe2427cd690042209a3a4c07519ae44a488945b78e9216da21fc89726790ff61fe8f9481430d4442780a303060074050843e90671acc41948c5803a23124b6c05f04b9213e02f922486ef213c1bb49538d0a19e42fa8dbc928b4d0c530433793720cda4a1c04f040a235a495c3510306097246dcbbd17520cb45ae48bb807200cc69241a7834e2b9a454c8bb115120b64168095147113f628084fd15a6486a33bc6d10a5a19dc2ce85d911b636f239ec73d1c45042609e93950bae04240828ffc92532bfc9c64925825e19fa38ec20b0e392466163872983c2450a0dbc92b123227fc49289fd12ea1b4c0db9357098e005c4f989f513f60b7c05c85b3078e0ffc3cc87930ed21f54312890713e20c0c50041b7923227fc0db8f7d13f906de4fe86d312ea06dc16f82ff13e218943b38797098e4d5c4f989fb13ea0ba61e3866c836f04e44fe92bd13f206dc2b38a00836f27b44fb89fd0da61ca432381b713e20d741bc89eb18760d0c30782e513de45249a641b792ea27f425282e90c4a1d8c3d581b7098e27ea492c9fd124a4c4c4ff47298e5227fc48cd31313f91ca64fe8729099e27da394c6b513fa4b7c35e85cd123244cc1dd903503964da426380ab13e624a43239095257a27ac8d38729127f183c1ba4919925227e4252891913ea072c263936913e627ec1e38ea69253280449489fe9257133c4fe49298ace1ad44ba89fd26ae27d400b82df0606492c4f84919923227f2492c975084a27ca48cc6b526ad244e2b38016922315ec5f64909851a0a3c0108924918b231447f48f9a6ea140a409c5dd0d8a30ea114c139039608a2278c8131a8a3a54100938d09e24e8475e8cc505661c9c74386ef05920c6402a84e489e3150474a85291fe6173402487c11d761dc43e784f091ef03bc63348f189c60b3441848d78066478246ac1d110e608c4117836b103923461e0804882c306f404b8160919b180c38e48c9a72e3a5a461d1430b9224a2426c585045d1e966c483f71d31150e426916311fd0cd627e8501126502be2a180ae865f0b243d241e397ba445459040ed83c603b419a832e8a8f37ec913400d9a4e00346a64495892a151c2fd8644915f0da48e046a38d46192a453d30f1bfe205a450c523217e4112445c0eb109521fe33588798da61a5a43ac6790d8921ae2308d50805700ac12e4867a2662bfa427d1ab05da0b8c5c3480b971a2fac1748bbc8fe714a480541b183c2322c09b90551015009601281b08a3300d48c68db483e714646cc81f306e91f9625f8088866b2b5419a89f08f3700ac12b46638d661ae42428696886b2ce479043338a4a3ee2076c333065d021e1b0885f01da021a190c663154908fe1648f90810f021c190423398ee482c1194223844629ba112c7e5204e49f2087c34321fd03de0d780f70185002e7588e851c8e08fc005404b909e012436884350002158445e8697030a04bc0988115021e012c90781f50aca483c098812f030a0c1c16482cd0f36246c2ac88830512312c1a9404b8aca10d4368884f0092000445e84790d2e06142678115026204bc195856109960b7c183836103ea1564458891b0bce24c4168842d00960d4c112861d244e02249e4422596c62934383404b899600041c68257041e031411288a3009618745b193951816058c5e187f303822eb2427c049086a04bc09882f706060594871810f0cbe0a341ae81131292133c36884cb000243fc23c855910fe153c3688001117a10b42ee83bf12364864322850f07b6213c49793d70461213e40b8e591ba9116e49f893c886b012421a85610aca1b4424480010bce3f342a785590b7236c47eb83b900921b7c21a8fa30a9e072450383c2886b116c26a84cb091210d422e884f20123f641df9146909f012405586d1085a10c4000854f0ab2277c81983532792165c30e8a4d109d10d602480010dbe132c2a7855913be0dc484a84890dbe0d742ee843488b7122443386d1099613542b0886b241a15942ee83bf060e46944a1914708b521ae244838d1f5e012436884cb10ce10b421885610aca17741df8307234a250c8a3845b00420f7430e85d716c5219e000834d135d213e6bd8d5d10ae35d2411cd651cb11c4e74887131d5d20668a389128fef1a3c2d140f181e209e23fac9d519511ca634787288fa70a6c6f147c983d6450a3c0cd2b056e3522024c68f0e520c1402447298e52168a3abc3ad1b2d1d1e14f8de68e531594024415782ae21d2393cebd054239a22b1c0ab0086158a2aaccd51bd23eac73040498092158402f8001118a155432e865b0a56479c1948751100a29c46578cc5199e484c651846b054233522aac0490ac2017c8d2857684e742944968272809301244a98695000217642a78555064d178e950898080931a3c02485a38d2a008a024c5a30b3a176c2f1872700020122393c69521fd1c961c083831e691c4e2368dec8e1f)) (q (ReplayFast.packedGroup 6 0x69c0db435d846a005a129c5bf25a901a615b806881b7148c3a5409fa34a036c3298c2f013e322c1298487199e149c4a142538f0e027e3df835d013e1ccc657835f06c6314c1f68cb723de094a1aec09f06ba0fcc3df8c5287e732bc1f683f3196e481465d435d8f7e027c62e8cae813f1c64399835f06c6325c04f90fd237a08b46658c530ad6484c450409f86c60d7c8f78cb7195e08d48d280db18a600ec03a835d02b6027c37f8737195e484c3e3435d99520d7c1ae832c8e3346941078733195e0d7406d92130fea314c3e380730e6e1bfc889815b0e311cce8d287330d2a332a399ccaf0a52484c06d8c530076194c0ed87330f9e0d7c1b187b9192e47bc66b8cb68f7314a401d81db0e661f3c3dc47bf81b646923dcc3f70b191ede06184148f27361c0688eb08e4f055c2fc8a25017a1a1433c84e3116a252a392ccfb207d17fe6199060898711742ff905e829706fc30a41498292130c60d814a8e330d7c1968ca8866717bc19992b68e2b12dc9a4884e80cb0f042f3402f81a200bc37b870100ca001c7e3434b87060d2a351c6c90ba9156e34c86a285ab156c4a982d48dbf2e6c23a839f0022004c6b64085810a030c1ef46c1830648344254069807a221c8dd80690e6d0aae155820723751afe0538d3501551a9626a84cd13651a2e23092108cb3049440788248cab1cdc01e82b70e2914f606d853c8c03483c477443f81b625220e8c1d1087d16ee35f88cc8ac7036c2b1457f81b61f820abc6bd02ad15ce02a868a870b0e143924549872221922a2c52d0ca9126e11a865881cb0804072444b8afe4b2a1ffc54911c50ece290849a818f000406340579ab2015a14fc32b053d0b5600e89de845f14b416a42118b3a179a0d4c0b9028a0f1c0b087190f261edc1ff86a50f7d0486423822e81e703cc9da812126262b12090c963220a4ed41a180f30c02438c37d86df212e07241b2835d024219ec98981a90bba0efc409881b0bea138c23f812f093a2a220d4c5e71f9a15149948a6910762c4459f821110c504ae116823112be211a090d105276a0d0c80c86010dbe04841e0812a824318044b19105276a0d0c80c80f30dbe012c090812b8bce3f3499480ab1cb1048621680ab22fa3e144118c8908d62d72079c60112c6438c37d86df220a425c0e4835d00024ed480c8343024225248a481a90bba22f498983c1077e10b4095844b125e15cc2c3921911be012c0798603076632248be8f8510461c1c23587b88767294409e83b315e22bf41ba858988d64e321d9caed127e2be2095c1a90bba1b7c1ae8001117a138c1df83c1262644141a19097024245244b193b5129204bc30086fb0392205c72c812b0a1e16245449407243104ae2ac854f000204ac28d85f500962bfc39341a9a20a0d0c84b81212292258c1ae93b5129204bc80c86010df61b7c0e485e71f9a223c7d186c11cb206a42ac83b28353237c3ff870702c61bc43f98c0b0352001c1ad43b38b7216ec00088b1206a0ecc7d08937008e1a0a090c6fb11a214b41ae86df220a19ec3fe86010392425c40d888f0002179c44185f7206a16e41d98343276a3f349948fa32626471480c893b026a21c40908aff0d064cdc72c45379e8a14da49dc6fb11a214b41ae86df220a19ec3fe86010392425c40d888f0002179c44185f7206a16e41d980110032326c9ad481b8bba17d440d84e291a3441436f8343212e0d740e4860111a2177441885d691a3179c7e68fa31ef2175a0fac043030207d240dd09515111ffe023847d2135180634a91048897438c36f9105212e07241ae85bf125e4f2c4ac87fe864f157c22541b580be005c0cbc52b00be0c9c19481971fce44e440d91e70aee3fcc36781b506be0ff43008ccf19460a844688cbb25be348249cc2a523d12416019803d1a5d23d622e8cf891170974630825681df475425b850f097a116495480ee909b00cc0ed87eb0e5e108c6b9481d840e235a358c751002d186614b8e6c8b9f078464591db00aa016447d45558d6226b228cc6530fc6175a25ace271a7a013c69e8e891d0214841c7449f93623fec2e74361893e2adc3599084864b24ec86f430f81b6010c30c429181d64bca06dc291199e036c1878325195d036e1488ccf011e0c3c06d8ca3061e32bc020921323c61cd43e184b4864b11ac662430f8306120c4b942918522196c8d44291852246a41b08f811916078435f835d04c90a46148851910950a463c58201046a322c6578c090a52331422f89431116310a0c4d04f0ce60622136c26d04ad04260e18291026a15841488139059e0c0c16f881d06be056c000855d0cde1d442d68325109a155426887310b3610cc1e085c5061e04222aacb7713562d7421288f482134e540848554909b0d2444b43258aba0a441928139059e20740a6845d271e0f047b58ee30b362df434a87310bae33c4014481d8522196c09c434595da26642108af2864b04840e1800119b63e32148c35f052204bc40e8111021a0dac896884d068a00040e1814d018619bc17e835f064a1d4453785612639213604181e5109a1d4245bc001116d0a467bf810d00020d7c04e8f810522250428485010bfa1bca436cf8110d91bf620981e508290b762bd82dc8bbf00e412386fd2089055e35982cd02ad0cc61e3866d1fee241a196cc41066228641968a0a8663) (ReplayFast.packedGroup 6 0x14960ad87fe889f0fbc1fb8cea8887137c26e93fe84b7064412d83c119ee00ec1df8d051a3e0644668846b256e1db4372844284b70f0466884df09ba0efc12d8cf3187233a402883a50efe1df43d98789079a33ac140845d08de11842278c7519de10a642d93ed20a10a0626e84a684b70efc668851f09b610a41fb828104b6340467e846b0a49096e01d888d0eda1b941fb825b046a137c26e83a309eb13d43fd4525896e17642158bf484b7096c1e08cb084b710a466885250502064426f84db04b611c42358c831a3e342c25b885b07ee2f6c0cd8bf484b70efc214803b0322334495b876d0dca096c1fb8d050887221c626425b89ba1764216842b04b62fbc2218be68bb3137c26d84dd17b22f6c2218bd68853334401d84f903223464446876d0dca10a41df8cfe8853221c622419183223154668805f0bb610a40c885d90bc215ec89c84df114e10b42188bdd0132273a2f0ccd10bb610a42928281197117663b7852505021be42bd803b09f2145c89c854f0da21d842ec86728bb70f04410442980be137c26e87db0a560efc61c8ce900a20e943be87890fb617849178fe7042b326410a8cea875f176c8f3419d885245da0c8c05f075d01e603c86ad09b606440ce869f09a61334611902113b10ebe1d780ab09a6133412d43af80be02ac2698821015610b426f83ae8dd34fd406f86e8914f137c218842d00be2bca12dc6ad09b606440ce869f17ea2c0c4ec825b1845228601d888d8a42485a443c4df09ba4fc2442c3eb27f1220e44288831b7e39f469d88cb0a460ef47e880511ce5220e1e088ca9053432c20c424fa3b220a2041c111021a0274896824f01062352414c45d063b134c0e18001077a0f042978313063a40cc848813921960e7c5be8123059e1a4c00883490c82332495986950002220c45888e11ba220a2441c6950f7e166c44788e0820300f408081de90eb07047c1481b80020dac10e88748243206c090850f14dd21d643981b88663424c848431d90b6432c36240b1910610741988b2d063a1bec58d887505fa2c5458780b1164e0efc03640b1933e070436682df06de1d8c3a7831d01624cbc58b86570cba19bc2e985ad06e121d618e88750ace296a43ac99f063a1bec58d81c10662220c20e887500be2cb41df83c1110e492c2e98d3b1cfa39cc73885b100c2018c1d3852110d1221e1768b0e9107220c18e4875863a21d4441c10b165521d65598331165a1074595842b163e2c942d9899f0172164426984c714062ca484e86990f29213e2b3830c863b0c74198d31316550c7659584d3165a0cc458d899f109e18943b3879714062c3c19d8b2b133e1b4c9ab8b1f063a2c92427c3311636213c5974331965a2cbc59586e1163e4d5c592899f084a0cc42638b2890c7051431a484f85de2c3a0a5c6cb0946052a425c8af108f1b443fe424198da0a84120483b836e06fc0de89928cb34a4c30e442392f2289c2118a2e813f027c32c4715813e1c52077c09f01dd1c9e04f872683eb027c0fa43cb813e0f2a0b8c09f02e120c604f88469057027c4a94677813e19da301c09f0c05209e04f88f0904b027c47b4823813e230a409c09f1025206e04f88a68d23027c3484817813e2e9240ac09f10e9204604f894c8c83027c320431b813e0c6a22dc09f08b5016e04f805a8277027c09d480f813e2a42406c09f1679101e04f84069003027c49e47fd813e30ea3fac09f11f51f8e04f888c8a8b027c2a2422f813e08ba0b9c09f02e5160e04f858282df027c0b747e1813e24523e3c09f12b91efe04f891a8f43027c47540bb813e02ea3c7c09f10611d4604f882a8de7027c41346c5813e2052358c09f102119ce04f880c8beb027c2fa466d813e2002334c09f0f4116ee04f87fc8aef027c3f144e5813e1e3a271c09f0ea1131604f86f28943027c3624387813e1392073c09f01cd0dc604f84e28373027c0dc4357813e1b4433487fc869f0044939432fa4c204e218fc00103250c762d9841f27222cc41f7866c861b027c358412b8d72249a08cc2ff02560dc407986fb05ee0da4537811882570c341058541025603cc7f982f7125a0dc437d8369065e058c55e430d813e04ac1058371266a15040798ff305ee2654301813f159a0d644968f9117162bbc16786fb15e20da438f832f157a1b244ac8707070e26c406780d1019a1af42d68ae50942175426f8ae926ba1f72095c371041604ac17b809f0ff24b84301412b8256027c105859d0aed04ae04f82cf04160dc472c830d108e0c7c32b85bb063a19cc079871e8233046404f87c705fe15dc26283430256396455e8ad714960bdc566827d0e7904ae04f80c10a0e13fc38f858112b5030604f8231045a19cc06084e48233027c17f85770f8e0d3c1a183710daa1efc55e8b6514162d0c72c835702861bec38f8231045a04ac42385c902322d6c26f89a7037a025405c8423225d1f1e1a780aa8f7f027c2eb867b129514fe00880210a7d05560088154858f1d8c3af874f0eaa4dcc16347b9837a06fc4dd41558042055229fc53f118d15462ce8fcc85ab027c2a8859d00021b443c782d48a7319ac29c40658b3a0192108c5bd04211cce09785628e3303cc18346ff88be335237ec29b24c5194e84488e50df90fce2de90891b85048604f812086c7279c04a8a5286bf0d1c43f41a7917e))) (q (q (ReplayFast.packedGroup 6 0x4aac03e8093912e2b1203ec0a9008a3e9c41987a3270601f4367853911fd01f6481889716ea417c1b4845880f720cc05084d3046e225c562938324f2150c272871e80f337b415f8eb2807f0a740ca8808807704bc098853c80730b2461240058a5a17d428d4003998e00fc001846d0009000e01f8003007600e403c8ce9008a063c23d846480f332c401f803b007214d402283bb27fa114428b403f800600fc03c885904b631d203cc03f007600e403c817500f6020403f81310752085461c8ce119d632643c68033040e1d0439c80ab046a40c40eb8309052e498466c407b807605d486d4079807e01e401d800100f601f40b580bb114901f601f803b21b601ee01d803900f601f442f86691f0247f48e6821519de038466c40798006110401c403f807e31ac01d803908fe03ac049807902ea3da2049c03b00f6234a03cc03b008601e403e816b014d01e601c847f0bee19a4825403f812631fc01f80788127010401d803900f220fc3478d0902d23462002c4dd000901e626e845f094e136c26e87af0f661e743b98093087500169268c8e8007000c66680030076023c2ce805f00f202aa001c0e30006052422e800519e6110c61c40058a4211740028039056200fc1cc876d0dca221c23b8c448007038c00280390fb6143428b87bd0a42000c2fb88870df21b943b692b9280e21620a4c149000a000c1d180030a42162c002803b110e1b943b68281110e1b943b6803b04ce4ae4077829103210e8e01d8c4501de30fa140cd171a124ae441f8c7e84cf00ec0778d0a834300cc10281da8007137c26e852107d622140018779074a1db4978416987d622143c292ba829332c4071c0390a6a001401d8f6b08ba11ec1e68d16800b00ec01c91cd01c6001467940e3800a00ec01c814908ba118c36080e2829313740a483b50f3d052626f84db09ba10f421d800909ee0eac3bf87b30501038e01d803924fe31d2002c4df09b61374071845f029210f421d800504cd052626f84dd0f3e1dec373877307460e94277928681c700ec01c80e308ce1b0464140e381c61db4372816881c7136c26e83ed087a10ec002809389e60e6201dc14901c611840d080930076320c23393f507db1e7c3738169910e312201dc09308c2068462a81490076137c26d84dd08be05a421e843b04cf00242798869074905a60a484610342024c22f8c550076137c26e879f0ef61b9c3b9923d0745024e23081a1007220840b4809309d6099c071814918fe345c23683cd888631120d0c1a11a01099e25b84bd104906860a480e318f211b40b488210126315401c842b0862100c68293fd07ee176467f41698126131c0a48c5500720fb4049882109be136c2158bda8127024c0b4826718a9024e0718093079a12dc26e8bef09be2f741d691330d7a06821e6c4dd17de137c5ee8381875a48620cec68506e1024e62a8093012e05241fb816901c60e4401c84dd00020f344eb868f075a120464384b707a611244e8852d0339024e0b4897d18aa05240b48a2d07ee137c51b84dd147e038c01d8391070200e404984810d1e0eb425b8c871a32341422486e900a231321e6c4df146e2f7404b89ce86172924576416980721a3c07181490722315401c84db099a2fd41fb8481190e489c65084d5225a1a4c6088bb919ce1124236830b02d1038e0a48c5500720f341f684c101c600e462a868f0d2613344e2825d15d9130626d80e3079a12045fa40e18e7e0382071cc5509be136c26984c1098e27340718a34898310ac41044818292315401c83ed87da0fdc3478d0e889f134c7d0440380be24421e6c821089e10ac01c8c1d090a052462a84dd08062fbc60683f70d1e0f32201c821089e100c01c8c1d2431113e01c8c1d08c248642274461877e2082227c82118aa137c26d84dd18061bb426484e8879b346422f8d1e8563121401c426789b62fd4520809713b1052601c84810d1e33dc62a8481079a11841588cf309aa315424083cd08c20ac42608267089e136c0a484cd1821052662a8481079a31d423082b10072118c677869302922df2133c4db04cd130662a83cd0902118426982b198ea0ac40cd84df09b613042638a34856300e4260869319ca0ac450744c1807205743498ce488c3118462a84dd098213a451f8bef012e275a274c4df09ba10ac5198bd9012e272a260c46109be136c26e84c108561324601448187821182232d3fd19fd11861e68c550fb600e4240853510b22e6400980150a1a4ff428b85f70dbe3b5c46c86f90eae131c01c84df17ba1a3c1f7872288831e2c67443cd99620ea63c5803881c317c4070844087370ea427483708073176c01c425b877631e210ac08100fe085201cc039196106466158c8718f6221c1f58002807300e44108cd1079a312401a81911906096c27c88551a2e1db425b86e52002221c2018d008323312401a81911a3e33441488d1708ca0e6c41f8d0a807f00d401f8c2a879b3344618846b0799096e0c88cd11a3e320c685803f08e20e6a01cc03904b631621e6c4dd0e590e6e442878525f5096e01c8c630072334426e846b0e5a30a201cc25b19a20644391850d0a3e00e43ed803b07ee11ac1cd87730f6611ac140403988c2145c36f86f909be0f343c687390e020fbc23085170072091c91991d10a4a2162230c50d08c250043cf87b10501) (ReplayFast.packedGroup 6 0x9cc0958585022505fe2f78041058905f633c819c82f305e40c18a2b02fe0624252817d145906260bf8a2f0312060c515862d128e1fc43f687690f8a064450f8a2d0dc24d5c5138423120d06460c4862512f106260c48a1f02fe459c4f182f1141506260c4817e830728b40c181911fc228520c8c17f03064c1c51786c90336108c513862f22ce278c48382eb099e1f5c5058a290fd2183c325417f946228b42b3817f143e0c0c54f801682ff06440bf8a2683234c4c51789790382159c4f1810b083a16cc41b8a15031f0b9c2e94183943e28b4989818283130bbc5054183a57a066c4bc8a2f05be492c513417f8db24d5a0bec4cf145105e69898a2c82e735244a18e3482db2f9c22a8bfa82d303a4918414d829a2ed46a8846d1aad05366968d3308be34c20a4c52d0da219dc48f413795be23e455a41218c3a112c63e4113950e08c2013c02710510436123870682133afc11d8e4a81e3002c05540e39d6208d4122889b087e3a1205ec051071e322446b40bb88d63e1204ec3f71129024e14b8283107101fe02f8751227101ee44e81b715b62bac55e826315cd008e2b391c08017002c03d86230226008c071407b80f60284005809300fe44b47d380bc80ff01ec05d81c30142002c03f809d227e413c335814d0d0a3e9c512885f026e07941668370813b002c2fc86cf0c420c7c08481d10f1d024e03d80a10016000404e810d0126413c28384ff0b02131489f409380f602ec04980a109a6061c03580f0821b002c35986b9024103c69c18ac4818705cc132407b801601ec05dc093004602840058001021a044405d84cd0d261a1433c880f237e2e644b780c301e2048635e807881e3134c05080930fc2375205dc12f002d024e347800a8047002c34780228007000c7c9408d80061c32042c003033d020e2ee843280fb010401e8de88047002c26a86850cf2008c03e808500f21354050800b0d7a023418f90df227e17e40419260811b05b4088800b1f02027435e800b0cf21a140e180a100020834408915d01260234137408580fa05b4088800b0f160434011869309a6028426a868512de19e40e1800102b60c14492913f037202141b580c3068a05a43fe88131c3901f6011800b00f71a4c11b402381421adc011813880f312843fe402381421adc7d3800b0d2613540e184d305f60c1489f8a25013a06249c18023026901ae3a3829f0fa5008e0928aff10e22b12005c0a100d64764011806b030a002c473402380d6060c0c2802309a601f405d850f00f22b14116827880f301ac0b681790046002c03c807a8177060c0c2925f225a4a4c05d896f0c3a2af205dd12d0afa020a03ec4d3158a03c44b7407985122042035c4d5099a008c005807b09a6056c090807d0d2a19f4344832900d61cc45ba80790d4a114c22c8fb700361aac1064079a0be0f0403c407d80fa002c69b407d80fa061c09084d301762b1203ec4d300f6002c011806b158a4e0c4b7817d24f2141c0d8820c8047008c03e86d10aa101f60118093082e028403e84d5099a002c269815b11c205220b4cd9b1d463a147488eb11b0209243a4414983b23a8c7428149112609147af8fa71d6201e4194845882932b0c55e4093899a4a4c4d887828047133426980230da210cc1df8a56804701ec03e80930aca159c011409380f601f400086970cca199c193407da1ee002e269819106a20d24090818f00164404470807c8017063c090819106920d4404981490016134c26684d50d1a1a040bf8253086602b43df89b11046450c52b816907760eb424c905f0716146457c418f824206441a48149001601ec26982fb0386063c26684d50d1a20342eb83130715063e090819106a2063c1a4809309a6085403ec18f03220d44049800b1136222403e4215805208ac47041d787820f9a0c8c093001608da049c1870016134c26a84cd02fa024c03f81910fea000409288730d8a011482f889716e906460d7800b2121024e0c7800b09a609549c18092831f05242d181218aca01ea005c175125605d403d84d3030a1e8c41991d905aa05b40bc800105f60434088812f101e0dac0618121086623841118c95001505d692c804882930c1403dc07b029105ce13787e280f701ec089817324ca01220b9c07b030a01ec0c180a109a625bc0ba8173158905d63d184d5014201ec0c1896f0292406426986a502ea1b3c47f866b100105d618382c902460d844948a5082e701ec0b6817910661354050818312de052480c84d3118a0c1c132885f021a04443f3882f0a96219a0a4c0a1002d02ee72c84d30e62226c5b183c10cb101ee26a80a1017601ec0a484cd0d2a0c7472c8f85190a322432c847116ba0754542416ba1be20d20b4c26902e505260c3807a828f175c1648d3681c3230440240bb8176175c03d834901423ebc26681470142406407084d515b9038626980a100f60cac4cc80bb038205243af875509aa03820a4c36705da29420a3d05f030e093a071d019066103861a48ad9065609ec7ef84cd15ed02ee050807d89a62b1203dc07b0142134c049407b80fa0b7c050807b2032070c05d8fa7099a13543448ac9026e20d41bb814716d901f6050807b038601f405dc67f04f2423c2be8831046101f603d84d51592225c26980491cfe3794738847116e901ee11b807b099a1e8c26a80a109a6)) (q (ReplayFast.packedGroup 6 0x1bc3468681068e0d3411a84d7018a0bf417d80c302d901be63e806f0c3905b6023816d09e1030e7d686431f5e12ec06140c5808e010c4b680150d021a342dd8693272a017c12b8347046a00b40079149038607f406281730c3a2d8c60581af2592344a0e1c131025e010c02f8257046a011c1008305038601bc30e937b18be2d8c5f3846b1815070e02f8235008e010c63e803d07861594278824d02d90056021896d00be095c1a38047002a00440e18c7d0c3a1a4c3468587256a165c8eb80c5259e10ac90c8541100233b40fd84e70aba1e820e1c04312da017c12b820f068e0d340bc81c3098e072c989907d0d262474091864103f62d345a18b6106422d920e1c04312da0d340e181d90ace31ca0e1c047046a010c4b6805f069a0054009800f151613b42a090c70ff207dc0c981f91902070c64941fb81ee14520fcc5bf0da222f42ac893083ef095c287821f1a0e07ec09482d70e3d074691381f28367153c45c417580021eda0b7c5a117cd0406005817881c71b2c3648ae0813b13441cf4075828e12e2037c5970b0e101a02dc6bd092a106a01ec06f1bda00f487a8e76807b027401e8eb300de37b416f82150cb6350448280e3077a3a6c1c1805100b636ec00f80750b3a0fcc7338eb101ba148c0b781df02024e7439786e3012247346c0416f813a08d4883938b11363a142b9804502de3e6a02dcd41007a3acc071806f1bda085471680db1d62167402d40e380de37b46a0803d1d6608541058e2d01b61a3c758409d80de37b46a087131d2200f475986a710ae38b473380751cee347448540758bf2073c296865b04160524834403d80de37b415b8527007a3a4403a809d1e8a0a8c8338e6701ea3ab204ec03d1d2201bc6f682b71d5e11bc66a4075807a3a440378ded056e3abc23781b31ced00f6037813900de181c2cd8eaf00de37b401e8541041601d43238dbb0b3a027415d82c90c2102760fc8861060d01d6757806f1bda149c15b803d08de11a475680f51cce037411291ac80df3abc0378ead00ea117c8ec8e9080eb01bc7568eaf01c639dc03a8eb30bda027203ac0e31cee05d403a8e910367242c6a04075890a14b40718e7724b23dac1de8eb111363a6c6a0852300e905d615682a51d661a4c742405d80ba1bba071d1d902ea01bc1e180e3041606cc80184850de1038e7488c8f0eee1ce42948d411c5a038c0d041b3841607dc350900312d610340e886f082eb35040ba8201041633547168e9124b2036c758417580de3ab4757817509060ef474d9219036505d603781750515038e02480e282eb121432d88af14ce211c0058f450b7e3e849cc409d9a82149c1568649236225da03ac051103901be037807502ea0272101c23501e102767598e77055a000492c8e91008232542958eaf00be15d4217870f0d6e080c2f4887d0a82243a03ac06f08f203ac03a91d91d22010464a8eb11d66323c3bb87391f963a1493b83c31b02089c63e889b013a1bc429b8201200501d60378eb31cee01d47488d41077a08ac8c8407580de3acc73b82ad1d5e0e4423580750a9220fc63e40759b820e4a037c68f0f163a4460e8ea31d6215c42a491a7095a4aec3b68779079e01bc03a88d31b0108ae0288e9a844f3a4463e889b2741085607c82151111088e27e9068813b091c04e421581f21a4c2d441f5a51a41cc64741ef8246421a04cc097013206da0f2c179055e06da0eec803144506be1508e6a8357323483e41a38226431a02cc42b0735007e00f82cf0a82323410080591a7639ec73f80330a4e077439b86f50eea433c73883bd23ee39ca02cc2cf0272150464682cf0402049400f91fd00b206bc0d1848700161a4202cce7b1cf21bfc738401f803e0b3c28a805919220b3c10080f10d1e220a02ccc910abe007c16781ab0346048c408811f00b206bc0e781d903de352c0f2861f102e04e20f2c1ab0346048c40881af023e352c1208f69114615fc29f849f099e120c12983c2803f0b3c64881ab0346048c408811f040201640d781cf1ad60a3400581e5003e08d410d805f093e34ec739896912e9007e1008891044e127c69d8e7f1ce6149c02888d70156007a0f2cc91059e048c08f81af034635ac7ec81250402159c09c8f690d22220c0bd81911cf635dc4168e7b1ce21c6c73c41d98402017c44141d18a82073c2a2884a83870da4457851511ce017c07492771a0d06e6365865118d221120d8c06b195504ce0f5871116b22d2c83586bd043609dc4008132834b2d945a688f91619067e02f82dd2746104a0cec3d921ce0f2207bc2ad0c3101fe0c8805f0fee14ac153868900fe18e431b89130016017c2d5857b075e19f419486890d2a10cc0008049082249641e582a9035a24041ce80f683231b4c02f859d03221fdc32b89128323167403f4189808a02ac053805f1a69060e91c8e9882271b4409c81130b3a3f342b280e10b7e000400b85590a9e0f0421684310252060c2cb821d043e0014079902b12c21fe4301800f0386029c41a81f30a2a2d8a0c1d0a504ae09540d281af03e9044e2df85770aca000400b85590a9e146c10f891d214903862df80010f8e1b5c2df800101c2155c2a685650b7e0004139822f06fe097c10f811282ab06944ab4009a3761cdc004831480e701cc294823906b504ae0aa837282271b5c2ab854d061a) (ReplayFast.packedGroup 6 0x5cc54f81c502e605bc0d280b113862ef411a8201124215945f4924b17ae26c48a185c9019208740f6801f07fa165431d842703b106965de81c5138607040b7856517d24df43b287c50b6a1b340d285d4838b2f9c0b78f7d0ace202a0b9c173034b10743958be682e72f9c005817902e62fa4573816f034a071498c8bbc838b270c366803e834b1b4c0b98be917d61b24005817915ce05bc9ab89c3034e2f5c26380b917ca00fc0a28bbd0c6a0cac61b41738016270c0b98ae702f2069c0de81a5177a422c1b387670e12035405c8bd7085a00f20d2d0e302dd05ce0b78173177a06948718be8834b05cc5de8ae702de270c0d280b1038a30dc0bc834312a22ea20d2c1c902de1eec1808b8d17d60b945ae4173938605cc5f4931317cd05ce57381010d9a070416f8172831f0d341bc416f82de2a1437d89c3177a07045f386d926264d5c085883717d22f5c20e8b8d0b66063a0b7c16f007a07dc2188be682df07dc0d29313083a08440b741f797ce07dc20e81a525bd07de54281f7177a2d749da81d515cd07de4e18be7007a2fa40fb924b08562f5a0d2c6d317cd066e690803c8013148c0049388829f18740fd81790f72069209dc13b0016279a09dc13b1542053c056862d044e2a6c252898d037a29ac3078aab040629fc19d82ef0c99053e55586d914d6089c54d80ff131a4d5c54a8a8d0352131c553413b9556089c54d898d098e1cac5468aa7083a025c09d819b152a02e40d4846d029d04ee4c68aab03962a3404b84c7154e056c04f872b0da6089c54d824127e618dc03687151b9229ac1e380ff152a358c204813a84832aac2638aa7028a26345468097040629fc0568a6b0d960bbc50e41558482055486a42418b8625042e3840e844f133c5554203a7b60264101833f14d5080e0ad93db131a0d8c263900d154e10740a28635017210ac54a41f7950a0bcc5f54173812a4afc19e829d0ece0654390815da5ee057a0a9c6330c0905260059280825b21dc36a8fe48127024c74b4037865a327a00ec0270b4e240c005825d03120072013c59d006e00040a983bd078200f40969313068a16f4013412d82a60f042b28561077a002c05585590b3a00dc09682410291054e00580ab0b3a054a0a4c88f02924c4c4334149a71a090a096c149025a16741e08153800a240a0a4c59d006e00f49a1888f02a60d142b290891362450c20b90030e4904b62df895f0156158c8484037840625ba00ec6d10016001400085650cb61a3c3038679044e00747e6814902e617e42fb806b2626283c07981c705be0c1c401812d09ce193c5aa401d8aca002c3688679044e14b405585dd03ee10c490691db046a0dc422e87270e3a01ac5348dc5040a2e72002c68f0cb61b4433c85bb00161a4c12e896f036e00042b285cd044e00dc00e85f50ffa0dc4002845d099e11dc2b58a5107fe122c09e85931b0e05746f8401d80161b443498679044e09744b7852d0cb6177400e8c7d22b201ac55e42278aca121431480791f4207dc2de82270d05092628882da81273a4c0498e608483431c8f58db08133092457d824d083a2c1c0858b0b04822c0425284d3036e266c04c80ab1b090936126800b036d0936583815b1336026457781bd04922bec1208b010da6131c582935715ea02e41e380d5215212c2124c4cf160d09065838241099e2bea120cb0704824ef458381cb212a2c1c1208ac716160df417f8a5305ee183c269845d1f42407c34987f907610906269899b15c20904585810b063e10745688ac7036e06f411682e106ce1d9c04c8ff084832b8407184d3036e266c2638b050132051497e8ce28133026404a8aee83cb07949f081828387090415681c2848b0bcc3d4836f0d52128a059c0b3016a477a121c96d0bc506363d68709091e06640c680d48477002c18741d381d2055c0e94111938210ca02bc057022108e62b28016846f09540c08256846310cc117c8e1007908b619d8339036d05b61598f76803b00740b641f588be07d2115c2430df906a621081a8844f04941b041d383a6116a112c365184d085607b856e83f314b441541f78bca204a0e6cf671219070e6f98e6d053209020dfc0f70579068e56682e515e1060e22389a6813702644ce809b12fd02b655684c7155a060c54781c314be4c1c557898f084a134c0df80ab14aa16444f4809b099e2a740e686e1155207dc54b80ad0856066c0d18dce83ef10942d980b90f2a1a6430941c3931e2ab40c181c3260e2aba0e1c1bf14aa2ab40c181cd0dc20dec269834313d22a3c539842512a106fe55693db03072a3c55684d313d22a045db8a81155a134c4f481bf0386060c55786cd06da1d9c474898e83872a3c0c18aaf084a263a0d1c4371545060e9898aac82db05b43d141738da225142f3816d8c3e316a0acd1d9027104be1e085670ac20ef401e810b11c214bc09c891d0f16330c20c411580160d4a088cd5310d63552065c1a3025100560888115002903161f88c932372060a061c73d05420ec205ece7d1a7639c473a806f8ae2201a029d3791a7e3a5c746852301790056021896d002a04c409782df00be095c1a3834d046a011c0098011001e03e4349868d272a01bc0bc84f10186131c989935702b20e1c065857304da05cc3798053177a2fa465a8ba88187010c023896d00be095c00a812f0262)))) (q (q (q (ReplayFast.packedGroup 6 0x2363a7808c829b17fc6f340e38d9a038c571413f808e1a72095c52303bd049e00a863e8243108465f411f81ca220a076c21b0ce9031603e81de815f012412e8026814b001409c403b90a202ba01bc5c107f900b60d18abc800b0074024812b0d6a1a4c00283c1239a4b7c4b6896f005200f2002c65b003a14b40959291001614ec35e8705009200143149035005a0c3c090402d890a44fc17d8f8100163e8434982ff009200b48a186830d8210cc4b6896f098e01ea016c00b0402012425a8037035a00ec4b6932101d9001632d801d0a5a04ac948800b0d260bfc17d82010a761aec3828001009240cc01680a5096a00dc2fc915903de05442e284cf02e20014062403780164124076803704b90296090920d0156289401bc2c104a900b632d801d0a5a04ac94890cb2066002c34982ff04021c14000804905be450c3388271115617dc2fc9049027e0efc04181270966072c08f814f046a206c016803700d64ba40a685f30a46029406d88d707d60144720403780d600da0a7c0ab01da10d40d8413f8cb60074296812b25221c148a186b525be020c062412b8cb60074000868503f219e43fe85f50a0e1c7c267837108ee0bec3229219077e0eb411740eb8916358200ec693003900161e08005086503162b2822e814b4e2439b86f501b647dc71e40a18172024e2d98ff92181022e10389388043028427f852b0042082c04590c70032476c445408b814a008410584fd059e0d34297850109fe073c05088ed0ab20c1c16887bf0b9209ac3cd830f096610cc02bc8e1253e066a010c55f02720054050802101d611e408b4021804239ec0958501014a04e492f852f0a56015c1258c9d1ce6397473881f51cf1015e11a8d9f03f6324a029d1db01950086052834d025600842ae855f0a5e14042a08c8d00a60a4c7d7925f1a2241743614053906a437c35992df0ab200f40fd8730804305bc09f805303d614ac052850109fe222c0108d0704ae04ac8f78565083a0d34195852f0142053a029c13f057614ac0b78257014a0d34095852f0a02150411a8173191a0efc83e8c210272497c46e805309960744640405380a6015c0fd8c17011633b202bc8a91ea2015c1fb82070125014e0628057040e014a062c1fb018905ce285813e82df02941a6812b014204fc28084ff0a82073c47683270ab206ec48e8139191a497c41e82d90d7a0b4a09fc0a5069a140427f81cf11da0c9c41a40a58a560284052820b04ba34d40f440a5814a14ac095825d014204fc29588330a0215042e7920d226207f209fc52b04ba095405084ff025647cc13488330f4614bc2808541059e13f41878341241a04d4275801d08660efc1fe888111ea151c5ba40a58a560954095825d0f46029469a813f014208d49da852f0a56436c1a08037007a219439884c7244d04fe295812b0a0202849a7825c825714ac9b681cf09fe140419390c7068e173c12e411d85fa3e4204fcfaf04c902160e5809e807f00fc08e93b5007f274c0058a3b037a2f3401f8b77067604ec17683670ece1c840d28c14807f305401f800b1476274c0428099012a06f45bb833f021610747f8876702562f341b3803f05c20c7c5ca412b810a04760058191147500fe0428099182a00fc8728bcc807f1d6460c800b1476274c365803e810b02149da8bcc810b02140b9800116ee0b840c98b94810b0d944e9812b181e159c60c862d033e1d8c3a78c15010a02dc0b780b0810b159c60c819f0ec61d3c3b3812b181e0d544e9800b147606f47be8b95023a446c042827b027e050c0f68bb28257159c09581cb182904ae60a909501f230640cf87670e42002c51d89d3098e304c095801e834b002c51d89d3098e304c9e9801e833f1b2c0058a3b264a2dda0cbc12508ad064600f8099182a2ddc19f86d513a6025c2638c13028a430c4e9863501724d5c600417398320bbc5bb416f93a6066405c816f18022e54527891882df02dc05c80b10f923002095c14502c101fe18d8600809301242b28196809301fc01e804900fe064447083bd033d03f633580ec80bf1e0447e82b707a9007e0d2817300be03f4058801f26da236a00fc01f02de07240b981d9068e2ea40058179038a2fac00f82df034a2ef44e181c106ce1d7c3aa87670f2e1d8c3a780fd01622d7411a827d2296466c18881e103ee085c0958e6483b305bc00f82fb171a0b7c0d28bbd138607041b387670f2e1d8c3a780fd01622d740b9805f03ee4db472f827d175103f600580fc83930bec5c640fd93862d740d28bbd0382007c16f816f0402248c0bc833b06ce1d8c3b3875f0e9e1e5c3aa81c517d60bec5c6862f04fe072407e81f703b22ea48cd827d03ce34e4188821323bd076600f82df034a2ef44e181c116ba05e419d83670ec61d3c3b3879703ee03e481981d883ef05bc00f82fb171a270c16f827b1fb2446c5f192190aca0e841d68be908022f5a0ecc1ed02e507260b7801f1386071417d8b8d17d60b7c0d28bbd03822d740bc833b06ce1d8c3a7874d02e608d410081d902620054940866d035a07245d481ed868e41220e4d19b04fa0ae40f381c91a7107660b7801f1386071417d8b8d17d60b7c0d28bbd03822d740bc833b06ce1d8c3a7874d02e608d41008de71a560d1c5d4919b03ce0ae40e4c60d11ad071600f830502dd06960b782ff003f) (ReplayFast.packedGroup 6 0x21426981790f720b7c9898b6506760d9c3b38709138e0f0c20e842b17be3f6c026806f106e451c5fe8bf1076e024a037c08509a605e43dc82df26262d9419d83670ebe3ffc3b3872101f22e4405f8b23115a41d45fb80ed175d000e11d8d29000a04a4092815326260bfc17b8303201a1c7c1b483bf14e201c40018b6518160ecc2b88d1280074034215841d06060bdc0a987f305be01bc0b189a716b6000c0e34071846a396432f80c080df0e14806842b00de2d6c60588a10eda49ac689406fa01a107418182f705fe054c3f982df00e202340568a650d92302c03780a0811b0b7c0a987f305ee0c0c806841d00e2033426981790122033c0308003038e2e4c1ac8145181622843b686e30282046c046827e828b18ac318913317e5000e2d986c9120e02843eb87dd0ae21d3c3f487970802000c59d81450c5618b48998b8e828b192c3078093899e007a001c6c906b218bc001864b0bd616643e687d106961ce416182a11f8101c64da89c9134e1b2431789070fae1d3c13f80710322024a026c2df02760c1417d804c809f182c7e1404d926a2d945fe8b910c2a18bc3b1874f04fe477c026804f230504a6092823b02a6001469487f302520e5c3bb86f7028a054c6a387031c65051611d8d2902a600143f9812502520e5c3b987b309a605e4989854104163aec75f814f0c8e15a427e81af274208d40c1412982a63a5a092c23b02a6476430e40858016049400f8085027a2f0a042cbc7010a2f0a092c4cf178503fe0ac812881f703ec0af40858c8e03fc5df812509a605e42638bc1028a1b4c9ab8bbb0e5610749898bc503fa183c0428c81120e1f5c3ee87e90eba41f42ad93d9156d0216269817901fe2efc042812513761b4c9ab8bbb01721cac20e84c717824c4c0d48bc502a61ee47be8b8520fa144c3ad8b9f0422035404a8adb068e0d7c0fb81e9234e2c64107849d222a0e842db42118e121f7485540ff8da64d5c5dd84d302f2131c5e0872b083a4c4c5e2843703fa04f407f8bc7094a183c23987a70f8a241a0d4cbc50d922f1c5e1800b027b04f436c93570ace00e441b845d042203e422787f9025e261453b89e10352131c53d4211814a4e3a09ec45d0ace20dc01c8a750422113c3fc812f825e04f42c483b0842300e4011938e84072d5410884c7040508469898b5484071d4c0fec9a516a62d5c5a68b4f05d22d543cc870b09a60484504419d817206720fcc009027107de1a3912283eb00a404f834483e7008c0a988c4804719e434786930d9e008c2dd85328047186c40a868f0d26188c2c080050046095400b4121837a0482071c5cd01c501fe03f880083d3012412c412d82a604b20f3c153233d02162698084804314b401041df8b3a48ba0eec15303e5076619189be83a303a443641b5840a21320cec41f0f2905be3ec8e4a818b200c06281dc8137026c0bc8af1012a27220a9c59d02a61fda0aad3951d3234fc1568617235e25da0a9c5670369041e17384e081bb002c0c4401b851a0a3c00d922a818b07044be400980160024100830f015608d40248005041603743f9938f1e0e031206ec0090aca4834213804523920f041de803d02ea133c47040c79eea32f2062cd3f128638a2004c0c50012109c8e483bd078200f4267819c801303140558235009200144b4830f00fa076c39b8775241a031c9c78c8f1a7e001411a804912d201f40ed87370eea4e3c647896500123a5a063c005009234ac6f88de90ada3c1c6f5905f23aa143c2c1804b18c9031618780ab27aa48348ed8005018a136408380dd1a56031c7fe41078762031e0b780c681bb08d43b5816f018e4e3432a8e2f040a350a063c52f008a431c37787f925561a6c06386bb02a636ea062d1db015608d41878005271e0764024896902aa031439b902700fa074409e81070dde037473041d99bd2074689b800502ab054437785d6800300040aa412d800204b20d9c0010365073e00083268393000419241c5800208a20ddc001117906c600083b8835b000449841a5800219ba0d1c0011161059600088aa81df000445140cb8002131205ece71040e34fa03bc591003d014e78b82a11d950076078801d02ca01da00ec01d239a1594005805280ef4c4c2ce89030016476c2b286d10b3a1a049ea80770b7e3f347dd837107821c7406540838d8e02f203bc00b23b61594863809f01060c3c03b409f8da2167428240838aca04a427683c107b200f203bc59d0d021b4400580f1071a476c2b290c727aa01dc02583c1007a3e8c1ec81510aaa2d8a03bc5bb241a16748df91c90ab201dc28785b90526253c2f380ef20be15e203bc59d00ee020428283de80ef472490691bf09ae476c2dd859d129e01dc819890080ef159486385fb089a19cc64d85bd010600f42b083e3013e01da0cfc2ed05de02b2059c0330165066e864932e8327239443d4191a4460fbc2b8912a82e7191c25441718a521bac082416f88ea4722090c0970241053e23584aa825f001427640578466095c110921480730f04097865d25be001417e80010ac20ef48ec90cb00721064271866f0f1e015a01cc6bb23b2154c1de8561078214bc09780050cba195c1828001029e1b7c2c1851b0c0a1aec01e92df060a23841e48731211200e40a8c781040a12e20a7c3c1077a04bc8ec90cb082a158432e92df045d)) (q (ReplayFast.packedGroup 6 0x146c4807500d211a406d82010c8e41a46b34045802247341de8045078200f48ec808b0012061c69b83d1241a05d44d4408b8022473402283c1007a14bc8ec8189112e02742d2407f8012037203ac2b7000d00d612e800b21fe03f443c82608053022c267800b015601d4265845d00521b3c24189130c8e054c00e803518fa1e9430e934900fe302c0bf8966806b054c00e8aed006a0432014c4cf0016024404580750656132c0148153003a02ac72c8035244e1c1c68983ef138900a600881b7005200f421983bf14ae0c2c4cc8b03156a02dc431409182a60074045800b015601d4048809301360bc40fd82ad1f0a04fc3d28c5e81270ab46c4409182a602ac047c011023e157c00b408b8022133c0a9800b015601d42eb8d370d1a1a04045803d005223846788e5922024ca4413408b8782133c2448011099611e42eb90091fb220641d68111045d01d60a992d7099e002c03a896f061501d66c482b31af101ce30e801e809722843b887cf07ee147c2c6401b82a60072003c0071d32225c69b804b0402012400e8745003501760088222809734dc02488970bae001c74c938f1a92012c3538f85021201d44aa404b8022001c9c78ebd1a6e175c9ca8e991be64ae4783877302a21ecc2a0805d09fa03d42b48ea102e63ae2003c8971a6e012402583c1007a001c00dc0091b11001e44b85d71a9203441fa8007040205440a3801b06120c5c0b74007a08a177c39b800725cd004e009800900e50226164801a80e70144009801100e60224343867b0b7636ca044c34702720044039836924be07ea039c0230d9e3ba469b81d103f5014626780510046189c534800500220392028c01303f200442678013068e0d341a88251046a002441e8731123a00f4028894105a501460088731007a24741b483c105a6497c04186bd02d5004e0398043014a133c03980a300860114009808f00221224819813902a6132c0f980890cbe07b41839009112e04440284089802204e416f81f326160d0439893b50022031410182250ece286c5078ff1135901ce0a9806780161afa032c01104610156008843280a31cc401e404f815208dc053402782da207c14d8e6c803b351c00e8065004d00d6008807312de396411a8cf1022a242492f82f505f20da200ec06500a200d41df8e9f003a081c73e823b00ca3a5c01a8ebb077e3a7c00e82071cfa081471992bb0ee61f0c3bb8739000a3afc23587f300a2361c06c8e89009e39640ea8169272639aa027c0651d2e00d41df8e9f003a081c73e805125761ddc39c80051d7e036474482051c6648240d786ef0592015418c8386806b019474b8035011211741ca87770e72019c0278e7c80cf014411d806680e7002c0218235087e3e6c9c1406780ca3a5c01a808908ba0e543bb8739007a01446c38793011639f40028ebf00e6019c06c8e491c663a240b481af134d022e0328e97006a022422e83950eee1ce4027c9770116013a044c03d00ca3aec1e1801100ca3a5c028801f08be11ac75b8ebf000a47f41d6849720fa2382032d1d900a304e4025800511923afc74b8d471be2009c0288d8710aa1ddc38b8843056e0a5404a901680a304e46a38df100963a5c0028ebf11e608147198843046a0adc3f98ebb020a0a8c0ad8e6b22ea1bba027cebf0d263a22025c0111be204e40028ebf056e25a42978d470e9638cc01c8704804f3aec74b8529004e37c495c87770e72013c0b8804b22fd013e294803503b6210c1038ebf000a39f2025c23502e2056c055402780963afc360804b1d7e3a5c2948d870c3a009c64787770e721a4c744896f0456068444c8e6b1c66497473e404b80223a5c867846b0eda1ddc372879d0e7225dc73e823b1b0e31f430e80d91d1206140258eb70bda0efc74f851d00a2123410583a50876160c081404b92e211e412b81a6804f11ac22f8ebf183a3ada00ece9700a214a41c74019877a194a008c04b07821b74025804f0da201942dc83c10aa2027c01e852f0122009c0028565003a16741a283d91cb23e14994933326120c240088019034631c4863847d08ba1cf469182851909012e048804f000a1674044801d0c3a012c00f931315da45f405d8c888123022400e859d012218740488089003a16740eb4091820203cc00e859d04ba0cac12b8085009e0b7c3dc83670ebe3ffc107804f013e4c4c0f181bb0da215942df80e1043e0dc438c863d0365013e079856506ba02440ac80890aca013c2b08c80809f16742e68d3b1cea39c473e8571009d02460488089078200742ce861c8123056407f8565022636c2046c32b03e5022604f8597011200742ce825704710226005859701e602349db93b10112167400e82570aca02bc271811510f61c64368831a811b03cc2ce8597003a095c0468005015e045436884cb098e0d5c33a834515f200f42ac83c10bba074c9c7408d811a00742ce8e58811b027c2cb4071816a035a027c035076501360058a228007134c092817900061ee40428129009a01bc123804e80df0b7c9be87670e42134c0bc80f90db2042c9ab841d1092174c83a85ad174e0694271404f824a000c04284d302f21ee416f804d02a600143f9812900de0e141e1841d085621242e98be116b61aa42d785b1009e052a026c4d302f208ec6949313138e024404a8099009a01be1df872a809b) (ReplayFast.packedGroup 6 0xb631782eb128d007e016803105be2a7c10189ad03820254366803f06da1d9c3908b6300620b7c00f8351068e283c5a380970286057200fc09504061b345b1803105be007c4d681f3113e30d4534813300162c440c58a0e807f080c01882df065607cc44f8c3514d240ac0058139143600541068389208207c41434031806200fc17f8019158a00fc04a801f135a080c3668625008a2c440288875032a066405c8b6b228626c458987c903c2083c5a38b3f058e002c50d4051935a2d8c04b800b141d01164d68095040618943b287c5003e140a01fc01f007a006456293b5077e26b404a801f14d2080c31287650f8a140c58887630e761b3401f885316d6450c0f08208807f26b404a801f14d2080c31287650f8a140c58881c100c601844248b6b16c61ca404a801f040626b40e08a6914da163c2e985b10d52212431287630e9e1eac36688cf02561cbc39b87350dca13ec3da87c3074e00fc0e3824516661a2c304800b094e283c2498097033221d201fc03105fa01b401f8b3e806300c409c403fa30a2de2018c031040226b404a8045040618943b387090e4200fc0e386c90016283c07c801f119e2d8c03c814102c100c64d68095008a080c31287650f8a1d9c3cb803f038e1b240058a0f037a34ec00f8a690f5201841228b331fda241c2e885b10b5e147c588801700622d8c04b80511aed00c65b581c716ea139c235860900623fac2e583c11ded011600c8a9f158900fe04a80f90016283c2a985670aba29a400b802303e60c7c1a3812d167e2d1c10186cd020d00c604a89ad07420eb42008b6a805b0064562401f8006028a008c01b0c39000e016801105be054c00c803101f2131c267872b09a610ac01f812502f2000c17f8f7d060a021403d87b90089000e00880310e56131c215803f024a133c00f84d302f20b7c00c80f900b200e4181813d011a0d3c7d087b906ce1d9c3908167115a000c0938aea80b30044018872b098e10ac01f812500b24ed408c901e80b30164183801080b30044018872b098e10ac01f812509a605e401682df02a6006407c841d05fa3f8404287b901161d9c3b287210f8a41d402c835f065a22b45d5404581160d7c3b3832d0e4222b483a8baa807f12f43f28386805b0014008c153003200c43958011005a008c02286930f160de47be86c104ba2274041402d80e6004400c80310e56131c27584cf09a60d3c215856711a60f7445b8f7d1ff6247436281dd003e05ec00a802c80230044349872b006210ac26384eb099e134c00b8ffb123a26dc0c786c5102e0d3c348808107ba20d40ee817b003d004600881f3099e029a008c07302a600c400883790da6131c01f81f3099e134c43f88330f460d3c40088d321be01dc41a8d99065901ce01884cf09a60d3c0e2403fa812469c332869680631cac1e0872b09d604d401f80310f7e10ac0919095099e131c86586c502720024349815320be007c32b8a890a1e0f6c30e40318e5600c401f869302a6131c27584cf013204e4865909500121b1482f8072807f00fc04cc3c10e5500fe052803e80b30264572890715e100fe3958153002210ac26384cf0da6134c34b887f007e144c261403f8d2e19843d1803f003e02b490686b10682027a008c72b002200c44198058815b245c21a803f0d2e0dd433082b5013f28344d58b73033a2da2047c5cb0921022e30a937d011501de1248435003d019604c8019846a03c405680b302a63e1472c801d011e321466e80770032322425782a310ba027a00cc153016a396411a806507820062047c0ad02a63e148be801d0016023c32386fb0072126c644809f08d605fa047c0ad02a63e148be800b046a02dc01481e5011d02de00e807708d61e1c644408f917602cc0a98db7016a00740568f850a3e39648be823508ba00a4051874b038e00f46b38649011e0f040b48c890666027a05ac0ad02a63e148be801d0e56133c03b846b07823222059c15312dd02b611a869312de09e429881de813f091c6ba407780ee00fa03cc09701a602cc43a406f80f20d3c02487331cb220ec04c82df013e01bc56f822d015a0f944248af2815b26c40fa8137013101be04c873300921cac26386d307824d5c1df842907ba486430e89dd00de2b6a04fc099157626449be924b0eca2afc3e289b11562140c20e872b158901e602487331cb2001401484cf158900ee005803b00f202060e5800b0046133c0f986811282213c48e8139002a19b203cc0a9018a262c53e89e503e60cac85c876711d22a2a01dc41d0216027a008c0ad0996008c89f86850d26133425f803b008a19e434791c100f217e40088081069e0292040c85119a62d2401e823d03e900468e6808100220f0a056d2270d261a3c12a92270076011405680af83ea00f2056c6930d1e4e0a01dc023099e131c2698005227e0f841a781388023004401d40ab80221c1201fc011007d02a6008813a8133004404c402b802200aa053c011115d028e0088730814300441b4409f80220f2204ec011240d026e0089068812b00445bf409380222f4a048c0111669022e0088bfc80d300445228432808b00c40be86930d1e011433180a4808b1a1401880230ff900c600884052692131c219401b803600442c591d9078214bc01e83f5008a34946ae83e71b0a00c436f8d8301be118c29182ab1aee))) (q (q (ReplayFast.packedGroup 6 0xbec00740298092095410d82fb229100463f9801f003201f4437833703b634f46f387370eea4ae455c400f803e001c0008153001e005c12a821b065e239a007c001003e001c10681eb11ce3e0409c400780020044024801f000e1174007801d0a46001444b81490086009601a80191a7a250c7134007800e007c0088001000a08fc009c01900260acc74c83b11e0d004e00c80ea800f007c008804900020804003845d000a004c07491bf003a00d46bc87451d01004e00282fb0081003e22e801f01ea0b2419a801300a203a40a4800f018d004e0f99158800f0064100801f0022012400080050fe6082c7838007056635544a18e3e800f00647838049000a1fcc0038d3c80230004008801f11ce17e40f7910c8023000400f801311ce04e4930801702a6004463b4013841a150400985f9126604e4242831f2381004e00088e7003d004669a90da800f250c71d40018016000400980070022452418b831901d2009400a810f00dd00961b583868003001c0089149062e004c538850101d2009400b8015029235bc000809a804b004c003801122920c5c7ec8f810032007c0a982010052247413a86b51282434496c817b004900a60038011068e4522009c00b000e00440099149062e29c42fe8f81005e00a405086db00dd00be0098007005200448a4831705fe01ba014c0130022054c00480568027001c008831914e200a44088177002500a601780a08027001c0088a710a123e0400f8153041a07fc7d091db00ae00a2008c00b002200ec003803d1fc2004a01ec2c901d200540a48d6f06d604c426580868023002c01d80071fc20044009d25300dd0046003803b02620b2c07481570022054c00a8149068e004c62587be807700440038017002a052422e8019003e3f84016803b033e39c4783807b09d900ee0038011002e0054774814880230bec10681eb0402001c01d8149002a004201dc2010022001c22e820100323c1c349834724be17a40aa8e70800f1a4c00340318a5a00bc04d400783f204e4024803b003200c41008019003e012400e8075000e1e046ae804b1ffa378418b8088806300c4783403b92ca007a018c1cd0e8a2322008c019000629442b3803b008a0064001803115fe002c00f80111eda40cc865803d075a0e045b7881900b6064c035403d8032000c0fa803e80230064001803115fe07d401e805500160d3c5c1800303ea00f40a983ad070210a422681cf00d20044576403180ca0064071800b0006031401b85b5003e00a430f8047000a247410681cf03c201342ea841d00620d12026c5b50faa1f7c7ff87690f96264c4ce82ef26f9011e00f80a50051011601d80190006011400c800305f639ec56f8047161101164cc8adf1612291c567862f037100ee00193b522ce00645284037800600dc0268b1c806f000c01b8b37003e002c1778365018a011401d89a11166281459086250ece1c24366842500f2050431287670e121c8419d86cd084a025c07d8078806f00ec2b38036809b0064001803b006e0bfc54f8ab4808f0bbc00f403b8006080401d93b500322ad2022c003012101062cf801e8077000c0488b21005a00ec0e08425008207cc19590b90ece07cc195800b007623a4502404180162814016803b03821b3401b8019186a0dbc3b387090e4210940a9809701aa2ad459b8195048a2ccc03b80b108de058201dc003134100de0018a5c805f007c09c856702a6007400c85530066002c37d803b005a13b405e82ed035614840208d3b006e01146bb804d0eda1ddc372802f1b820efc02a8e7307f613d49104037803220f40414031806600dc1eb83d30062135a019c159078200f403f8033008e00cc2418c7080670f041de8061000a14bc01c80ab0066007c0028061046a054c00e80070f0212e428f87ea8067007c11a815304ba017c00d801d07d2147c03180d11afa359c01981b5040a1aba031c13f02c5018600183c1003202ba026c8a10f823492022c01b1b3d00c69cf80ee805b000c018801915be26fc0168045088a2f2405c81f306560d1c5d1814300e618d2022c01f0062000c00c8adf005a01840cb8bd103e60c7c1a38b8917460b8c0cd81d88063000c026402d800626fc01681bd009900b6001804d00062f5404e807100c202045e589bf00da00b483880311792241c3eb87dd0fd21e5c20083a1228e44cc9d2862b008900c6040800317962f540169071013a01c403089bf00da2dbc1d689c1010a18ac5c493a50e862c747cb83c500621fbc022c08b0c9500c604b87210e121e4406a83f9032a11b40b0402d800601c40308bd501022f2c4df806d005a2f44316804507f6023435185d10b5e16c403187ef0f5a1c2401880850b1e025c0c680d5087206640474063800601845ea8081179600b45e8809d00c5023604e87d70fd2018a022c9bf17920114042402d80062f544df807100c202343eb87dd0fd21e5c0168b891382451c5658bc8811b000c5ea806100e201b44838bc913824e941838e7a8117183c00f406380c6313a040c00302a600640428adf00ef004c0088013099601da03dc021013501de913825680e7025c04240718006024a036c0030126000c4df84250109018e178801e80c3000c53e405381ee014a02cc1c3003d0146437814c808b048480a8906803f000c00f403f80aa00f2018c06100e1) (ReplayFast.packedGroup 4 0x26004825d0476004a004c00903ce002400d8005001d006e00880a905be00b40048257041e006c4c39157249600dc54185c90192008c09880150072039c65283068047004405482df005a002412b820f0036261c8ab80370002175c29a8022805700649bc8028804f0004061402384ae087c10e821b00220004011867b0d0e0c1c0d88841035900461008001003e004401381391dea1a3c015804300cd009e0138201003e00441068033000e1a3c015804303024a2c2968541000249ec027920d107a476c0e4834f081605940ff402b8066220c14b8029003200044b393788053000473082971ce1009e0088138800f006400f800101ee016410a8f0702a611740bd9331000d004600f80010022001401340118012012401980050021009600080050bad004e000806a8023007c100800f8002007438387451815001e00081bf00a61d1410a40018066003c002800f0092007c00c8007000200a40088897004a1ccc00e8013006a35e402e80891d163a0402581a509c609ac7224013803e04bc00940258092095410d914924be0bf405040118052003c000801103e60172008c011001e01243f9801f000200ac3998024805708ec0154011801e012400080108053003c024801f000e0004100820b002200a43998035005e3f641248012805f)) (q (ReplayFast.packedGroup 2 0x74014802b0a460fdc00289431acd000600f800300220004276803103f5001600f8003000234ec14b800c8007000400c801d0012007c012800504761c1c0198c0b07ee000c57640098012007c0128005004e08ec008800f0cae04742a0825704d60084065400f802201ea004c01f00320044004800314a1) (ReplayFast.packedGroup 1 0x1530022000c0198017000204e40058015000a483435f81170432001a002c0030022000400b80330032007c12e80070062))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28280 : (runProg 6 (evenMask 217) (s28280,get4 s28280 0) p28280).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H3_R1_H3_R1.H2 := by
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
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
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
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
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
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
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
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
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
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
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
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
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
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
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
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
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
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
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
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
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
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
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
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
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
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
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
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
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
  have Z2539 := (m.upC 48 1 [32, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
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
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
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
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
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
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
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
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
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
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3365 := (m.bitC 4 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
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
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4611 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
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
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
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
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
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
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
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
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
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
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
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
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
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
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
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
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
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
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6069 := (m.poolC false [5, 36] [30] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6239 := (m.poolC false [18, 23] [46] 0 0 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6331 := (m.poolC false [20, 43] [46] 0 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6359 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6360 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6383 := (m.poolC false [23, 43] [46] 0 0 (by decide))
  have Z6384 := (m.poolC false [23, 43] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6407 := (m.poolC false [24, 29] [46] 0 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [18, 23, 40] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [20, 27, 40] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [23, 24, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [23, 24, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [23, 36, 40] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [24, 27, 36] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [24, 27, 40] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [24, 29, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [24, 36, 39] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [27, 36, 40] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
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
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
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
  have u52 := (R u116 Z2647 116)
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R u49 (R u18 (R u1 Z821 1) 18) 49)
  have good : Claims4 f s28280 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z3978 u72 72),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z970,Z5086,Z970,Z970⟩,⟨Z2002,Z5820,Z2002,Z2002⟩,⟨(R u113 Z2956 113),Z7118,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u65 Z227 65),(R Z4258 u90 90),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1257 u17 17),Z5266,(R Z1257 u17 17),(R Z1257 u17 17)⟩,⟨(R u110 Z2179 110),Z6148,(R u110 Z2179 110),(R u110 Z2179 110)⟩,⟨(R u126 (R u110 Z3213 110) 126),(R (R Z7512 u24 24) u88 88),(R u126 (R u110 Z3213 110) 126),(R u126 (R u110 Z3213 110) 126)⟩⟩,⟨⟨(R Z480 u12 12),(R Z4498 u48 48),(R Z480 u12 12),(R Z480 u12 12)⟩,⟨Z1438,Z5405,Z1438,Z1438⟩,⟨(R u113 Z2527 113),(R Z6583 u108 108),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3380,Z7650,Z3380,Z3380⟩⟩,⟨⟨Z714,(R Z4768 u72 72),Z714,Z714⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5582 u48 48) u90 90),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2739 113),(R (R Z6952 u24 24) u88 88),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3649⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4022 u72 72),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1057,Z5141,Z1057,Z1057⟩,⟨Z2034,(R Z5858 u48 48),Z2034,Z2034⟩,⟨(R u126 Z3002 126),(R (R Z7293 u24 24) u88 88),(R u126 Z3002 126),(R u126 Z3002 126)⟩⟩,⟨⟨Z281,(R Z4314 u90 90),Z281,Z281⟩,⟨(R u18 Z1297 18),Z5300,(R u18 Z1297 18),(R u18 Z1297 18)⟩,⟨(R Z2240 u108 108),Z6343,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u63 Z3236 63),(R (R Z7538 u24 24) u88 88),(R u63 Z3236 63),(R u63 Z3236 63)⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),(R Z4594 u102 102),(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨Z1490,(R (R Z5477 u48 48) u102 102),Z1490,Z1490⟩,⟨(R u49 Z2547 49),(R Z6688 u108 108),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3456,Z7695,Z3456,Z3456⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z4809 u48 48) u72 72),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1765,Z5656,Z1765,Z1765⟩,⟨(R u126 Z2788 126),Z6981,(R u126 Z2788 126),(R u126 Z2788 126)⟩,Z3701⟩⟩,⟨⟨⟨(R u18 (R u1 Z45 1) 18),Z4142,(R u18 (R u1 Z45 1) 18),(R u18 (R u1 Z45 1) 18)⟩,⟨Z1086,(R Z5183 u48 48),Z1086,Z1086⟩,⟨Z2109,(R Z6003 u68 68),Z2109,Z2109⟩,⟨(R u127 Z3062 127),Z7362,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z340 79),(R Z4380 u90 90),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1356,(R Z5333 u90 90),Z1356,Z1356⟩,⟨Z2338,(R (R Z6378 u24 24) u88 88),Z2338,Z2338⟩,⟨(R u127 Z3260 127),Z7567,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u15 Z619 15),Z4628,(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1529,(R Z5521 u90 90),Z1529,Z1529⟩,⟨(R u116 (R u113 Z2624 113) 116),(R (R (R Z6799 u24 24) u68 68) u88 88),(R u116 (R u113 Z2624 113) 116),(R u116 (R u113 Z2624 113) 116)⟩,⟨Z3525,Z7746,Z3525,Z3525⟩⟩,⟨⟨(R u15 Z766 15),(R Z4857 u72 72),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u116 (R u100 Z1856 100) 116),(R Z5720 u102 102),(R u116 (R u100 Z1856 100) 116),(R u116 (R u100 Z1856 100) 116)⟩,⟨(R u127 Z2846 127),Z7007,(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3763⟩⟩,⟨⟨⟨Z147,Z4180,Z147,Z147⟩,⟨Z1141,(R Z5222 u90 90),Z1141,Z1141⟩,⟨Z2139,Z6079,Z2139,Z2139⟩,⟨Z3124,(R (R Z7491 u24 24) u88 88),Z3124,Z3124⟩⟩,⟨⟨(R u1 Z426 1),Z4438,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1395,Z5370,Z1395,Z1395⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6455,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3300 127),Z7604,(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨(R Z693 u46 46),Z4684,(R Z693 u46 46),(R Z693 u46 46)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5554 u90 90) u102 102),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u116 (R u100 Z2690 100) 116),Z6893,(R u116 (R u100 Z2690 100) 116),(R u116 (R u100 Z2690 100) 116)⟩,⟨Z3615,(R Z7835 u108 108),Z3615,Z3615⟩⟩,⟨⟨Z917,Z5062,Z917,Z917⟩,⟨(R Z1922 u102 102),(R Z5794 u102 102),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u116 Z2897 116),(R (R Z7068 u24 24) u88 88),(R u116 Z2897 116),(R u116 Z2897 116)⟩,Z3842⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z3986 u72 72),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R (R Z995 u24 24) u52 52),(R Z5104 u90 90),(R (R Z995 u24 24) u52 52),(R (R Z995 u24 24) u52 52)⟩,⟨Z2009,(R Z5832 u48 48),Z2009,Z2009⟩,⟨Z2968,Z7127,Z2968,Z2968⟩⟩,⟨⟨(R u65 Z238 65),Z4270,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1274,(R Z5280 u102 102),Z1274,Z1274⟩,⟨(R Z2186 u108 108),Z6168,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u126 (R u110 Z3217 110) 126),(R (R Z7520 u24 24) u88 88),(R u126 (R u110 Z3217 110) 126),(R u126 (R u110 Z3217 110) 126)⟩⟩,⟨⟨Z484,Z4522,Z484,Z484⟩,⟨Z1447,(R Z5413 u48 48),Z1447,Z1447⟩,⟨(R u113 Z2531 113),Z6607,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3397,Z7661,Z3397,Z3397⟩⟩,⟨⟨Z718,(R Z4777 u72 72),Z718,Z718⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5604 u48 48),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2750,(R (R Z6958 u24 24) u88 88),Z2750,Z2750⟩,Z3665⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4032 u72 72),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1064,(R Z5158 u102 102),Z1064,Z1064⟩,⟨(R (R Z2052 u36 36) u48 48),(R Z5955 u68 68),(R (R Z2052 u36 36) u48 48),(R (R Z2052 u36 36) u48 48)⟩,⟨(R Z3015 u90 90),(R (R Z7310 u24 24) u88 88),(R Z3015 u90 90),(R Z3015 u90 90)⟩⟩,⟨⟨(R (R Z296 u72 72) u102 102),Z4328,(R (R Z296 u72 72) u102 102),(R (R Z296 u72 72) u102 102)⟩,⟨Z1301,Z5305,Z1301,Z1301⟩,⟨(R (R Z2266 u12 12) u36 36),(R (R Z6358 u24 24) u88 88),(R (R Z2266 u12 12) u36 36),(R (R Z2266 u12 12) u36 36)⟩,⟨(R u63 Z3241 63),(R (R Z7544 u24 24) u88 88),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4600 u102 102),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1499,Z5489,Z1499,Z1499⟩,⟨(R u49 (R u18 Z2551 18) 49),(R Z6721 u68 68),(R u49 (R u18 Z2551 18) 49),(R u49 (R u18 Z2551 18) 49)⟩,⟨Z3464,Z7710,Z3464,Z3464⟩⟩,⟨⟨(R u79 Z746 79),(R (R Z4818 u72 72) u90 90),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R Z1789 u36 36),(R Z5673 u102 102),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u126 Z2797 126),Z6985,(R u126 Z2797 126),(R u126 Z2797 126)⟩,Z3718⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u82 82),(R Z4156 u102 102),(R (R Z87 u68 68) u82 82),(R (R Z87 u68 68) u82 82)⟩,⟨Z1096,Z5197,Z1096,Z1096⟩,⟨Z2115,(R (R Z6011 u68 68) u108 108),Z2115,Z2115⟩,⟨Z3087,(R (R Z7409 u24 24) u88 88),Z3087,Z3087⟩⟩,⟨⟨(R u79 Z346 79),(R Z4400 u90 90),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1369,(R Z5338 u90 90),Z1369,Z1369⟩,⟨(R u110 Z2378 110),(R (R (R Z6384 u24 24) u88 88) u108 108),(R u110 Z2378 110),(R u110 Z2378 110)⟩,⟨(R u63 Z3269 63),Z7572,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u79 Z645 79),Z4638,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u126 Z1536 126),(R Z5529 u90 90),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R u113 Z2635 113),(R (R (R Z6805 u24 24) u68 68) u88 88),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3542,Z7757,Z3542,Z3542⟩⟩,⟨⟨(R u79 (R u76 Z790 76) 79),(R (R Z4874 u72 72) u102 102),(R u79 (R u76 Z790 76) 79),(R u79 (R u76 Z790 76) 79)⟩,⟨Z1892,(R Z5728 u48 48),Z1892,Z1892⟩,⟨(R u127 Z2852 127),(R Z7011 u108 108),(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3791⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u36 36),(R Z4200 u90 90),(R (R Z165 u12 12) u36 36),(R (R Z165 u12 12) u36 36)⟩,⟨Z1167,(R (R Z5231 u48 48) u90 90),Z1167,Z1167⟩,⟨Z2146,(R (R Z6114 u24 24) u88 88),Z2146,Z2146⟩,⟨(R u127 (R u126 Z3153 126) 127),(R (R (R Z7496 u24 24) u88 88) u108 108),(R u127 (R u126 Z3153 126) 127),(R u127 (R u126 Z3153 126) 127)⟩⟩,⟨⟨(R u65 Z440 65),Z4452,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1401,(R Z5384 u102 102),Z1401,Z1401⟩,⟨(R u110 Z2494 110),Z6535,(R u110 Z2494 110),(R u110 Z2494 110)⟩,⟨Z3323,Z7612,Z3323,Z3323⟩⟩,⟨⟨(R Z697 u46 46),Z4698,(R Z697 u46 46),(R Z697 u46 46)⟩,⟨(R Z1628 u24 24),(R Z5559 u90 90),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u116 Z2695 116),Z6921,(R u116 Z2695 116),(R u116 Z2695 116)⟩,Z3619⟩,⟨⟨Z935,Z5071,Z935,Z935⟩,⟨Z1928,(R Z5799 u102 102),Z1928,Z1928⟩,⟨Z2912,(R (R Z7085 u24 24) u88 88),Z2912,Z2912⟩,Z3860⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z3998 u72 72),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1025,(R Z5112 u90 90),Z1025,Z1025⟩,⟨Z2022,(R Z5843 u48 48),Z2022,Z2022⟩,⟨(R Z2986 u62 62),Z7135,(R Z2986 u62 62),(R Z2986 u62 62)⟩⟩,⟨⟨Z249,Z4284,Z249,Z249⟩,⟨(R Z1285 u90 90),Z5285,(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2214,Z6255,Z2214,Z2214⟩,⟨(R u126 Z3221 126),(R (R Z7524 u24 24) u88 88),(R u126 Z3221 126),(R u126 Z3221 126)⟩⟩,⟨⟨(R u76 Z496 76),Z4534,(R u76 Z496 76),(R u76 Z496 76)⟩,⟨Z1468,(R (R Z5427 u48 48) u90 90),Z1468,Z1468⟩,⟨(R u113 Z2535 113),Z6631,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3412,(R Z7673 u108 108),Z3412,Z3412⟩⟩,⟨⟨(R u15 Z730 15),(R (R Z4785 u72 72) u90 90),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1712,(R Z5622 u102 102),Z1712,Z1712⟩,⟨Z2769,Z6965,Z2769,Z2769⟩,Z3677⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4042 u72 72),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1074,(R Z5163 u102 102),Z1074,Z1074⟩,⟨(R u100 Z2073 100),(R (R (R Z5975 u24 24) u68 68) u88 88),(R u100 Z2073 100),(R u100 Z2073 100)⟩,⟨(R u63 Z3037 63),(R (R (R Z7315 u24 24) u88 88) u108 108),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z300,(R Z4354 u48 48),Z300,Z300⟩,⟨(R u18 Z1305 18),(R Z5313 u90 90),(R u18 Z1305 18),(R u18 Z1305 18)⟩,⟨(R Z2317 u46 46),(R (R Z6363 u24 24) u88 88),(R Z2317 u46 46),(R Z2317 u46 46)⟩,⟨(R u127 Z3248 127),(R (R Z7550 u24 24) u88 88),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u76 Z603 76),(R (R Z4608 u48 48) u102 102),(R u76 Z603 76),(R u76 Z603 76)⟩,⟨Z1503,(R Z5495 u48 48),Z1503,Z1503⟩,⟨(R u113 Z2572 113),(R Z6742 u68 68),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3489,Z7722,Z3489,Z3489⟩⟩,⟨⟨(R u79 Z752 79),(R (R Z4824 u72 72) u90 90),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u100 Z1798 100),Z5680,(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R u63 Z2811 63),Z6992,(R u63 Z2811 63),(R u63 Z2811 63)⟩,Z3726⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4164,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1122,(R Z5204 u48 48),Z1122,Z1122⟩,⟨Z2128,Z6031,Z2128,Z2128⟩,⟨(R Z3096 u52 52),Z7428,(R Z3096 u52 52),(R Z3096 u52 52)⟩⟩,⟨⟨Z366,(R (R Z4408 u48 48) u90 90),Z366,Z366⟩,⟨Z1376,Z5349,Z1376,Z1376⟩,⟨(R u110 Z2387 110),(R (R Z6399 u24 24) u88 88),(R u110 Z2387 110),(R u110 Z2387 110)⟩,⟨(R u127 (R u126 Z3292 126) 127),Z7580,(R u127 (R u126 Z3292 126) 127),(R u127 (R u126 Z3292 126) 127)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4658 u48 48),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u126 Z1546 126),(R Z5535 u90 90),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u116 Z2680 116),(R Z6842 u68 68),(R u116 Z2680 116),(R u116 Z2680 116)⟩,⟨Z3578,Z7768,Z3578,Z3578⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R (R Z4885 u48 48) u72 72),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1897,(R Z5739 u48 48),Z1897,Z1897⟩,⟨(R (R Z2882 u24 24) u52 52),Z7020,(R (R Z2882 u24 24) u52 52),(R (R Z2882 u24 24) u52 52)⟩,Z3817⟩⟩,⟨⟨⟨(R u1 Z195 1),(R Z4218 u102 102),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z1176 u88 88),Z5245,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2156,Z6123,Z2156,Z2156⟩,⟨(R u127 Z3164 127),(R (R Z7502 u24 24) u88 88),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u65 Z449 65),Z4462,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1409,(R Z5388 u102 102),Z1409,Z1409⟩,⟨(R u49 Z2510 49),Z6548,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3351,(R Z7626 u108 108),Z3351,Z3351⟩⟩,⟨⟨(R u110 Z706 110),(R Z4716 u48 48),(R u110 Z706 110),(R u110 Z706 110)⟩,⟨Z1644,(R Z5566 u90 90),Z1644,Z1644⟩,⟨(R u49 Z2706 49),Z6939,(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3635⟩,⟨⟨Z951,Z5077,Z951,Z951⟩,⟨Z1936,(R Z5804 u102 102),Z1936,Z1936⟩,⟨(R u49 Z2932 49),(R (R Z7093 u24 24) u88 88),(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3864⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4014 u72 72) u102 102),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1048 u17 17),(R Z5129 u102 102),(R Z1048 u17 17),(R Z1048 u17 17)⟩,⟨Z2028,Z5850,Z2028,Z2028⟩,⟨(R Z2991 u62 62),(R Z7158 u108 108),(R Z2991 u62 62),(R Z2991 u62 62)⟩⟩,⟨⟨Z263,Z4296,Z263,Z263⟩,⟨Z1291,(R Z5294 u48 48),Z1291,Z1291⟩,⟨Z2235,Z6311,Z2235,Z2235⟩,⟨(R u63 Z3232 63),(R (R Z7530 u24 24) u88 88),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z512,Z4542,Z512,Z512⟩,⟨Z1479,(R Z5455 u102 102),Z1479,Z1479⟩,⟨(R u113 Z2539 113),Z6667,(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3451,Z7688,Z3451,Z3451⟩⟩,⟨⟨(R u15 Z735 15),(R (R Z4795 u48 48) u72 72),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R Z1736 u36 36),(R Z5639 u48 48),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R Z2778 u62 62),Z6974,(R Z2778 u62 62),(R Z2778 u62 62)⟩,Z3688⟩⟩,⟨⟨⟨(R u18 (R u1 Z41 1) 18),Z4130,(R u18 (R u1 Z41 1) 18),(R u18 (R u1 Z41 1) 18)⟩,⟨(R u18 Z1082 18),(R Z5174 u48 48),(R u18 Z1082 18),(R u18 Z1082 18)⟩,⟨Z2086,(R Z5991 u68 68),Z2086,Z2086⟩,⟨(R u127 Z3051 127),Z7333,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u15 Z309 15),Z4362,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1311,(R Z5328 u90 90),Z1311,Z1311⟩,⟨(R u110 Z2327 110),(R (R Z6371 u24 24) u88 88),(R u110 Z2327 110),(R u110 Z2327 110)⟩,⟨(R u127 Z3253 127),(R (R Z7556 u24 24) u88 88),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R (R u76 (R Z615 u68 68) 76) u108 108),(R Z4616 u102 102),(R (R u76 (R Z615 u68 68) 76) u108 108),(R (R u76 (R Z615 u68 68) 76) u108 108)⟩,⟨Z1511,(R Z5510 u90 90),Z1511,Z1511⟩,⟨(R Z2619 u52 52),(R (R (R Z6793 u24 24) u68 68) u88 88),(R Z2619 u52 52),(R Z2619 u52 52)⟩,⟨Z3496,Z7740,Z3496,Z3496⟩⟩,⟨⟨(R u79 Z757 79),(R Z4842 u72 72),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1817,(R Z5698 u48 48),Z1817,Z1817⟩,⟨(R u127 Z2834 127),(R Z6996 u108 108),(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3735⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4172,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1126 u88 88),(R Z5213 u102 102),(R Z1126 u88 88),(R Z1126 u88 88)⟩,⟨Z2134,Z6063,Z2134,Z2134⟩,⟨(R u116 Z3108 116),Z7472,(R u116 Z3108 116),(R u116 Z3108 116)⟩⟩,⟨⟨(R Z379 u24 24),Z4424,(R Z379 u24 24),(R Z379 u24 24)⟩,⟨Z1390,Z5356,Z1390,Z1390⟩,⟨Z2401,Z6411,Z2401,Z2401⟩,⟨(R u127 Z3296 127),Z7588,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨Z669,Z4676,Z669,Z669⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5540 u90 90),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u116 (R u100 Z2685 100) 116),(R Z6873 u68 68),(R u116 (R u100 Z2685 100) 116),(R u116 (R u100 Z2685 100) 116)⟩,⟨Z3593,Z7806,Z3593,Z3593⟩⟩,⟨⟨(R u18 (R Z886 u17 17) 18),(R (R Z4894 u48 48) u72 72),(R u18 (R Z886 u17 17) 18),(R u18 (R Z886 u17 17) 18)⟩,⟨Z1917,(R Z5790 u102 102),Z1917,Z1917⟩,⟨(R u116 Z2886 116),(R Z7029 u108 108),(R u116 Z2886 116),(R u116 Z2886 116)⟩,Z3829⟩⟩,⟨⟨⟨Z218,Z4242,Z218,Z218⟩,⟨Z1181,Z5261,Z1181,Z1181⟩,⟨(R u110 Z2169 110),Z6135,(R u110 Z2169 110),(R u110 Z2169 110)⟩,⟨(R u126 (R u110 Z3209 110) 126),(R (R Z7506 u24 24) u88 88),(R u126 (R u110 Z3209 110) 126),(R u126 (R u110 Z3209 110) 126)⟩⟩,⟨⟨Z459,Z4482,Z459,Z459⟩,⟨Z1427,(R Z5399 u48 48),Z1427,Z1427⟩,⟨(R u49 Z2518 49),Z6566,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3365,Z7644,Z3365,Z3365⟩⟩,⟨⟨(R u110 Z710 110),(R (R Z4759 u72 72) u102 102),(R u110 Z710 110),(R u110 Z710 110)⟩,⟨Z1655,(R (R Z5573 u48 48) u90 90),Z1655,Z1655⟩,⟨(R u113 Z2731 113),(R (R Z6948 u24 24) u88 88),(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3642⟩,⟨⟨Z965,Z5082,Z965,Z965⟩,⟨(R Z1946 u46 46),(R (R Z5811 u48 48) u102 102),(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u113 Z2947 113),Z7098,(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z3880⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z3980 u72 72),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u18 Z972 18),Z5095,(R u18 Z972 18),(R u18 Z972 18)⟩,⟨Z2004,Z5823,Z2004,Z2004⟩,⟨(R u113 Z2958 113),Z7121,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4260 u90 90),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1259 u17 17),(R Z5277 u102 102),(R Z1259 u17 17),(R Z1259 u17 17)⟩,⟨(R u110 Z2180 110),(R Z6151 u108 108),(R u110 Z2180 110),(R u110 Z2180 110)⟩,⟨(R u126 Z3214 126),(R (R Z7514 u24 24) u88 88),(R u126 Z3214 126),(R u126 Z3214 126)⟩⟩,⟨⟨(R Z481 u12 12),(R Z4500 u48 48),(R Z481 u12 12),(R Z481 u12 12)⟩,⟨(R u76 Z1439 76),(R Z5408 u48 48),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u113 Z2528 113),(R Z6584 u108 108),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3392,Z7651,Z3392,Z3392⟩⟩,⟨⟨(R u110 Z715 110),(R (R Z4770 u72 72) u90 90),(R u110 Z715 110),(R u110 Z715 110)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5584 u90 90),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2743 113),(R (R Z6953 u24 24) u88 88),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3651⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4024 u72 72),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1058,(R Z5144 u48 48),Z1058,Z1058⟩,⟨Z2040,(R Z5863 u48 48),Z2040,Z2040⟩,⟨(R u126 Z3003 126),(R (R Z7307 u24 24) u88 88),(R u126 Z3003 126),(R u126 Z3003 126)⟩⟩,⟨⟨Z290,Z4318,Z290,Z290⟩,⟨Z1298,Z5301,Z1298,Z1298⟩,⟨Z2241,(R (R Z6350 u24 24) u88 88),Z2241,Z2241⟩,⟨(R u63 Z3237 63),(R (R Z7539 u24 24) u88 88),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),(R Z4595 u102 102),(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨Z1495,(R Z5478 u102 102),Z1495,Z1495⟩,⟨(R u49 (R u18 Z2548 18) 49),(R Z6713 u68 68),(R u49 (R u18 Z2548 18) 49),(R u49 (R u18 Z2548 18) 49)⟩,⟨Z3460,Z7696,Z3460,Z3460⟩⟩,⟨⟨(R u79 Z743 79),(R (R Z4813 u72 72) u90 90),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z1786 u36 36),(R Z5659 u48 48),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u126 Z2790 126),Z6982,(R u126 Z2790 126),(R u126 Z2790 126)⟩,Z3703⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4146,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u18 Z1093 18),Z5193,(R u18 Z1093 18),(R u18 Z1093 18)⟩,⟨Z2110,(R Z6006 u68 68),Z2110,Z2110⟩,⟨(R u127 Z3063 127),(R (R Z7399 u24 24) u88 88),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z341 79),(R (R Z4386 u90 90) u102 102),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1363,(R Z5335 u90 90),Z1363,Z1363⟩,⟨Z2339,(R (R Z6380 u24 24) u88 88),Z2339,Z2339⟩,⟨(R u127 Z3261 127),Z7568,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u15 Z621 15),Z4632,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u126 Z1530 126),(R (R Z5523 u90 90) u102 102),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u113 Z2632 113),(R (R (R Z6800 u24 24) u68 68) u88 88),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3536,Z7747,Z3536,Z3536⟩⟩,⟨⟨(R u79 (R u76 Z785 76) 79),(R (R Z4869 u72 72) u102 102),(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨(R (R u100 (R Z1866 u68 68) 100) u108 108),(R (R Z5721 u48 48) u102 102),(R (R u100 (R Z1866 u68 68) 100) u108 108),(R (R u100 (R Z1866 u68 68) 100) u108 108)⟩,⟨(R u127 Z2847 127),Z7008,(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3765⟩⟩,⟨⟨⟨Z153,Z4184,Z153,Z153⟩,⟨Z1142,(R Z5224 u90 90),Z1142,Z1142⟩,⟨Z2140,(R Z6083 u108 108),Z2140,Z2140⟩,⟨(R u63 Z3140 63),(R (R Z7492 u24 24) u88 88),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z429,Z4440,Z429,Z429⟩,⟨Z1396,Z5371,Z1396,Z1396⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6490,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3317,Z7605,Z3317,Z3317⟩⟩,⟨⟨(R Z694 u46 46),Z4688,(R Z694 u46 46),(R Z694 u46 46)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R (R Z5555 u48 48) u90 90) u102 102),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u116 Z2691 116),(R Z6896 u108 108),(R u116 Z2691 116),(R u116 Z2691 116)⟩,⟨Z3616,Z7842,Z3616,Z3616⟩⟩,⟨⟨Z922,(R Z5064 u102 102),Z922,Z922⟩,⟨Z1923,(R Z5796 u102 102),Z1923,Z1923⟩,⟨Z2899,(R (R Z7082 u24 24) u88 88),Z2899,Z2899⟩,Z3847⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z3988 u72 72),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u116 Z1005 116),(R (R Z5106 u90 90) u102 102),(R u116 Z1005 116),(R u116 Z1005 116)⟩,⟨Z2013,(R Z5833 u48 48),Z2013,Z2013⟩,⟨Z2969,Z7129,Z2969,Z2969⟩⟩,⟨⟨(R u65 Z239 65),(R Z4278 u102 102),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1280,(R (R Z5281 u48 48) u102 102),Z1280,Z1280⟩,⟨Z2189,(R (R Z6238 u24 24) u88 88),Z2189,Z2189⟩,⟨(R u126 Z3218 126),(R (R Z7521 u24 24) u88 88),(R u126 Z3218 126),(R u126 Z3218 126)⟩⟩,⟨⟨(R Z485 u12 12),Z4524,(R Z485 u12 12),(R Z485 u12 12)⟩,⟨Z1452,Z5415,Z1452,Z1452⟩,⟨(R u113 Z2532 113),(R Z6611 u108 108),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3399,Z7665,Z3399,Z3399⟩⟩,⟨⟨(R u15 Z726 15),(R (R Z4780 u48 48) u72 72),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5606,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2753,Z6959,Z2753,Z2753⟩,Z3668⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4034 u48 48) u72 72),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1070,(R Z5159 u102 102),Z1070,Z1070⟩,⟨(R u100 Z2061 100),(R Z5959 u68 68),(R u100 Z2061 100),(R u100 Z2061 100)⟩,⟨Z3018,(R (R Z7311 u24 24) u88 88),Z3018,Z3018⟩⟩,⟨⟨(R (R Z297 u72 72) u102 102),(R Z4334 u102 102),(R (R Z297 u72 72) u102 102),(R (R Z297 u72 72) u102 102)⟩,⟨(R u18 Z1302 18),(R Z5307 u48 48),(R u18 Z1302 18),(R u18 Z1302 18)⟩,⟨(R (R (R Z2268 u12 12) u36 36) u48 48),(R (R Z6359 u24 24) u88 88),(R (R (R Z2268 u12 12) u36 36) u48 48),(R (R (R Z2268 u12 12) u36 36) u48 48)⟩,⟨(R u63 Z3242 63),(R (R Z7545 u24 24) u88 88),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4602 u102 102),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1500,(R Z5490 u48 48),Z1500,Z1500⟩,⟨(R u116 (R u113 Z2568 113) 116),(R (R (R Z6734 u24 24) u68 68) u88 88),(R u116 (R u113 Z2568 113) 116),(R u116 (R u113 Z2568 113) 116)⟩,⟨Z3465,Z7711,Z3465,Z3465⟩⟩,⟨⟨(R u79 Z747 79),(R (R Z4819 u72 72) u90 90),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1791,(R Z5675 u102 102),Z1791,Z1791⟩,⟨(R Z2802 u102 102),Z6986,(R Z2802 u102 102),(R Z2802 u102 102)⟩,Z3719⟩⟩,⟨⟨⟨Z88,Z4158,Z88,Z88⟩,⟨Z1110,(R Z5199 u102 102),Z1110,Z1110⟩,⟨Z2116,(R (R Z6012 u68 68) u108 108),Z2116,Z2116⟩,⟨(R Z3093 u52 52),(R (R Z7410 u24 24) u88 88),(R Z3093 u52 52),(R Z3093 u52 52)⟩⟩,⟨⟨(R Z349 u72 72),(R Z4404 u90 90),(R Z349 u72 72),(R Z349 u72 72)⟩,⟨Z1370,Z5341,Z1370,Z1370⟩,⟨(R u126 (R u110 Z2380 110) 126),(R (R Z6394 u24 24) u88 88),(R u126 (R u110 Z2380 110) 126),(R u126 (R u110 Z2380 110) 126)⟩,⟨(R u63 Z3271 63),Z7576,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u79 Z646 79),Z4640,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1540,(R Z5530 u90 90),Z1540,Z1540⟩,⟨(R u113 Z2636 113),(R Z6812 u68 68),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3553,Z7758,Z3553,Z3553⟩⟩,⟨⟨(R u79 (R u76 Z791 76) 79),(R Z4877 u72 72),(R u79 (R u76 Z791 76) 79),(R u79 (R u76 Z791 76) 79)⟩,⟨Z1893,(R Z5734 u48 48),Z1893,Z1893⟩,⟨Z2855,Z7014,Z2855,Z2855⟩,Z3792⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u36 36),Z4202,(R (R Z166 u12 12) u36 36),(R (R Z166 u12 12) u36 36)⟩,⟨Z1168,(R Z5232 u90 90),Z1168,Z1168⟩,⟨Z2150,(R (R Z6115 u24 24) u88 88),Z2150,Z2150⟩,⟨(R u127 (R u126 Z3154 126) 127),(R (R Z7499 u24 24) u88 88),(R u127 (R u126 Z3154 126) 127),(R u127 (R u126 Z3154 126) 127)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4454 u48 48),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1403,(R Z5385 u102 102),Z1403,Z1403⟩,⟨(R u110 Z2495 110),Z6539,(R u110 Z2495 110),(R u110 Z2495 110)⟩,⟨Z3324,(R Z7613 u108 108),Z3324,Z3324⟩⟩,⟨⟨Z702,Z4700,Z702,Z702⟩,⟨Z1629,(R (R Z5562 u48 48) u90 90),Z1629,Z1629⟩,⟨Z2700,(R (R Z6932 u24 24) u88 88),Z2700,Z2700⟩,Z3620⟩,⟨⟨Z948,(R Z5074 u90 90),Z948,Z948⟩,⟨Z1930,(R Z5800 u102 102),Z1930,Z1930⟩,⟨(R u49 Z2917 49),(R (R Z7087 u24 24) u88 88),(R u49 Z2917 49),(R u49 Z2917 49)⟩,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4002 u72 72),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1037,(R Z5113 u90 90),Z1037,Z1037⟩,⟨Z2024,Z5844,Z2024,Z2024⟩,⟨(R Z2987 u62 62),Z7136,(R Z2987 u62 62),(R Z2987 u62 62)⟩⟩,⟨⟨Z251,Z4286,Z251,Z251⟩,⟨(R Z1286 u90 90),(R Z5288 u48 48),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2215,(R Z6276 u108 108),Z2215,Z2215⟩,⟨(R u126 (R u110 Z3222 110) 126),(R (R Z7525 u24 24) u88 88),(R u126 (R u110 Z3222 110) 126),(R u126 (R u110 Z3222 110) 126)⟩⟩,⟨⟨(R u76 Z498 76),Z4536,(R u76 Z498 76),(R u76 Z498 76)⟩,⟨Z1470,(R Z5429 u90 90),Z1470,Z1470⟩,⟨(R u113 Z2536 113),(R Z6635 u108 108),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3417,Z7677,Z3417,Z3417⟩⟩,⟨⟨(R u15 Z731 15),(R Z4788 u72 72),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R Z1733 u36 36),(R Z5623 u102 102),(R Z1733 u36 36),(R Z1733 u36 36)⟩,⟨(R Z2775 u62 62),Z6970,(R Z2775 u62 62),(R Z2775 u62 62)⟩,Z3680⟩⟩,⟨⟨⟨(R u18 (R u1 Z38 1) 18),Z4124,(R u18 (R u1 Z38 1) 18),(R u18 (R u1 Z38 1) 18)⟩,⟨Z1075,Z5166,Z1075,Z1075⟩,⟨(R (R Z2080 u72 72) u102 102),(R (R (R Z5976 u24 24) u68 68) u88 88),(R (R Z2080 u72 72) u102 102),(R (R Z2080 u72 72) u102 102)⟩,⟨(R u127 Z3045 127),(R (R Z7318 u24 24) u88 88),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u15 Z302 15),(R Z4355 u48 48),(R u15 Z302 15),(R u15 Z302 15)⟩,⟨(R u18 Z1306 18),Z5320,(R u18 Z1306 18),(R u18 Z1306 18)⟩,⟨(R Z2318 u46 46),(R (R Z6364 u24 24) u88 88),(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨(R u127 Z3249 127),(R (R Z7551 u24 24) u88 88),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u76 (R Z612 u68 68) 76),(R Z4610 u102 102),(R u76 (R Z612 u68 68) 76),(R u76 (R Z612 u68 68) 76)⟩,⟨Z1505,(R Z5499 u48 48),Z1505,Z1505⟩,⟨(R u113 Z2573 113),(R (R Z6743 u68 68) u108 108),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3491,(R Z7726 u108 108),Z3491,Z3491⟩⟩,⟨⟨(R u79 Z753 79),(R Z4827 u72 72),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u100 Z1799 100),Z5690,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u63 Z2814 63),Z6993,(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3729⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4166,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R (R Z1123 u82 82) u88 88),Z5205,(R (R Z1123 u82 82) u88 88),(R (R Z1123 u82 82) u88 88)⟩,⟨Z2130,(R (R Z6046 u24 24) u88 88),Z2130,Z2130⟩,⟨(R Z3097 u52 52),Z7437,(R Z3097 u52 52),(R Z3097 u52 52)⟩⟩,⟨⟨(R Z376 u24 24),(R Z4410 u90 90),(R Z376 u24 24),(R Z376 u24 24)⟩,⟨Z1382,Z5350,Z1382,Z1382⟩,⟨(R u126 (R u110 Z2390 110) 126),(R (R Z6400 u24 24) u88 88),(R u126 (R u110 Z2390 110) 126),(R u126 (R u110 Z2390 110) 126)⟩,⟨(R u127 (R u126 Z3293 126) 127),Z7581,(R u127 (R u126 Z3293 126) 127),(R u127 (R u126 Z3293 126) 127)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4660 u48 48),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R Z1547 u90 90),(R Z5537 u90 90),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨(R u116 (R u100 Z2681 100) 116),(R (R Z6843 u68 68) u108 108),(R u116 (R u100 Z2681 100) 116),(R u116 (R u100 Z2681 100) 116)⟩,⟨Z3579,Z7774,Z3579,Z3579⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z4886 u72 72),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1911,(R Z5747 u48 48),Z1911,Z1911⟩,⟨(R Z2883 u24 24),(R Z7022 u108 108),(R Z2883 u24 24),(R Z2883 u24 24)⟩,Z3823⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4224,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R Z1177 u88 88),Z5256,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R Z2159 u46 46),Z6127,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u127 Z3165 127),(R (R Z7503 u24 24) u88 88),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u65 Z450 65),Z4464,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1412,(R Z5393 u48 48),Z1412,Z1412⟩,⟨(R u49 Z2511 49),(R Z6551 u108 108),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3352,Z7636,Z3352,Z3352⟩⟩,⟨⟨(R u110 Z707 110),Z4722,(R u110 Z707 110),(R u110 Z707 110)⟩,⟨Z1645,(R Z5567 u90 90),Z1645,Z1645⟩,⟨(R u49 Z2707 49),Z6940,(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3637⟩,⟨⟨Z960,(R Z5079 u102 102),Z960,Z960⟩,⟨Z1937,(R Z5805 u102 102),Z1937,Z1937⟩,⟨(R u113 Z2940 113),(R (R Z7094 u24 24) u88 88),(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4016 u72 72) u102 102),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1051,(R Z5134 u48 48),Z1051,Z1051⟩,⟨Z2029,(R Z5853 u48 48),Z2029,Z2029⟩,⟨(R u126 Z2992 126),Z7161,(R u126 Z2992 126),(R u126 Z2992 126)⟩⟩,⟨⟨Z267,(R Z4298 u48 48),Z267,Z267⟩,⟨(R u18 Z1293 18),Z5295,(R u18 Z1293 18),(R u18 Z1293 18)⟩,⟨(R Z2236 u108 108),Z6319,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u63 Z3233 63),(R (R Z7532 u24 24) u88 88),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u15 Z524 15),Z4544,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1480,Z5457,Z1480,Z1480⟩,⟨(R u113 Z2540 113),Z6670,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3452,Z7689,Z3452,Z3452⟩⟩,⟨⟨(R u15 Z737 15),(R Z4796 u72 72),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1737,(R Z5643 u48 48),Z1737,Z1737⟩,⟨(R Z2779 u62 62),Z6975,(R Z2779 u62 62),(R Z2779 u62 62)⟩,Z3690⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4134 u90 90),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u18 Z1083 18),Z5175,(R u18 Z1083 18),(R u18 Z1083 18)⟩,⟨Z2104,(R Z5992 u68 68),Z2104,Z2104⟩,⟨(R u127 Z3056 127),Z7343,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u15 Z315 15),Z4364,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1341,(R Z5329 u90 90),Z1341,Z1341⟩,⟨(R u110 Z2328 110),(R (R Z6374 u24 24) u88 88),(R u110 Z2328 110),(R u110 Z2328 110)⟩,⟨(R u127 Z3254 127),(R (R (R Z7559 u24 24) u88 88) u108 108),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R (R u76 (R Z616 u68 68) 76) u108 108),Z4622,(R (R u76 (R Z616 u68 68) 76) u108 108),(R (R u76 (R Z616 u68 68) 76) u108 108)⟩,⟨Z1512,(R (R Z5512 u90 90) u102 102),Z1512,Z1512⟩,⟨(R u116 (R u113 Z2621 113) 116),(R (R (R Z6794 u24 24) u68 68) u88 88),(R u116 (R u113 Z2621 113) 116),(R u116 (R u113 Z2621 113) 116)⟩,⟨Z3510,Z7741,Z3510,Z3510⟩⟩,⟨⟨Z758,(R (R Z4850 u72 72) u102 102),Z758,Z758⟩,⟨(R u100 Z1845 100),(R Z5717 u102 102),(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨(R u127 Z2837 127),Z6999,(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3739⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4174 u48 48),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1127 u82 82),Z5215,(R Z1127 u82 82),(R Z1127 u82 82)⟩,⟨Z2135,Z6069,Z2135,Z2135⟩,⟨(R u116 Z3112 116),Z7478,(R u116 Z3112 116),(R u116 Z3112 116)⟩⟩,⟨⟨Z406,Z4426,Z406,Z406⟩,⟨Z1392,(R Z5364 u102 102),Z1392,Z1392⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6431 u108 108),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3297 127),Z7591,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨Z671,(R Z4678 u48 48),Z671,Z671⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5551 u90 90) u102 102),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u116 Z2686 116),(R (R Z6877 u68 68) u108 108),(R u116 Z2686 116),(R u116 Z2686 116)⟩,⟨Z3595,Z7807,Z3595,Z3595⟩⟩,⟨⟨(R u18 (R Z887 u17 17) 18),(R (R Z4898 u48 48) u72 72),(R u18 (R Z887 u17 17) 18),(R u18 (R Z887 u17 17) 18)⟩,⟨(R Z1918 u102 102),(R Z5791 u102 102),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨Z2888,(R Z7030 u108 108),Z2888,Z2888⟩,Z3830⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4244,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1235,Z5263,Z1235,Z1235⟩,⟨Z2170,Z6139,Z2170,Z2170⟩,⟨(R u126 Z3210 126),(R (R (R Z7507 u24 24) u88 88) u108 108),(R u126 Z3210 126),(R u126 Z3210 126)⟩⟩,⟨⟨Z465,Z4490,Z465,Z465⟩,⟨(R u76 Z1428 76),Z5400,(R u76 Z1428 76),(R u76 Z1428 76)⟩,⟨(R u49 (R Z2524 u17 17) 49),Z6568,(R u49 (R Z2524 u17 17) 49),(R u49 (R Z2524 u17 17) 49)⟩,⟨Z3372,Z7645,Z3372,Z3372⟩⟩,⟨⟨Z711,(R Z4761 u72 72),Z711,Z711⟩,⟨(R Z1656 u88 88),(R (R Z5577 u48 48) u90 90),(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u113 Z2732 113),(R (R Z6949 u24 24) u88 88),(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3644⟩,⟨⟨Z966,Z5083,Z966,Z966⟩,⟨Z1977,(R (R Z5812 u48 48) u102 102),Z1977,Z1977⟩,⟨(R u113 Z2952 113),Z7100,(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z3982 u72 72),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u18 Z973 18),(R Z5098 u48 48),(R u18 Z973 18),(R u18 Z973 18)⟩,⟨Z2006,(R Z5824 u48 48),Z2006,Z2006⟩,⟨Z2961,Z7122,Z2961,Z2961⟩⟩,⟨⟨(R u65 Z233 65),Z4262,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1260 u17 17),(R Z5278 u102 102),(R Z1260 u17 17),(R Z1260 u17 17)⟩,⟨(R u110 Z2181 110),(R Z6152 u108 108),(R u110 Z2181 110),(R u110 Z2181 110)⟩,⟨(R u126 (R u110 Z3215 110) 126),(R (R Z7515 u24 24) u88 88),(R u126 (R u110 Z3215 110) 126),(R u126 (R u110 Z3215 110) 126)⟩⟩,⟨⟨(R Z482 u12 12),Z4502,(R Z482 u12 12),(R Z482 u12 12)⟩,⟨(R u76 Z1440 76),Z5409,(R u76 Z1440 76),(R u76 Z1440 76)⟩,⟨(R u113 Z2529 113),Z6595,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3393,Z7652,Z3393,Z3393⟩⟩,⟨⟨(R u110 Z716 110),(R Z4773 u72 72),(R u110 Z716 110),(R u110 Z716 110)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5599 u102 102),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2744 113),(R (R (R Z6954 u24 24) u88 88) u108 108),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3661⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4028 u72 72),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1059,Z5145,Z1059,Z1059⟩,⟨Z2046,(R Z5864 u48 48),Z2046,Z2046⟩,⟨Z3005,(R (R Z7308 u24 24) u88 88),Z3005,Z3005⟩⟩,⟨⟨(R Z294 u72 72),Z4322,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R u18 Z1299 18),(R Z5303 u48 48),(R u18 Z1299 18),(R u18 Z1299 18)⟩,⟨Z2245,(R (R Z6352 u24 24) u88 88),Z2245,Z2245⟩,⟨(R u63 Z3238 63),(R (R Z7540 u24 24) u88 88),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),(R Z4596 u102 102),(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨Z1496,Z5481,Z1496,Z1496⟩,⟨(R u49 Z2549 49),(R (R (R Z6717 u24 24) u68 68) u88 88),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3462,Z7697,Z3462,Z3462⟩⟩,⟨⟨(R u79 Z744 79),(R (R Z4815 u72 72) u90 90),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z1787 u36 36),Z5660,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2792,Z6983,Z2792,Z2792⟩,Z3706⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4148,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u18 Z1094 18),(R Z5194 u90 90),(R u18 Z1094 18),(R u18 Z1094 18)⟩,⟨Z2112,(R Z6007 u68 68),Z2112,Z2112⟩,⟨Z3068,(R (R Z7400 u24 24) u88 88),Z3068,Z3068⟩⟩,⟨⟨(R u79 Z343 79),(R (R Z4388 u90 90) u102 102),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1364,(R (R Z5336 u48 48) u90 90),Z1364,Z1364⟩,⟨Z2347,(R (R (R Z6382 u24 24) u88 88) u108 108),Z2347,Z2347⟩,⟨(R u127 Z3263 127),Z7569,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4634 u48 48),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1534,(R Z5525 u90 90),Z1534,Z1534⟩,⟨(R u113 Z2633 113),(R (R (R (R Z6801 u24 24) u68 68) u88 88) u108 108),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3538,Z7752,Z3538,Z3538⟩⟩,⟨⟨(R u79 Z787 79),(R (R (R Z4872 u48 48) u72 72) u102 102),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1871,(R Z5722 u102 102),Z1871,Z1871⟩,⟨(R u127 Z2849 127),Z7009,(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3773⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),Z4190,(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,⟨(R Z1153 u24 24),(R (R Z5226 u90 90) u102 102),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2144,Z6095,Z2144,Z2144⟩,⟨(R u127 (R u126 Z3151 126) 127),(R (R Z7493 u24 24) u88 88),(R u127 (R u126 Z3151 126) 127),(R u127 (R u126 Z3151 126) 127)⟩⟩,⟨⟨(R u65 Z434 65),Z4442,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1398,(R Z5382 u102 102),Z1398,Z1398⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6495,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3318,Z7606,Z3318,Z3318⟩⟩,⟨⟨(R Z695 u46 46),(R Z4694 u48 48),(R Z695 u46 46),(R Z695 u46 46)⟩,⟨Z1606,(R (R Z5556 u90 90) u102 102),Z1606,Z1606⟩,⟨(R u116 (R u100 Z2692 100) 116),Z6899,(R u116 (R u100 Z2692 100) 116),(R u116 (R u100 Z2692 100) 116)⟩,⟨Z3617,(R Z7848 u108 108),Z3617,Z3617⟩⟩,⟨⟨Z926,(R Z5069 u48 48),Z926,Z926⟩,⟨Z1925,(R Z5797 u102 102),Z1925,Z1925⟩,⟨(R u116 Z2902 116),(R (R Z7083 u24 24) u88 88),(R u116 Z2902 116),(R u116 Z2902 116)⟩,Z3848⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u17 17),(R Z3990 u72 72),(R (R u1 Z18 1) u17 17),(R (R u1 Z18 1) u17 17)⟩,⟨(R (R (R Z1017 u68 68) u82 82) u88 88),(R Z5108 u90 90),(R (R (R Z1017 u68 68) u82 82) u88 88),(R (R (R Z1017 u68 68) u82 82) u88 88)⟩,⟨Z2015,(R Z5839 u48 48),Z2015,Z2015⟩,⟨Z2980,Z7131,Z2980,Z2980⟩⟩,⟨⟨Z244,(R Z4280 u102 102),Z244,Z244⟩,⟨(R Z1282 u90 90),(R Z5282 u102 102),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2191,(R (R Z6239 u24 24) u88 88),Z2191,Z2191⟩,⟨(R u126 (R u110 Z3219 110) 126),(R (R Z7522 u24 24) u88 88),(R u126 (R u110 Z3219 110) 126),(R u126 (R u110 Z3219 110) 126)⟩⟩,⟨⟨(R u76 Z486 76),Z4526,(R u76 Z486 76),(R u76 Z486 76)⟩,⟨Z1464,(R (R Z5422 u90 90) u102 102),Z1464,Z1464⟩,⟨(R u113 Z2533 113),(R Z6612 u108 108),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3405,Z7671,Z3405,Z3405⟩⟩,⟨⟨(R u15 Z727 15),(R Z4781 u72 72),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5618 u102 102),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2757,Z6960,Z2757,Z2757⟩,Z3670⟩⟩,⟨⟨⟨Z35,(R (R Z4036 u48 48) u72 72),Z35,Z35⟩,⟨Z1071,(R (R Z5161 u48 48) u102 102),Z1071,Z1071⟩,⟨(R u100 Z2062 100),(R Z5960 u68 68),(R u100 Z2062 100),(R u100 Z2062 100)⟩,⟨(R u63 Z3024 63),(R (R Z7313 u24 24) u88 88),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R Z298 u102 102),(R Z4336 u102 102),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R u18 Z1303 18),(R Z5308 u48 48),(R u18 Z1303 18),(R u18 Z1303 18)⟩,⟨Z2295,(R (R Z6360 u24 24) u88 88),Z2295,Z2295⟩,⟨(R u63 Z3244 63),(R (R Z7546 u24 24) u88 88),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4604 u102 102),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1501,Z5491,Z1501,Z1501⟩,⟨(R u116 (R u113 Z2569 113) 116),(R Z6738 u68 68),(R u116 (R u113 Z2569 113) 116),(R u116 (R u113 Z2569 113) 116)⟩,⟨Z3467,Z7717,Z3467,Z3467⟩⟩,⟨⟨(R u79 Z748 79),(R (R (R Z4822 u48 48) u72 72) u90 90),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u100 Z1796 100),(R (R Z5676 u48 48) u102 102),(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨Z2806,Z6990,Z2806,Z2806⟩,Z3722⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4160,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1111,Z5200,Z1111,Z1111⟩,⟨Z2121,(R Z6023 u68 68),Z2121,Z2121⟩,⟨Z3094,Z7411,Z3094,Z3094⟩⟩,⟨⟨Z354,(R (R Z4406 u48 48) u90 90),Z354,Z354⟩,⟨Z1371,(R Z5343 u102 102),Z1371,Z1371⟩,⟨(R u126 (R u110 Z2384 110) 126),(R (R Z6395 u24 24) u88 88),(R u126 (R u110 Z2384 110) 126),(R u126 (R u110 Z2384 110) 126)⟩,⟨(R u63 Z3273 63),Z7577,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u79 Z647 79),Z4652,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u126 Z1541 126),(R (R Z5533 u90 90) u102 102),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u116 Z2678 116),(R Z6816 u68 68),(R u116 Z2678 116),(R u116 Z2678 116)⟩,⟨Z3566,(R Z7761 u108 108),Z3566,Z3566⟩⟩,⟨⟨(R u79 Z794 79),(R Z4878 u72 72),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z1894,Z5735,Z1894,Z1894⟩,⟨Z2859,Z7015,Z2859,Z2859⟩,Z3810⟩⟩,⟨⟨⟨(R (R Z167 u12 12) u36 36),Z4204,(R (R Z167 u12 12) u36 36),(R (R Z167 u12 12) u36 36)⟩,⟨Z1171,Z5236,Z1171,Z1171⟩,⟨Z2151,Z6119,Z2151,Z2151⟩,⟨(R u127 Z3162 127),(R (R Z7500 u24 24) u88 88),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4456 u48 48),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1405,(R (R Z5386 u48 48) u102 102),Z1405,Z1405⟩,⟨(R Z2505 u108 108),Z6543,(R Z2505 u108 108),(R Z2505 u108 108)⟩,⟨Z3326,Z7617,Z3326,Z3326⟩⟩,⟨⟨(R u110 Z704 110),(R Z4710 u48 48),(R u110 Z704 110),(R u110 Z704 110)⟩,⟨(R Z1630 u24 24),(R Z5563 u90 90),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u49 Z2701 49),Z6935,(R u49 Z2701 49),(R u49 Z2701 49)⟩,Z3632⟩,⟨⟨Z949,Z5075,Z949,Z949⟩,⟨Z1931,(R Z5802 u102 102),Z1931,Z1931⟩,⟨(R u49 Z2920 49),(R (R Z7088 u24 24) u88 88),(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3862⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4006 u72 72),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1045 u17 17),(R Z5118 u102 102),(R Z1045 u17 17),(R Z1045 u17 17)⟩,⟨Z2025,(R Z5847 u48 48),Z2025,Z2025⟩,⟨Z2989,Z7150,Z2989,Z2989⟩⟩,⟨⟨Z261,Z4288,Z261,Z261⟩,⟨Z1287,Z5289,Z1287,Z1287⟩,⟨Z2229,Z6287,Z2229,Z2229⟩,⟨(R u126 (R u110 Z3223 110) 126),(R (R (R Z7526 u24 24) u88 88) u108 108),(R u126 (R u110 Z3223 110) 126),(R u126 (R u110 Z3223 110) 126)⟩⟩,⟨⟨(R u76 Z500 76),(R Z4538 u48 48),(R u76 Z500 76),(R u76 Z500 76)⟩,⟨Z1471,Z5436,Z1471,Z1471⟩,⟨(R u113 Z2537 113),Z6647,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3418,(R Z7681 u108 108),Z3418,Z3418⟩⟩,⟨⟨(R u15 Z732 15),(R (R Z4790 u72 72) u102 102),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R Z1734 u36 36),Z5635,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨Z2776,Z6972,Z2776,Z2776⟩,Z3682⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4126,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1076,Z5167,Z1076,Z1076⟩,⟨Z2083,(R Z5980 u68 68),Z2083,Z2083⟩,⟨(R u127 Z3049 127),(R (R Z7319 u24 24) u88 88),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u15 Z305 15),(R Z4356 u48 48),(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1307,(R Z5323 u48 48),Z1307,Z1307⟩,⟨(R Z2319 u46 46),(R (R Z6368 u24 24) u88 88),(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨(R u127 Z3250 127),(R (R (R Z7552 u24 24) u88 88) u108 108),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R (R u76 (R Z613 u68 68) 76) u108 108),(R Z4611 u102 102),(R (R u76 (R Z613 u68 68) 76) u108 108),(R (R u76 (R Z613 u68 68) 76) u108 108)⟩,⟨Z1506,(R Z5503 u48 48),Z1506,Z1506⟩,⟨(R u113 Z2575 113),(R (R (R Z6765 u24 24) u68 68) u88 88),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3493,Z7733,Z3493,Z3493⟩⟩,⟨⟨(R u79 Z754 79),(R (R Z4829 u72 72) u102 102),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u100 Z1800 100),Z5691,(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u63 Z2815 63),Z6994,(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3730⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4168,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R (R Z1124 u82 82) u88 88),Z5206,(R (R Z1124 u82 82) u88 88),(R (R Z1124 u82 82) u88 88)⟩,⟨Z2131,(R (R Z6047 u24 24) u88 88),Z2131,Z2131⟩,⟨(R u116 Z3099 116),Z7442,(R u116 Z3099 116),(R u116 Z3099 116)⟩⟩,⟨⟨(R Z377 u24 24),(R Z4414 u90 90),(R Z377 u24 24),(R Z377 u24 24)⟩,⟨Z1388,Z5352,Z1388,Z1388⟩,⟨(R u126 (R u110 Z2393 110) 126),Z6407,(R u126 (R u110 Z2393 110) 126),(R u126 (R u110 Z2393 110) 126)⟩,⟨(R u127 (R u126 Z3294 126) 127),(R Z7583 u108 108),(R u127 (R u126 Z3294 126) 127),(R u127 (R u126 Z3294 126) 127)⟩⟩,⟨⟨(R u79 Z658 79),Z4664,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5538 u48 48) u90 90),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u116 (R u100 Z2683 100) 116),(R Z6847 u68 68),(R u116 (R u100 Z2683 100) 116),(R u116 (R u100 Z2683 100) 116)⟩,⟨Z3589,Z7775,Z3589,Z3589⟩⟩,⟨⟨(R u18 Z875 18),(R Z4889 u72 72),(R u18 Z875 18),(R u18 Z875 18)⟩,⟨Z1912,(R Z5748 u48 48),Z1912,Z1912⟩,⟨(R (R Z2884 u24 24) u52 52),Z7025,(R (R Z2884 u24 24) u52 52),(R (R Z2884 u24 24) u52 52)⟩,Z3826⟩⟩,⟨⟨⟨(R u1 Z201 1),(R Z4238 u48 48),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R Z1179 u88 88),(R Z5259 u102 102),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R u110 Z2167 110),Z6131,(R u110 Z2167 110),(R u110 Z2167 110)⟩,⟨(R u127 Z3166 127),(R (R Z7504 u24 24) u88 88),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u65 Z452 65),Z4470,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1425,Z5394,Z1425,Z1425⟩,⟨(R u49 Z2514 49),(R Z6552 u108 108),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3357,Z7642,Z3357,Z3357⟩⟩,⟨⟨Z708,(R Z4752 u72 72),Z708,Z708⟩,⟨(R Z1653 u88 88),(R (R Z5568 u48 48) u90 90),(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u49 Z2719 49),(R (R Z6946 u24 24) u88 88),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3639⟩,⟨⟨Z961,Z5080,Z961,Z961⟩,⟨Z1940,(R (R Z5807 u48 48) u102 102),Z1940,Z1940⟩,⟨(R u113 Z2943 113),Z7095,(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4018 u72 72),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1052,Z5135,Z1052,Z1052⟩,⟨Z2030,Z5854,Z2030,Z2030⟩,⟨Z2994,Z7162,Z2994,Z2994⟩⟩,⟨⟨Z270,(R Z4300 u48 48),Z270,Z270⟩,⟨Z1295,Z5296,Z1295,Z1295⟩,⟨(R Z2237 u108 108),(R Z6331 u108 108),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u63 Z3234 63),(R (R (R Z7534 u24 24) u88 88) u108 108),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4590 u102 102),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1481,(R Z5460 u48 48),Z1481,Z1481⟩,⟨Z2541,Z6672,Z2541,Z2541⟩,⟨Z3454,Z7691,Z3454,Z3454⟩⟩,⟨⟨(R u15 Z739 15),(R Z4797 u72 72),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R u100 Z1753 100),(R Z5648 u48 48),(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R u126 Z2781 126),Z6976,(R u126 Z2781 126),(R u126 Z2781 126)⟩,Z3697⟩⟩,⟨⟨⟨(R u18 (R u1 Z43 1) 18),(R Z4136 u90 90),(R u18 (R u1 Z43 1) 18),(R u18 (R u1 Z43 1) 18)⟩,⟨Z1084,Z5176,Z1084,Z1084⟩,⟨Z2105,(R Z5996 u68 68),Z2105,Z2105⟩,⟨(R u127 Z3057 127),Z7353,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u15 Z318 15),(R Z4374 u90 90),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1343,(R (R Z5331 u90 90) u102 102),Z1343,Z1343⟩,⟨(R u110 Z2329 110),(R (R Z6375 u24 24) u88 88),(R u110 Z2329 110),(R u110 Z2329 110)⟩,⟨(R u127 Z3257 127),(R (R (R Z7560 u24 24) u88 88) u108 108),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R (R u76 (R Z617 u68 68) 76) u108 108),Z4624,(R (R u76 (R Z617 u68 68) 76) u108 108),(R (R u76 (R Z617 u68 68) 76) u108 108)⟩,⟨Z1514,(R Z5514 u90 90),Z1514,Z1514⟩,⟨(R u116 (R u113 Z2622 113) 116),(R (R (R Z6795 u24 24) u68 68) u88 88),(R u116 (R u113 Z2622 113) 116),(R u116 (R u113 Z2622 113) 116)⟩,⟨Z3517,Z7742,Z3517,Z3517⟩⟩,⟨⟨(R u15 Z760 15),(R Z4852 u72 72),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u116 (R u100 Z1847 100) 116),(R Z5718 u102 102),(R u116 (R u100 Z1847 100) 116),(R u116 (R u100 Z1847 100) 116)⟩,⟨(R u127 Z2840 127),Z7000,(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3741⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4176 u48 48),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R (R Z1128 u82 82) u88 88),(R Z5218 u48 48),(R (R Z1128 u82 82) u88 88),(R (R Z1128 u82 82) u88 88)⟩,⟨Z2136,Z6071,Z2136,Z2136⟩,⟨(R u116 Z3115 116),(R (R Z7489 u24 24) u88 88),(R u116 Z3115 116),(R u116 Z3115 116)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4434 u102 102),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1393,Z5366,Z1393,Z1393⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6432 u108 108),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3298 127),Z7596,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨Z688,(R Z4680 u48 48),Z688,Z688⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R Z5552 u90 90) u102 102),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u116 (R u100 Z2687 100) 116),(R (R Z6887 u24 24) u88 88),(R u116 (R u100 Z2687 100) 116),(R u116 (R u100 Z2687 100) 116)⟩,⟨Z3613,(R Z7810 u108 108),Z3613,Z3613⟩⟩,⟨⟨(R u18 (R Z888 u17 17) 18),(R (R Z4899 u48 48) u72 72),(R u18 (R Z888 u17 17) 18),(R u18 (R Z888 u17 17) 18)⟩,⟨(R Z1919 u102 102),(R (R Z5792 u48 48) u102 102),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u116 Z2891 116),Z7036,(R u116 Z2891 116),(R u116 Z2891 116)⟩,Z3831⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4248,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1236,(R Z5264 u48 48),Z1236,Z1236⟩,⟨Z2171,Z6143,Z2171,Z2171⟩,⟨(R u126 (R u110 Z3211 110) 126),(R (R Z7510 u24 24) u88 88),(R u126 (R u110 Z3211 110) 126),(R u126 (R u110 Z3211 110) 126)⟩⟩,⟨⟨Z476,Z4492,Z476,Z476⟩,⟨(R u76 Z1430 76),Z5401,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u113 Z2525 113),Z6571,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3375,Z7646,Z3375,Z3375⟩⟩,⟨⟨(R u110 Z712 110),(R (R Z4764 u48 48) u72 72),(R u110 Z712 110),(R u110 Z712 110)⟩,⟨(R Z1657 u88 88),(R Z5579 u90 90),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u113 Z2733 113),(R (R Z6950 u24 24) u88 88),(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3645⟩,⟨⟨Z967,(R Z5084 u48 48),Z967,Z967⟩,⟨Z1978,(R Z5814 u102 102),Z1978,Z1978⟩,⟨(R u113 Z2953 113),Z7101,(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z3885⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z3984 u72 72),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u18 Z984 18),(R Z5103 u90 90),(R u18 Z984 18),(R u18 Z984 18)⟩,⟨Z2007,(R Z5828 u48 48),Z2007,Z2007⟩,⟨Z2965,(R Z7123 u108 108),Z2965,Z2965⟩⟩,⟨⟨(R u65 Z237 65),Z4266,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1273,(R Z5279 u102 102),Z1273,Z1273⟩,⟨Z2182,Z6163,Z2182,Z2182⟩,⟨(R u126 Z3216 126),(R (R (R Z7517 u24 24) u88 88) u108 108),(R u126 Z3216 126),(R u126 Z3216 126)⟩⟩,⟨⟨(R Z483 u12 12),(R Z4520 u102 102),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R Z1442 u90 90),(R Z5412 u48 48),(R Z1442 u90 90),(R Z1442 u90 90)⟩,⟨(R u113 Z2530 113),Z6603,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3395,Z7660,Z3395,Z3395⟩⟩,⟨⟨(R u110 Z717 110),(R (R Z4775 u72 72) u102 102),(R u110 Z717 110),(R u110 Z717 110)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5601,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2745 113),(R (R Z6957 u24 24) u88 88),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3663⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4030 u72 72),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1063,(R Z5157 u102 102),Z1063,Z1063⟩,⟨(R (R Z2051 u36 36) u48 48),(R Z5869 u48 48),(R (R Z2051 u36 36) u48 48),(R (R Z2051 u36 36) u48 48)⟩,⟨(R u126 Z3008 126),(R (R Z7309 u24 24) u88 88),(R u126 Z3008 126),(R u126 Z3008 126)⟩⟩,⟨⟨(R (R Z295 u72 72) u102 102),Z4326,(R (R Z295 u72 72) u102 102),(R (R Z295 u72 72) u102 102)⟩,⟨Z1300,Z5304,Z1300,Z1300⟩,⟨(R (R (R Z2264 u12 12) u36 36) u48 48),(R (R Z6354 u24 24) u88 88),(R (R (R Z2264 u12 12) u36 36) u48 48),(R (R (R Z2264 u12 12) u36 36) u48 48)⟩,⟨(R u63 Z3239 63),(R (R (R Z7541 u24 24) u88 88) u108 108),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4598 u102 102),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1497,Z5488,Z1497,Z1497⟩,⟨(R u49 (R u18 Z2550 18) 49),(R Z6718 u68 68),(R u49 (R u18 Z2550 18) 49),(R u49 (R u18 Z2550 18) 49)⟩,⟨Z3463,Z7706,Z3463,Z3463⟩⟩,⟨⟨(R u79 Z745 79),(R (R (R Z4817 u72 72) u90 90) u102 102),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R Z1788 u36 36),(R Z5672 u102 102),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u126 Z2794 126),Z6984,(R u126 Z2794 126),(R u126 Z2794 126)⟩,Z3712⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4154 u102 102),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u18 Z1095 18),Z5195,(R u18 Z1095 18),(R u18 Z1095 18)⟩,⟨Z2113,(R Z6008 u68 68),Z2113,Z2113⟩,⟨Z3071,(R (R Z7404 u24 24) u88 88),Z3071,Z3071⟩⟩,⟨⟨(R u79 Z344 79),(R Z4396 u90 90),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1366,(R Z5337 u90 90),Z1366,Z1366⟩,⟨(R u126 (R u110 Z2377 110) 126),(R (R (R Z6383 u24 24) u88 88) u108 108),(R u126 (R u110 Z2377 110) 126),(R u126 (R u110 Z2377 110) 126)⟩,⟨Z3264,Z7570,Z3264,Z3264⟩⟩,⟨⟨(R u15 Z634 15),(R Z4636 u48 48),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u126 Z1535 126),(R (R Z5528 u48 48) u90 90),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u113 Z2634 113),(R (R (R Z6804 u24 24) u68 68) u88 88),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3539,(R Z7754 u108 108),Z3539,Z3539⟩⟩,⟨⟨(R u79 Z788 79),(R (R Z4873 u72 72) u102 102),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1873,(R Z5723 u102 102),Z1873,Z1873⟩,⟨(R u127 Z2850 127),Z7010,(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3787⟩⟩,⟨⟨⟨(R Z164 u36 36),Z4194,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R Z1154 u24 24),(R Z5228 u90 90),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2145,Z6107,Z2145,Z2145⟩,⟨(R u127 (R u126 Z3152 126) 127),(R (R Z7494 u24 24) u88 88),(R u127 (R u126 Z3152 126) 127),(R u127 (R u126 Z3152 126) 127)⟩⟩,⟨⟨(R u65 Z437 65),Z4448,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1399,(R Z5383 u102 102),Z1399,Z1399⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6527,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3320,Z7611,Z3320,Z3320⟩⟩,⟨⟨(R Z696 u46 46),(R Z4696 u48 48),(R Z696 u46 46),(R Z696 u46 46)⟩,⟨(R Z1627 u24 24),(R (R Z5557 u90 90) u102 102),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u116 (R u100 Z2693 100) 116),(R (R Z6918 u24 24) u88 88),(R u116 (R u100 Z2693 100) 116),(R u116 (R u100 Z2693 100) 116)⟩,Z3618⟩,⟨⟨Z934,Z5070,Z934,Z934⟩,⟨Z1927,(R (R Z5798 u48 48) u102 102),Z1927,Z1927⟩,⟨(R Z2909 u88 88),(R (R Z7084 u24 24) u88 88),(R Z2909 u88 88),(R Z2909 u88 88)⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z3994 u72 72) u90 90),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1023,(R (R Z5111 u48 48) u90 90),Z1023,Z1023⟩,⟨Z2016,Z5840,Z2016,Z2016⟩,⟨Z2981,(R Z7132 u108 108),Z2981,Z2981⟩⟩,⟨⟨Z247,Z4282,Z247,Z247⟩,⟨(R Z1283 u90 90),(R Z5283 u102 102),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2212,(R (R Z6240 u24 24) u88 88),Z2212,Z2212⟩,⟨(R u126 (R u110 Z3220 110) 126),(R (R Z7523 u24 24) u88 88),(R u126 (R u110 Z3220 110) 126),(R u126 (R u110 Z3220 110) 126)⟩⟩,⟨⟨(R u76 Z489 76),Z4528,(R u76 Z489 76),(R u76 Z489 76)⟩,⟨Z1465,(R Z5424 u90 90),Z1465,Z1465⟩,⟨(R u113 Z2534 113),Z6623,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3408,Z7672,Z3408,Z3408⟩⟩,⟨⟨(R u15 Z728 15),(R Z4782 u72 72),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5619 u102 102),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2765,Z6962,Z2765,Z2765⟩,Z3671⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4038 u72 72),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1072,(R Z5162 u102 102),Z1072,Z1072⟩,⟨Z2064,(R (R (R Z5974 u24 24) u68 68) u88 88),Z2064,Z2064⟩,⟨(R u63 Z3025 63),(R (R Z7314 u24 24) u88 88),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R (R Z299 u72 72) u102 102),Z4342,(R (R Z299 u72 72) u102 102),(R (R Z299 u72 72) u102 102)⟩,⟨Z1304,Z5310,Z1304,Z1304⟩,⟨Z2312,(R (R Z6362 u24 24) u88 88),Z2312,Z2312⟩,⟨(R u63 Z3247 63),(R (R (R Z7547 u24 24) u88 88) u108 108),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u76 Z594 76),(R (R Z4606 u48 48) u102 102),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨Z1502,Z5492,Z1502,Z1502⟩,⟨(R u116 (R u113 Z2570 113) 116),(R Z6741 u68 68),(R u116 (R u113 Z2570 113) 116),(R u116 (R u113 Z2570 113) 116)⟩,⟨Z3488,(R Z7718 u108 108),Z3488,Z3488⟩⟩,⟨⟨(R u79 Z751 79),(R (R Z4823 u72 72) u90 90),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u100 Z1797 100),(R Z5677 u102 102),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u63 Z2808 63),Z6991,(R u63 Z2808 63),(R u63 Z2808 63)⟩,Z3725⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4162,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1112,Z5202,Z1112,Z1112⟩,⟨Z2122,(R Z6028 u68 68),Z2122,Z2122⟩,⟨(R Z3095 u52 52),Z7425,(R Z3095 u52 52),(R Z3095 u52 52)⟩⟩,⟨⟨Z364,(R (R Z4407 u48 48) u90 90),Z364,Z364⟩,⟨Z1375,(R Z5348 u48 48),Z1375,Z1375⟩,⟨(R u126 (R u110 Z2386 110) 126),(R (R Z6398 u24 24) u88 88),(R u126 (R u110 Z2386 110) 126),(R u126 (R u110 Z2386 110) 126)⟩,⟨(R u127 (R u126 Z3291 126) 127),Z7578,(R u127 (R u126 Z3291 126) 127),(R u127 (R u126 Z3291 126) 127)⟩⟩,⟨⟨(R u79 Z648 79),Z4656,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u126 Z1542 126),(R Z5534 u90 90),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u116 (R u100 Z2679 100) 116),(R Z6817 u68 68),(R u116 (R u100 Z2679 100) 116),(R u116 (R u100 Z2679 100) 116)⟩,⟨Z3575,(R Z7762 u108 108),Z3575,Z3575⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R (R Z4879 u48 48) u72 72),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1896,Z5736,Z1896,Z1896⟩,⟨(R (R Z2881 u24 24) u52 52),Z7016,(R (R Z2881 u24 24) u52 52),(R (R Z2881 u24 24) u52 52)⟩,Z3813⟩⟩,⟨⟨⟨Z194,Z4210,Z194,Z194⟩,⟨Z1174,Z5240,Z1174,Z1174⟩,⟨Z2152,Z6120,Z2152,Z2152⟩,⟨(R u127 Z3163 127),(R (R Z7501 u24 24) u88 88),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u65 Z447 65),Z4458,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1407,(R Z5387 u102 102),Z1407,Z1407⟩,⟨(R u49 Z2509 49),Z6547,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3327,Z7622,Z3327,Z3327⟩⟩,⟨⟨Z705,(R Z4712 u48 48),Z705,Z705⟩,⟨(R Z1631 u24 24),(R Z5564 u90 90),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u49 Z2705 49),Z6937,(R u49 Z2705 49),(R u49 Z2705 49)⟩,Z3633⟩,⟨⟨Z950,Z5076,Z950,Z950⟩,⟨Z1934,(R (R Z5803 u48 48) u102 102),Z1934,Z1934⟩,⟨(R u49 Z2921 49),(R (R (R Z7090 u24 24) u88 88) u108 108),(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3863⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4008 u72 72),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1046 u17 17),Z5127,(R Z1046 u17 17),(R Z1046 u17 17)⟩,⟨Z2027,(R Z5848 u48 48),Z2027,Z2027⟩,⟨(R Z2990 u62 62),Z7157,(R Z2990 u62 62),(R Z2990 u62 62)⟩⟩,⟨⟨Z262,Z4294,Z262,Z262⟩,⟨(R u18 Z1290 18),Z5290,(R u18 Z1290 18),(R u18 Z1290 18)⟩,⟨Z2230,(R (R Z6294 u24 24) u88 88),Z2230,Z2230⟩,⟨(R u126 Z3225 126),(R (R Z7529 u24 24) u88 88),(R u126 Z3225 126),(R u126 Z3225 126)⟩⟩,⟨⟨(R Z510 u90 90),(R Z4540 u48 48),(R Z510 u90 90),(R Z510 u90 90)⟩,⟨Z1478,Z5447,Z1478,Z1478⟩,⟨(R u113 Z2538 113),(R Z6655 u108 108),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3420,Z7687,Z3420,Z3420⟩⟩,⟨⟨(R u15 Z734 15),(R Z4792 u72 72),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R Z1735 u36 36),Z5636,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R Z2777 u62 62),Z6973,(R Z2777 u62 62),(R Z2777 u62 62)⟩,Z3686⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4128,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u18 Z1081 18),(R Z5168 u48 48),(R u18 Z1081 18),(R u18 Z1081 18)⟩,⟨Z2084,(R Z5987 u68 68),Z2084,Z2084⟩,⟨(R u127 Z3050 127),Z7320,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u15 Z308 15),Z4358,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u18 Z1308 18),(R Z5327 u90 90),(R u18 Z1308 18),(R u18 Z1308 18)⟩,⟨(R u110 Z2326 110),(R (R Z6370 u24 24) u88 88),(R u110 Z2326 110),(R u110 Z2326 110)⟩,⟨(R u127 Z3252 127),(R (R Z7555 u24 24) u88 88),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R (R u76 Z614 76) u108 108),(R Z4612 u102 102),(R (R u76 Z614 76) u108 108),(R (R u76 Z614 76) u108 108)⟩,⟨Z1508,(R Z5504 u48 48),Z1508,Z1508⟩,⟨(R u49 Z2610 49),(R (R (R Z6779 u24 24) u68 68) u88 88),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3495,Z7739,Z3495,Z3495⟩⟩,⟨⟨(R u79 Z755 79),(R Z4836 u72 72),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1808,(R Z5694 u48 48),Z1808,Z1808⟩,⟨(R u63 Z2826 63),Z6995,(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3733⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4170,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R (R Z1125 u82 82) u88 88),(R Z5208 u90 90),(R (R Z1125 u82 82) u88 88),(R (R Z1125 u82 82) u88 88)⟩,⟨Z2133,Z6059,Z2133,Z2133⟩,⟨(R u116 Z3106 116),Z7460,(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨(R Z378 u24 24),(R Z4416 u90 90),(R Z378 u24 24),(R Z378 u24 24)⟩,⟨Z1389,(R Z5354 u102 102),Z1389,Z1389⟩,⟨(R u110 (R Z2396 u102 102) 110),Z6410,(R u110 (R Z2396 u102 102) 110),(R u110 (R Z2396 u102 102) 110)⟩,⟨(R u127 Z3295 127),Z7587,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u79 Z660 79),Z4668,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5539 u90 90),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u116 Z2684 116),(R (R Z6869 u68 68) u108 108),(R u116 Z2684 116),(R u116 Z2684 116)⟩,⟨Z3591,Z7801,Z3591,Z3591⟩⟩,⟨⟨(R u18 (R Z885 u17 17) 18),(R (R Z4890 u48 48) u72 72),(R u18 (R Z885 u17 17) 18),(R u18 (R Z885 u17 17) 18)⟩,⟨Z1913,(R Z5789 u102 102),Z1913,Z1913⟩,⟨(R (R Z2885 u24 24) u52 52),Z7026,(R (R Z2885 u24 24) u52 52),(R (R Z2885 u24 24) u52 52)⟩,Z3828⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z4240 u48 48),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R Z1180 u88 88),Z5260,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R u110 Z2168 110),Z6132,(R u110 Z2168 110),(R u110 Z2168 110)⟩,⟨(R u126 Z3208 126),(R (R Z7505 u24 24) u88 88),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z455,(R Z4478 u102 102),Z455,Z455⟩,⟨(R u76 Z1426 76),Z5398,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R u49 Z2515 49),Z6563,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3359,Z7643,Z3359,Z3359⟩⟩,⟨⟨Z709,(R (R Z4754 u72 72) u90 90),Z709,Z709⟩,⟨(R Z1654 u88 88),(R Z5569 u90 90),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2727 113),(R (R Z6947 u24 24) u88 88),(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3641⟩,⟨⟨Z964,Z5081,Z964,Z964⟩,⟨Z1943,(R Z5808 u102 102),Z1943,Z1943⟩,⟨(R u113 Z2946 113),Z7096,(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4020 u72 72),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1053,(R Z5139 u102 102),Z1053,Z1053⟩,⟨Z2033,(R Z5857 u48 48),Z2033,Z2033⟩,⟨(R u126 Z2997 126),(R Z7165 u108 108),(R u126 Z2997 126),(R u126 Z2997 126)⟩⟩,⟨⟨Z272,Z4302,Z272,Z272⟩,⟨(R u18 Z1296 18),(R Z5299 u48 48),(R u18 Z1296 18),(R u18 Z1296 18)⟩,⟨(R Z2238 u108 108),(R Z6332 u108 108),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u63 Z3235 63),(R (R Z7537 u24 24) u88 88),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),(R Z4592 u102 102),(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨Z1482,(R Z5474 u102 102),Z1482,Z1482⟩,⟨(R u49 Z2546 49),(R Z6683 u108 108),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3455,(R Z7692 u108 108),Z3455,Z3455⟩⟩,⟨⟨(R u15 Z741 15),(R Z4806 u72 72),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R Z1763 u102 102),(R Z5654 u102 102),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨Z2783,Z6980,Z2783,Z2783⟩,Z3699⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4140,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1085,(R Z5179 u48 48),Z1085,Z1085⟩,⟨Z2107,(R Z5999 u68 68),Z2107,Z2107⟩,⟨(R u127 Z3061 127),Z7361,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u15 Z320 15),(R Z4378 u90 90),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1355,(R Z5332 u90 90),Z1355,Z1355⟩,⟨(R u110 Z2330 110),(R (R Z6376 u24 24) u88 88),(R u110 Z2330 110),(R u110 Z2330 110)⟩,⟨(R u127 Z3259 127),(R (R Z7566 u24 24) u88 88),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z618,Z4626,Z618,Z618⟩,⟨Z1517,(R (R Z5517 u48 48) u90 90),Z1517,Z1517⟩,⟨(R u116 (R u113 Z2623 113) 116),(R (R (R Z6796 u24 24) u68 68) u88 88),(R u116 (R u113 Z2623 113) 116),(R u116 (R u113 Z2623 113) 116)⟩,⟨Z3524,(R Z7743 u108 108),Z3524,Z3524⟩⟩,⟨⟨(R u15 Z761 15),(R (R Z4855 u48 48) u72 72),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u116 (R u100 Z1850 100) 116),(R Z5719 u102 102),(R u116 (R u100 Z1850 100) 116),(R u116 (R u100 Z1850 100) 116)⟩,⟨(R u127 Z2841 127),Z7001,(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3756⟩⟩,⟨⟨⟨(R Z139 u68 68),Z4178,(R Z139 u68 68),(R Z139 u68 68)⟩,⟨Z1129,Z5220,Z1129,Z1129⟩,⟨Z2138,Z6075,Z2138,Z2138⟩,⟨(R Z3120 u108 108),(R (R Z7490 u24 24) u88 88),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4436 u102 102),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1394,(R Z5369 u48 48),Z1394,Z1394⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6448,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3299 127),Z7597,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨Z692,Z4682,Z692,Z692⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5553 u90 90) u102 102),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u116 (R u100 Z2689 100) 116),Z6891,(R u116 (R u100 Z2689 100) 116),(R u116 (R u100 Z2689 100) 116)⟩,⟨Z3614,Z7817,Z3614,Z3614⟩⟩,⟨⟨(R u18 (R Z889 u17 17) 18),Z5057,(R u18 (R Z889 u17 17) 18),(R u18 (R Z889 u17 17) 18)⟩,⟨(R Z1920 u102 102),(R Z5793 u102 102),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u116 Z2896 116),(R (R Z7054 u24 24) u88 88),(R u116 Z2896 116),(R u116 Z2896 116)⟩,Z3832⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4254,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1238,Z5265,Z1238,Z1238⟩,⟨Z2172,Z6147,Z2172,Z2172⟩,⟨(R u126 Z3212 126),(R (R Z7511 u24 24) u88 88),(R u126 Z3212 126),(R u126 Z3212 126)⟩⟩,⟨⟨Z478,Z4494,Z478,Z478⟩,⟨(R u76 Z1437 76),(R Z5404 u48 48),(R u76 Z1437 76),(R u76 Z1437 76)⟩,⟨(R u113 Z2526 113),Z6579,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3378,(R Z7647 u108 108),Z3378,Z3378⟩⟩,⟨⟨(R u110 Z713 110),(R Z4766 u72 72),(R u110 Z713 110),(R u110 Z713 110)⟩,⟨Z1659,(R (R Z5581 u48 48) u90 90),Z1659,Z1659⟩,⟨(R u113 Z2738 113),(R (R Z6951 u24 24) u88 88),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3647⟩,⟨⟨Z969,Z5085,Z969,Z969⟩,⟨Z2001,(R Z5819 u48 48),Z2001,Z2001⟩,⟨(R u113 Z2955 113),Z7106,(R u113 Z2955 113),(R u113 Z2955 113)⟩,(R Z3895 u72 72)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28280 ok28280)
