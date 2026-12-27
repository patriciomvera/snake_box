import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R1
import Mathlib
namespace Q7.Orbit123555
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
def fstPort (b : Bool) : Nat := if b then 0 else 61
def sndPort (b : Bool) : Nat := if b then 6 else 56
def common (b : Bool) : List Nat := if b then [2,4] else [57,60]
def exclL (b : Bool) : List Nat := if b then [1,8,16,32] else [29,45,53,63]
def exclR (b : Bool) : List Nat := if b then [7,14,22,38] else [24,40,48,58]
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
    (degree : ∀ p ∈ [0,61,6,56], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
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
end Q7.Orbit123555
namespace Q7.Orbit123555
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

end Q7.Orbit123555
namespace Cert123555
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
end Cert123555
namespace Cert123555
open Q7.Orbit123555
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,61,6,56]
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
  if b then [11,13,19,21,25,26,28,31,35,37,41,42,44,47,49,50,52,55,59,62]
  else [3,5,9,10,12,15,17,18,20,23,27,30,33,34,36,39,43,46,51,54]
def which (s t x : Nat) := if x = 2 ∨ x = 57 then s else t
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
end Cert123555
namespace Q7.Orbit123555
open Cert123555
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
end Q7.Orbit123555
namespace Q7.Orbit123555
open Cert123555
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
end Q7.Orbit123555
namespace Q7.Orbit123555
open Cert123555
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 61 6 56 = [1,2,3,5,5,5] := by decide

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
end Q7.Orbit123555
namespace Q7.Orbit123555
open Cert123555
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,61,6,56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit123555
open Q7.Orbit123555 Cert123555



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
private def s34316 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3441009) (lf 891800694129475616) (lf 57349)) (node (lf 2617548835) (lf 963853888912949272) (lf 2617548835) (lf 2617548835)) (node (lf 48933703852041) (lf 1008918473160097836) (lf 48933703852041) (lf 48933703852041)) (node (lf 57731139051561) (lf 1144037459110969440) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 6198790635083801870468) (lf 13690830859) (lf 1071961172301643838) (lf 6198790635083801870468)) (node (lf 97318121824393) (lf 15033172012) (lf 97318121824393) (lf 97318121824393)) (node (lf 62127843418185) (lf 1026940568519524404) (lf 62127843418185) (lf 62127843418185)) (node (lf 132507124760752) (lf 738665112659066888) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 14027071633) (lf 139647037456436) (lf 14027071633) (lf 14027071633)) (node (lf 3691421747) (lf 125358553464916) (lf 3691421747) (lf 3691421747)) (node (lf 9076770979996205891734) (lf 963886874261880890) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3178765) (lf 7969732107153134878732) (lf 3178765) (lf 3178765))) (node (node (lf 2214797333) (lf 1144042956669141003) (lf 2214797333) (lf 2214797333)) (node (lf 1450145) (lf 8633895973994342301736) (lf 1450145) (lf 1450145)) (node (lf 17114521807) (lf 8855446073854818779212) (lf 17114521807) (lf 17114521807)) (node (lf 3391803) (lf 7453178242589612261398) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1335429) (lf 3219847) (lf 792723701350400036) (lf 1335429)) (node (lf 55528894341157) (lf 8855392002071987912728) (lf 55528894341157) (lf 55528894341157)) (node (lf 120410416455883) (lf 100060390408244) (lf 120410416455883) (lf 120410416455883)) (node (lf 1630361895557480490) (lf 9150666053121420951658) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 9887797105876965343236) (lf 16107266160) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 128654538793098) (lf 15704342580) (lf 128654538793098) (lf 128654538793098)) (node (lf 1080978823360118928) (lf 136347495743540) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 8121147495) (lf 7305766411889671651336) (lf 8121147495) (lf 8121147495))) (node (node (lf 7748434236364146507923) (lf 1144014369366392843) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 105015642841239) (lf 14630568026) (lf 105015642841239) (lf 105015642841239)) (node (lf 48933972287513) (lf 1080976068271767624) (lf 48933972287513) (lf 48933972287513)) (node (lf 3227927) (lf 5903633724897170210836) (lf 3227927) (lf 3227927))) (node (node (lf 720660063086346376) (lf 131951596797976) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 1613893) (lf 8265096200508301541416) (lf 1613893) (lf 1613893)) (node (lf 123709555343520) (lf 8855401042256591503444) (lf 123709555343520) (lf 123709555343520)) (node (lf 3342663) (lf 8781397859094644441110) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1409392645) (lf 83572212269080) (lf 7305766428382346068006) (lf 1409392645)) (node (lf 88859811120685952419553286) (lf 8634103130781108699160) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 5167996941) (lf 136347495383092) (lf 5167996941) (lf 5167996941)) (node (lf 69826438324327) (lf 7674512142180183867400) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 1187975) (lf 1026913083346157608) (lf 1187975) (lf 1187975)) (node (lf 7449468971) (lf 139650191573046) (lf 7449468971) (lf 7449468971)) (node (lf 1744981) (lf 7896125297933001785398) (lf 1744981) (lf 1744981)) (node (lf 2039929) (lf 8781623031379431981064) (lf 2039929) (lf 2039929))) (node (node (lf 30238650343447) (lf 981901276328181844) (lf 30238650343447) (lf 30238650343447)) (node (lf 8120623145) (lf 15704342630) (lf 8120623145) (lf 8120623145)) (node (lf 136904298930329) (lf 1053959967663112264) (lf 136904298930329) (lf 136904298930329)) (node (lf 3162407) (lf 693635713455046676) (lf 3162407) (lf 3162407))) (node (node (lf 1302559) (lf 8855193843688383250456) (lf 1302559) (lf 1302559)) (node (lf 1026932878448541828) (lf 9150593959243499175976) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1603338648727093284) (lf 9371999948313946046548) (lf 1603338648727093284) (lf 1603338648727093284)) (node (lf 3424599) (lf 7674737329858134196246) (lf 3424599) (lf 3424599)))) (node (node (node (lf 319495) (lf 1116976279800709144) (lf 936842187961401386) (lf 319495)) (node (lf 57727649128487) (lf 112161460944936) (lf 57727649128487) (lf 57727649128487)) (node (lf 5302214727) (lf 1080976068271767604) (lf 5302214727) (lf 5302214727)) (node (lf 1144046262788145326) (lf 6051225685288554807304) (lf 1144046262788145326) (lf 1144046262788145326))) (node (node (lf 2214731789) (lf 100059182432267) (lf 2214731789) (lf 2214731789)) (node (lf 26941189365801) (lf 16107044936) (lf 26941189365801) (lf 26941189365801)) (node (lf 47834326425623) (lf 9150593966940080570422) (lf 47834326425623) (lf 47834326425623)) (node (lf 140204243271870) (lf 8781316788803793485836) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 6715326495144419672198) (lf 1008926172627337306) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 69823216705591) (lf 918826688061014056) (lf 69823216705591) (lf 69823216705591)) (node (lf 794701) (lf 136347495743560) (lf 794701) (lf 794701)) (node (lf 3211569) (lf 7969876226739257507860) (lf 3211569) (lf 3211569))) (node (node (lf 1564831) (lf 83569729241112) (lf 1564831) (lf 1564831)) (node (lf 48933166964805) (lf 6845530156) (lf 48933166964805) (lf 48933166964805)) (node (lf 108203214782563297027211302) (lf 9372026971011221946454) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3506535) (lf 891797395594592282) (lf 3506535) (lf 3506535))))) (node (node (node (node (lf 548869) (lf 3391859) (lf 972865487422292000) (lf 548869)) (node (lf 11476967587) (lf 83569729404952) (lf 11476967587) (lf 11476967587)) (node (lf 99135754527523827993837576) (lf 116555078336556) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 66527500509225) (lf 9372026976508780085344) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 756688309946753158) (lf 14362435670) (lf 1071964470836527172) (lf 756688309946753158)) (node (lf 792726454291169416) (lf 16643981356) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 101553901283135817486237712) (lf 1144034160575987764) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 811091) (lf 7674593206973476683784) (lf 811091) (lf 811091))) (node (node (lf 1543675923) (lf 954863185621057590) (lf 1543675923) (lf 1543675923)) (node (lf 12282388627) (lf 136353669906516) (lf 12282388627) (lf 12282388627)) (node (lf 66526426882133) (lf 1080987063388209210) (lf 66526426882133) (lf 66526426882133)) (node (lf 3293453) (lf 765688909446594572) (lf 3293453) (lf 3293453))) (node (node (lf 48930482233353) (lf 10200973336) (lf 48930482233353) (lf 48930482233353)) (node (lf 5033730115) (lf 1116985074618155048) (lf 5033730115) (lf 5033730115)) (node (lf 1144037465285902494) (lf 1053954470105104460) (lf 1144037465285902494) (lf 1144037465285902494)) (node (lf 3162431) (lf 7305631311597431685142) (lf 3162431) (lf 3162431)))) (node (node (node (lf 1204363) (lf 3408255) (lf 7969876235535350530084) (lf 1204363)) (node (lf 125905424130181) (lf 8634040080386325397528) (lf 125905424130181) (lf 125905424130181)) (node (lf 129207314784459) (lf 1008906378532012084) (lf 129207314784459) (lf 129207314784459)) (node (lf 131407411765419) (lf 6051162634893771505672) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 918813498284261508) (lf 16644137080) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 24741897609229) (lf 12214288438) (lf 24741897609229) (lf 24741897609229)) (node (lf 5839167571) (lf 1117024657037197364) (lf 5839167571) (lf 5839167571)) (node (lf 8523800663) (lf 7305793433487435923464) (lf 8523800663) (lf 8523800663))) (node (node (lf 83418980840614172431630340) (lf 117657073008712) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 135802505322647) (lf 139652607492186) (lf 135802505322647) (lf 135802505322647)) (node (lf 66526963769369) (lf 981901273039798344) (lf 66526963769369) (lf 66526963769369)) (node (lf 3162395) (lf 7231799298206673846292) (lf 3162395) (lf 3162395))) (node (node (lf 972865490711134344) (lf 756688303771942936) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 55531042086981) (lf 9150539916047970631720) (lf 55531042086981) (lf 55531042086981)) (node (lf 7181492323) (lf 981901273845153876) (lf 7181492323) (lf 7181492323)) (node (lf 3490121) (lf 7969759134248457289750) (lf 3490121) (lf 3490121)))) (node (node (node (lf 9463472261) (lf 83572212432920) (lf 891803992664358950) (lf 9463472261)) (node (lf 100617059377319) (lf 1080947480969658392) (lf 100617059377319) (lf 100617059377319)) (node (lf 114912724082829) (lf 117653516124212) (lf 114912724082829) (lf 114912724082829)) (node (lf 110621361578709332299202606) (lf 5903633718300100444168) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 1302667) (lf 1080956277062172683) (lf 1302667) (lf 1302667)) (node (lf 11879702699) (lf 15033172026) (lf 11879702699) (lf 11879702699)) (node (lf 12544182333624451366932) (lf 7896161326730020814902) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 2040054) (lf 5903624713299868942348) (lf 2040054) (lf 2040054))) (node (node (lf 84023517438318590189256710) (lf 1053958868151468043) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 8120606745) (lf 131957099724906) (lf 8120606745) (lf 8120606745)) (node (lf 1117015867454570648) (lf 119853613269064) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 3309863) (lf 7453205263087864905748) (lf 3309863) (lf 3309863))) (node (node (lf 2080595991) (lf 819738698689380376) (lf 2080595991) (lf 2080595991)) (node (lf 56630687899719) (lf 9150611973642008690728) (lf 56630687899719) (lf 56630687899719)) (node (lf 125909249589412) (lf 981902373356781654) (lf 125909249589412) (lf 125909249589412)) (node (lf 3490145) (lf 936831192845123606) (lf 3490145) (lf 3490145)))) (node (node (node (lf 1368199) (lf 1138732) (lf 7969876242132420296752) (lf 1368199)) (node (lf 3288670245) (lf 125355600674856) (lf 3288670245) (lf 3288670245)) (node (lf 14027448519) (lf 1008922871206674484) (lf 14027448519) (lf 14027448519)) (node (lf 62129856913457) (lf 7969687068957837836296) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 5435957257) (lf 116557292929076) (lf 5435957257) (lf 5435957257)) (node (lf 11216124826914795126824) (lf 117661435084876) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 12618104419557713690646) (lf 9150611981338590085174) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 3252619) (lf 6272568601973985820684) (lf 3252619) (lf 3252619))) (node (node (lf 7896026205551422750854) (lf 1053965465221333003) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 11732696719070564040734) (lf 1026913080728518696) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 17114603739) (lf 1117024657037197384) (lf 17114603739) (lf 17114603739)) (node (lf 3326257) (lf 891794097059708948) (lf 3326257) (lf 3326257))) (node (node (lf 1297089471455674384) (lf 7822239225953552613400) (lf 1297089471455674384) (lf 1297089471455674384)) (node (lf 57729796874311) (lf 954863182198259756) (lf 57729796874311) (lf 57729796874311)) (node (lf 57731273498665) (lf 8855446081551400173658) (lf 57731273498665) (lf 57731273498665)) (node (lf 3342697) (lf 1071941381092343834) (lf 3342697) (lf 3342697))))) (node (node (node (node (lf 548875) (lf 3252619) (lf 747687705076613156) (lf 548875)) (node (lf 12013854883) (lf 7822338305145354944536) (lf 12013854883) (lf 12013854883)) (node (lf 50033081294923) (lf 1053965465221333036) (lf 50033081294923) (lf 50033081294923)) (node (lf 108807751456828358694338600) (lf 8855491123045232099428) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 352267) (lf 15301640203) (lf 972886378143219782) (lf 352267)) (node (lf 1400875) (lf 589876) (lf 1400875) (lf 1400875)) (node (lf 132505178595533) (lf 1117015860944044084) (lf 132505178595533) (lf 132505178595533)) (node (lf 2023635) (lf 7305676339897124077576) (lf 2023635) (lf 2023635))) (node (node (lf 10403094675) (lf 981884780365135883) (lf 10403094675) (lf 10403094675)) (node (lf 1499191) (lf 125358687682646) (lf 1499191) (lf 1499191)) (node (lf 53332287348761) (lf 1080992560946430010) (lf 53332287348761) (lf 53332287348761)) (node (lf 3260687) (lf 7674728317161321299980) (lf 3260687) (lf 3260687))) (node (node (lf 84122774184073) (lf 112160387203096) (lf 84122774184073) (lf 84122774184073)) (node (lf 14161584323) (lf 1026913080728682536) (lf 14161584323) (lf 14161584323)) (node (lf 1843297) (lf 8855491109851092566092) (lf 1843297) (lf 1843297)) (node (lf 3350935) (lf 6272631657866327261206) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1597587) (lf 3539327) (lf 936838889426518052) (lf 1597587)) (node (lf 125355399856260) (lf 8265123213309972791320) (lf 125355399856260) (lf 125355399856260)) (node (lf 8634004080183119200394) (lf 1144014369366392884) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 130857655943338) (lf 630578721601978376) (lf 130857655943338) (lf 130857655943338))) (node (node (lf 385041) (lf 92362466721803) (lf 385041) (lf 385041)) (node (lf 1351106279510409228) (lf 117659958689846) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 14295916739) (lf 918834384642572342) (lf 14295916739) (lf 14295916739)) (node (lf 7986667575) (lf 7674737322161552801800) (lf 7986667575) (lf 7986667575))) (node (node (lf 117108257235077) (lf 136348502523976) (lf 117108257235077) (lf 117108257235077)) (node (lf 1107989974220161174) (lf 131956428636256) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 136903762043093) (lf 1053958868151468104) (lf 136903762043093) (lf 136903762043093)) (node (lf 3293467) (lf 7969669061156398088212) (lf 3293467) (lf 3293467))) (node (node (lf 10404224882845061103626) (lf 7527028270378879615000) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 125907840311491) (lf 9150548923247225389096) (lf 125907840311491) (lf 125907840311491)) (node (lf 15772442819) (lf 9150593983432754987092) (lf 15772442819) (lf 15772442819)) (node (lf 3342667) (lf 7969786155846221561878) (lf 3342667) (lf 3342667)))) (node (node (node (lf 10000375941) (lf 963853892469833752) (lf 7969786166841337839658) (lf 10000375941)) (node (lf 819750800901554310) (lf 9150638986443679940632) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 936861435992506508) (lf 131948912115764) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 140203907735759) (lf 6493929528659879837704) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 1433735) (lf 1144006673658003496) (lf 1433735) (lf 1433735)) (node (lf 11745452199) (lf 13690830920) (lf 11745452199) (lf 11745452199)) (node (lf 119311307415701) (lf 963870382661222454) (lf 119311307415701) (lf 119311307415701)) (node (lf 2089087) (lf 6493920523659648335884) (lf 2089087) (lf 2089087))) (node (node (lf 100615582834835) (lf 1008923973335646294) (lf 100615582834835) (lf 100615582834835)) (node (lf 1405189057927249944) (lf 139654083887216) (lf 1405189057927249944) (lf 1405189057927249944)) (node (lf 14698569931) (lf 1080987063388209224) (lf 14698569931) (lf 14698569931)) (node (lf 3244331) (lf 7969732111551181389844) (lf 3244331) (lf 3244331))) (node (node (lf 10805829783) (lf 1008889885857513496) (lf 10805829783) (lf 10805829783)) (node (lf 98531217821735768226848774) (lf 1144006672785391656) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 61029942616103) (lf 9150593984532266614870) (lf 61029942616103) (lf 61029942616103)) (node (lf 3424613) (lf 7453232287984164061210) (lf 3424613) (lf 3424613)))) (node (node (node (lf 40134926082057) (lf 12214919222) (lf 7305793463174249873470) (lf 40134926082057)) (node (lf 7046766629) (lf 136350717116456) (lf 7046766629) (lf 7046766629)) (node (lf 1695947) (lf 1144030862041055284) (lf 1695947) (lf 1695947)) (node (lf 1657386792662138928) (lf 7674566185375712411656) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 9731940489) (lf 123154362794036) (lf 9731940489) (lf 9731940489)) (node (lf 11879702697) (lf 13691043916) (lf 11879702697) (lf 11879702697)) (node (lf 16577667287) (lf 8855491097756464660534) (lf 16577667287) (lf 16577667287)) (node (lf 3482023) (lf 7674521151578461880332) (lf 3482023) (lf 3482023))) (node (node (lf 1677910037) (lf 1117015862219309152) (lf 1677910037) (lf 1677910037)) (node (lf 17114325167) (lf 1144006672784982056) (lf 17114325167) (lf 17114325167)) (node (lf 15101255839) (lf 9150539935839179931724) (lf 15101255839) (lf 15101255839)) (node (lf 3473717) (lf 8781623037976501747732) (lf 3473717) (lf 3473717))) (node (node (lf 123705863954585) (lf 8412535036313332006936) (lf 123705863954585) (lf 123705863954585)) (node (lf 57729259986953) (lf 1116992771199516716) (lf 57729259986953) (lf 57729259986953)) (node (lf 66527500755017) (lf 9150666044325327929434) (lf 66527500755017) (lf 66527500755017)) (node (lf 3457387) (lf 747685506053357600) (lf 3457387) (lf 3457387))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3449251) (lf 765702103586127908) (lf 77978150488493595035746308)) (node (lf 1351717) (lf 8855355973274968883224) (lf 1351717) (lf 1351717)) (node (lf 99739700883462732043010058) (lf 136347495743532) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 61030076604459) (lf 1080992560946430054) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1400971) (lf 1138790) (lf 1071971067906293840) (lf 1400971)) (node (lf 90068884478223274941366282) (lf 14630469684) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 132505178579089) (lf 1117018059967332404) (lf 132505178579089) (lf 132505178579089)) (node (lf 1728691) (lf 7305703361494888349704) (lf 1728691) (lf 1728691))) (node (node (lf 12013723795) (lf 100064618659894) (lf 12013723795) (lf 12013723795)) (node (lf 3691307031) (lf 136353804124246) (lf 3691307031) (lf 3691307031)) (node (lf 53332287332425) (lf 963882476215304264) (lf 53332287332425) (lf 53332287332425)) (node (lf 3195157) (lf 891789699013197836) (lf 3195157) (lf 3195157))) (node (node (lf 119307280507017) (lf 123155503644696) (lf 119307280507017) (lf 119307280507017)) (node (lf 15235342531) (lf 1144006672785145896) (lf 15235342531) (lf 15235342531)) (node (lf 15101272273) (lf 9372026965513663807564) (lf 15101272273) (lf 15101272273)) (node (lf 3211591) (lf 7305658333195195957270) (lf 3211591) (lf 3211591)))) (node (node (node (lf 872488965) (lf 10201686040) (lf 7305676356389798494246) (lf 872488965)) (node (lf 56628540203047) (lf 8855446045267516456984) (lf 56628540203047) (lf 56628540203047)) (node (lf 44535388921925) (lf 119852807700532) (lf 44535388921925) (lf 44535388921925)) (node (lf 62129856929895) (lf 6051198663690790535176) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 647199) (lf 92368305340456) (lf 647199) (lf 647199)) (node (lf 4228259887) (lf 12214648886) (lf 4228259887) (lf 4228259887)) (node (lf 14430134419) (lf 1008906378532159542) (lf 14430134419) (lf 14430134419)) (node (lf 17114783959) (lf 7969903241739952013320) (lf 17114783959) (lf 17114783959))) (node (node (lf 954846693886673028) (lf 1117004865827602439) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 3691421737) (lf 128658162139236) (lf 3691421737) (lf 3691421737)) (node (lf 136903762043033) (lf 981902372551442504) (lf 136903762043033) (lf 136903762043033)) (node (lf 3277089) (lf 6272586620770541846548) (lf 3277089) (lf 3277089))) (node (node (lf 86871821664394) (lf 8264898033328603856920) (lf 86871821664394) (lf 86871821664394)) (node (lf 125907840311429) (lf 8412724196293774934056) (lf 125907840311429) (lf 125907840311429)) (node (lf 57731139018789) (lf 1117009263874326612) (lf 57731139018789) (lf 57731139018789)) (node (lf 3293521) (lf 8781505945485701529622) (lf 3293521) (lf 3293521)))) (node (node (node (lf 13221666949) (lf 83571944243224) (lf 7969885246033140170794) (lf 13221666949)) (node (lf 22542605918217) (lf 11274649640) (lf 22542605918217) (lf 22542605918217)) (node (lf 1695823) (lf 981896874993221684) (lf 1695823) (lf 1695823)) (node (lf 1144046262788374734) (lf 7674521149379438624776) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 1695919) (lf 125353654517804) (lf 1695919) (lf 1695919)) (node (lf 16040452263) (lf 15033172040) (lf 16040452263) (lf 16040452263)) (node (lf 117112082825364) (lf 8412724203990356328502) (lf 117112082825364) (lf 117112082825364)) (node (lf 17114783983) (lf 7453151215494289850380) (lf 17114783983) (lf 17114783983))) (node (node (lf 118209782161559) (lf 1080981565829988363) (lf 118209782161559) (lf 118209782161559)) (node (lf 1414162721943142426) (lf 1116985074618040360) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 794715) (lf 1080989262411497544) (lf 794715) (lf 794715)) (node (lf 3440941) (lf 8781397857995132813332) (lf 3440941) (lf 3440941))) (node (node (lf 12819095707) (lf 954846689523826712) (lf 12819095707) (lf 12819095707)) (node (lf 117661100425350) (lf 112155286732844) (lf 117661100425350) (lf 117661100425350)) (node (lf 108203214782563847118798918) (lf 9150611998930776129622) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3359079) (lf 7305793443383040573466) (lf 3359079) (lf 3359079)))) (node (node (node (lf 79791760605869319544422404) (lf 1138746) (lf 891817186803892286) (lf 79791760605869319544422404)) (node (lf 57727649128457) (lf 589868) (lf 57727649128457) (lf 57727649128457)) (node (lf 1958095) (lf 1080981565829988404) (lf 1958095) (lf 1958095)) (node (lf 132507191877809) (lf 6272631650169745866760) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 10805715081) (lf 9060532276) (lf 10805715081) (lf 10805715081)) (node (lf 16174686377) (lf 139651667968076) (lf 16174686377) (lf 16174686377)) (node (lf 14430134423) (lf 117653516124218) (lf 14430134423) (lf 14430134423)) (node (lf 3227913) (lf 6051225687487578062860) (lf 3227913) (lf 3227913))) (node (node (lf 1677910025) (lf 1117018061242564708) (lf 1677910025) (lf 1677910025)) (node (lf 1144019320927797406) (lf 8043600163634562908200) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 17114554583) (lf 9150548943038434689100) (lf 17114554583) (lf 17114554583)) (node (lf 3227961) (lf 6272586621870053474326) (lf 3227961) (lf 3227961))) (node (node (lf 15100813465) (lf 1008889885857628184) (lf 15100813465) (lf 15100813465)) (node (lf 57730333745221) (lf 117653516124204) (lf 57730333745221) (lf 57730333745221)) (node (lf 62129454227529) (lf 9371972933313251541088) (lf 62129454227529) (lf 62129454227529)) (node (lf 3309935) (lf 7305793446681575456800) (lf 3309935) (lf 3309935)))))) (node (node (node (node (node (lf 90117) (lf 3457393) (lf 8781541979780278698016) (lf 90117)) (node (lf 2885984291) (lf 981868287690866712) (lf 2885984291) (lf 2885984291)) (node (lf 57729796874249) (lf 1080976068271767596) (lf 57729796874249) (lf 57729796874249)) (node (lf 66528037642313) (lf 8855491120846208843872) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 684626317392527492) (lf 13691347020) (lf 7674737355146901635140) (lf 684626317392527492)) (node (lf 97318121808009) (lf 15301640236) (lf 97318121808009) (lf 97318121808009)) (node (lf 62128917192781) (lf 119853613269044) (lf 62128917192781) (lf 62128917192781)) (node (lf 16174940336) (lf 8781388844198808289288) (lf 16174940336) (lf 16174940336))) (node (node (lf 14027202705) (lf 100059450884107) (lf 14027202705) (lf 14027202705)) (node (lf 3959857203) (lf 14227914836) (lf 3959857203) (lf 3959857203)) (node (lf 1777753) (lf 1117009263874179130) (lf 1777753) (lf 1777753)) (node (lf 3195149) (lf 738667311682322444) (lf 3195149) (lf 3195149))) (node (node (lf 1677893641) (lf 1144046255204073483) (lf 1677893641) (lf 1677893641)) (node (lf 12752126112) (lf 8855256902879259574312) (lf 12752126112) (lf 12752126112)) (node (lf 17114521759) (lf 9150593979034708475980) (lf 17114521759) (lf 17114521759)) (node (lf 3440955) (lf 7969687076654419230742) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1597573) (lf 3416479) (lf 8781442902787499622436) (lf 1597573)) (node (lf 88255274378863047984037892) (lf 9150539907251877609496) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 129206509478091) (lf 954863182198259764) (lf 129206509478091) (lf 129206509478091)) (node (lf 13355938164155175485482) (lf 9372063010803357253738) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 81000834017446539126980612) (lf 16643981319) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 128654337392778) (lf 16107044916) (lf 128654337392778) (lf 128654337392778)) (node (lf 1080987069898670224) (lf 139646433280052) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 8121147479) (lf 7674701293364533772296) (lf 8121147479) (lf 8121147479))) (node (node (lf 1220629) (lf 131948912001035) (lf 1220629) (lf 1220629)) (node (lf 100617327796375) (lf 128657491050586) (lf 100617327796375) (lf 100617327796375)) (node (lf 66526426865689) (lf 1117004865827602504) (lf 66526426865689) (lf 66526426865689)) (node (lf 3277079) (lf 6124994653782087483412) (lf 3277079) (lf 3277079))) (node (node (lf 7969714099905612644488) (lf 136349643374616) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 46734412161093) (lf 8412670153098246389800) (lf 46734412161093) (lf 46734412161093)) (node (lf 1859683) (lf 9150548947436481200212) (lf 1859683) (lf 1859683)) (node (lf 3408201) (lf 6494019608349008805910) (lf 3408201) (lf 3408201)))) (node (node (node (lf 2483134469) (lf 819738704125280280) (lf 7453340380972290916390) (lf 2483134469)) (node (lf 88859811120685952352403462) (lf 8855464059666025971736) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 44535388872717) (lf 139646432919604) (lf 44535388872717) (lf 44535388872717)) (node (lf 61030076833839) (lf 7969660047360073564168) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 1302673) (lf 92368305700904) (lf 1302673) (lf 1302673)) (node (lf 4228243495) (lf 589882) (lf 4228243495) (lf 4228243495)) (node (lf 5704933397) (lf 8265060179407863906358) (lf 5704933397) (lf 5704933397)) (node (lf 8121032793) (lf 1071931485487693832) (lf 8121032793) (lf 8121032793))) (node (node (lf 47830836387863) (lf 1008922873824018516) (lf 47830836387863) (lf 47830836387863)) (node (lf 8120623129) (lf 16107044966) (lf 8120623129) (lf 8120623129)) (node (lf 1117015867454570708) (lf 1080981565829988424) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 3211559) (lf 8781343814799604269076) (lf 3211559) (lf 3211559))) (node (node (lf 2214846491) (lf 9150341748868272947224) (lf 2214846491) (lf 2214846491)) (node (lf 1026937276495052932) (lf 9371954888128416448552) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 125909316706469) (lf 9150666041026793046100) (lf 125909316706469) (lf 125909316706469)) (node (lf 3490135) (lf 891795196571336726) (lf 3490135) (lf 3490135)))) (node (node (node (lf 581639) (lf 1143997877296545816) (lf 8781587021274110623786) (lf 581639)) (node (lf 2751782921) (lf 116559507521576) (lf 2751782921) (lf 2751782921)) (node (lf 7449731147) (lf 1117004865827602484) (lf 7449731147) (lf 7449731147)) (node (lf 1144045712696787118) (lf 6493947543058389352456) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 3288473613) (lf 3892740107) (lf 3288473613) (lf 3288473613)) (node (lf 26941055115281) (lf 16643981384) (lf 26941055115281) (lf 26941055115281)) (node (lf 12618104419557713788998) (lf 9371954895824997842998) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 3162371) (lf 5682272791614206427148) (lf 3162371) (lf 3162371))) (node (node (lf 7895918115861830975622) (lf 1117012563684425818) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 69823216705567) (lf 954855485616848936) (lf 69823216705567) (lf 69823216705567)) (node (lf 696397) (lf 139646433280072) (lf 696397) (lf 696397)) (node (lf 3244337) (lf 7453376399873705295892) (lf 3244337) (lf 3244337))) (node (node (lf 1318945) (lf 1080947480969248792) (lf 1318945) (lf 1318945)) (node (lf 57729259987013) (lf 131948911951916) (lf 57729259987013) (lf 57729259987013)) (node (lf 62129454243941) (lf 9372062999808240975958) (lf 62129454243941) (lf 62129454243941)) (node (lf 3178857) (lf 8781559990880253329434) (lf 3178857) (lf 3178857))))) (node (node (node (node (lf 155655) (lf 3424627) (lf 1071944679627227168) (lf 155655)) (node (lf 12013838499) (lf 1080947480969412632) (lf 12013838499) (lf 12013838499)) (node (lf 99135754527527676485877768) (lf 1080980466318344236) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 108807751488355205487820872) (lf 9372063005305799114848) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 1138699) (lf 14630469643) (lf 7969930297422576746566) (lf 1138699)) (node (lf 92919873962120) (lf 17046683692) (lf 92919873962120) (lf 92919873962120)) (node (lf 101553901350691461298487312) (lf 1026943867054456884) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 811059) (lf 7969741112153366380552) (lf 811059) (lf 811059))) (node (node (lf 1812111379) (lf 954863182198259723) (lf 1812111379) (lf 1812111379)) (node (lf 100067571941522) (lf 139652204838996) (lf 100067571941522) (lf 100067571941522)) (node (lf 48934106603545) (lf 1117015860944044090) (lf 48934106603545) (lf 48934106603545)) (node (lf 3162383) (lf 7969786150348663422988) (lf 3162383) (lf 3162383))) (node (node (lf 5972959257) (lf 100065759117336) (lf 5972959257) (lf 5972959257)) (node (lf 5033746499) (lf 954855485617012776) (lf 5033746499) (lf 5033746499)) (node (lf 1144037465285836958) (lf 1080976068271980620) (lf 1144037465285836958) (lf 1144037465285836958)) (node (lf 3244351) (lf 7969714098252183502870) (lf 3244351) (lf 3244351)))) (node (node (node (lf 1335435) (lf 3441023) (lf 882795693897973796) (lf 1335435)) (node (lf 92370051022980) (lf 8855401009271242670104) (lf 92370051022980) (lf 92370051022980)) (node (lf 129207314800843) (lf 1026920777309929524) (lf 129207314800843) (lf 129207314800843)) (node (lf 129207851638955) (lf 6272523563778688778248) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 112159850864778) (lf 17046790270) (lf 112159850864778) (lf 112159850864778)) (node (lf 26941055082509) (lf 12214403126) (lf 26941055082509) (lf 26941055082509)) (node (lf 6107619411) (lf 1144046255204073524) (lf 6107619411) (lf 6107619411)) (node (lf 8523800631) (lf 7674728314962298044424) (lf 8523800631) (lf 8523800631))) (node (node (lf 10182981059645083369476) (lf 125353654517832) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 135801968320663) (lf 125359358771296) (lf 135801968320663) (lf 135801968320663)) (node (lf 66526426767385) (lf 1008922871206674504) (lf 66526426767385) (lf 66526426767385)) (node (lf 3195163) (lf 7305586274501646270484) (lf 3195163) (lf 3195163))) (node (node (lf 972865490711117960) (lf 6715371531134182948888) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 97926681079912863791333380) (lf 9371900844932887904296) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15772459235) (lf 8855419056655101018196) (lf 15772459235) (lf 15772459235)) (node (lf 3162443) (lf 765694407004733462) (lf 3162443) (lf 3162443)))) (node (node (node (lf 10000343173) (lf 918817891967762443) (lf 972868785957175334) (lf 10000343173)) (node (lf 6715398561535624495238) (lf 1116976278525493272) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 112713566560397) (lf 123151745351732) (lf 112713566560397) (lf 112713566560397)) (node (lf 140203907735787) (lf 6051207670890045292552) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 1433739) (lf 1080956278874701864) (lf 1433739) (lf 1433739)) (node (lf 11879702695) (lf 15301640250) (lf 11879702695) (lf 11879702695)) (node (lf 119311307530437) (lf 954863183406465078) (lf 119311307530437) (lf 119311307530437)) (node (lf 16712122584) (lf 6051198665889813790732) (lf 16712122584) (lf 16712122584))) (node (node (lf 84023517546404981246148614) (lf 1117009264881107028) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 8120508441) (lf 136355146301546) (lf 8120508441) (lf 8120508441)) (node (lf 1117015867454554264) (lf 1080983764853276744) (lf 1117015867454554264) (lf 1117015867454554264)) (node (lf 3326247) (lf 720657311219318804) (lf 3326247) (lf 3326247))) (node (node (lf 4228112411) (lf 83567715909656) (lf 4228112411) (lf 4228112411)) (node (lf 98530627489893313900199942) (lf 9371972902526925963304) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 125909249589412) (lf 8412724221582542372950) (lf 125909249589412) (lf 125909249589412)) (node (lf 3514795) (lf 972859989864153110) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1630343) (lf 1105972) (lf 891809490222497840) (lf 1630343)) (node (lf 26940786647049) (lf 11275124776) (lf 26940786647049) (lf 26940786647049)) (node (lf 1712335) (lf 1026937269984591924) (lf 1712335) (lf 1712335)) (node (lf 62129856716849) (lf 693629116385280008) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 3288604689) (lf 116553870114827) (lf 3288604689) (lf 3288604689)) (node (lf 91882494582086001678942224) (lf 119860458373196) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 14564384979) (lf 1053942375477198902) (lf 14564384979) (lf 14564384979)) (node (lf 3318163) (lf 6493929530858903093260) (lf 3318163) (lf 3318163))) (node (node (lf 1253401) (lf 1080987064931844192) (lf 1253401) (lf 1253401)) (node (lf 12819292335) (lf 92365822263336) (lf 12819292335) (lf 12819292335)) (node (lf 15101288607) (lf 1144046255204073544) (lf 15101288607) (lf 15101288607)) (node (lf 3375413) (lf 7674755343157132083220) (lf 3375413) (lf 3375413))) (node (node (lf 10625756950164884619280) (lf 7896026202248525037592) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 44535120453641) (lf 1008906378532012076) (lf 44535120453641) (lf 44535120453641)) (node (lf 66528037642343) (lf 9150593986731289870426) (lf 66528037642343) (lf 66528037642343)) (node (lf 3359083) (lf 7305649331493499338784) (lf 3359083) (lf 3359083))))) (node (node (node (node (lf 286739) (lf 3375481) (lf 7305676355290286866468) (lf 286739)) (node (lf 15235080355) (lf 8265060162915189489688) (lf 15235080355) (lf 15235080355)) (node (lf 50032947060803) (lf 1080987063388209196) (lf 50032947060803) (lf 50032947060803)) (node (lf 108807751488355205487591464) (lf 9150666049822886068324) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 614411) (lf 15301959780) (lf 1071965570348154950) (lf 614411)) (node (lf 25841543503907) (lf 13690830900) (lf 25841543503907) (lf 25841543503907)) (node (lf 132506252353743) (lf 1144037459110920244) (lf 132506252353743) (lf 132506252353743)) (node (lf 2023603) (lf 7674611221371986198536) (lf 2023603) (lf 2023603))) (node (node (lf 12013707411) (lf 1008906381149601846) (lf 12013707411) (lf 12013707411)) (node (lf 3691405335) (lf 14362132566) (lf 3691405335) (lf 3691405335)) (node (lf 66526426882121) (lf 1117024657037197370) (lf 66526426882121) (lf 66526426882121)) (node (lf 3293455) (lf 7969876222341210996748) (lf 3293455) (lf 3293455))) (node (node (lf 119307280507029) (lf 116558433779736) (lf 119307280507029) (lf 119307280507029)) (node (lf 15235326147) (lf 92365822427176) (lf 15235326147) (lf 15235326147)) (node (lf 6510223393) (lf 9150639015030982262860) (lf 6510223393) (lf 6510223393)) (node (lf 3547567) (lf 6493992586751244533782) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1597603) (lf 9060286475) (lf 972867686445547556) (lf 1597603)) (node (lf 125355601207428) (lf 8412724187497681911832) (lf 125355601207428) (lf 125355601207428)) (node (lf 8634058124478226456714) (lf 4832313396) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 129207784521898) (lf 5534689829625983565832) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 647185) (lf 92368305291304) (lf 647185) (lf 647185)) (node (lf 1433647) (lf 119858981978166) (lf 1433647) (lf 1433647)) (node (lf 14295916691) (lf 954863182198407222) (lf 14295916691) (lf 14295916691)) (node (lf 17114800375) (lf 7969885227341442498568) (lf 17114800375) (lf 17114800375))) (node (node (lf 83572884127876) (lf 954875280517398604) (lf 83572884127876) (lf 83572884127876)) (node (lf 1107986125593821334) (lf 136354475212896) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 119311441764505) (lf 1080980466318344264) (lf 119311441764505) (lf 119311441764505)) (node (lf 3178785) (lf 8781325800401094754324) (lf 3178785) (lf 3178785))) (node (node (lf 10404368998033136959498) (lf 7822176175558769311768) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 125908377182403) (lf 9371909852132142661672) (lf 125908377182403) (lf 125908377182403)) (node (lf 15772442787) (lf 9150611997831264501844) (lf 15772442787) (lf 15772442787)) (node (lf 3178833) (lf 7305766419586253045782) (lf 3178833) (lf 3178833)))) (node (node (node (lf 11074117765) (lf 1008889888475185176) (lf 792726999885283370) (lf 11074117765)) (node (lf 1384489) (lf 9371999915328597213208) (lf 1384489) (lf 1384489)) (node (lf 114362968260748) (lf 136347495497780) (lf 114362968260748) (lf 114362968260748)) (node (lf 140203907735727) (lf 7231799291609604079624) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 1695879) (lf 100059182366731) (lf 1695879) (lf 1695879)) (node (lf 12819226795) (lf 14227767368) (lf 12819226795) (lf 12819226795)) (node (lf 118761551708356) (lf 9150548930943806783542) (lf 118761551708356) (lf 118761551708356)) (node (lf 210015244697710) (lf 7010429357724455305228) (lf 210015244697710) (lf 210015244697710))) (node (node (lf 118207768879251) (lf 1008923973604081750) (lf 118207768879251) (lf 118207768879251)) (node (lf 34638576050203) (lf 139654620758136) (lf 34638576050203) (lf 34638576050203)) (node (lf 14698569883) (lf 1117015860944044104) (lf 14698569883) (lf 14698569883)) (node (lf 3260715) (lf 738671709728833556) (lf 3260715) (lf 3260715))) (node (node (lf 12819112095) (lf 1116976278525018136) (lf 12819112095) (lf 12819112095)) (node (lf 98531217821735768159698950) (lf 9150638995239772962856) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 57731273252903) (lf 9371954913417183887446) (lf 57731273252903) (lf 57731273252903)) (node (lf 3457381) (lf 7969741122048971030554) (lf 3457381) (lf 3457381)))) (node (node (node (lf 79790579942186610048679940) (lf 12214951990) (lf 7674728344649111994430) (lf 79790579942186610048679940)) (node (lf 57727112224777) (lf 139649252048936) (lf 57727112224777) (lf 57727112224777)) (node (lf 16040714443) (lf 981902372551442484) (lf 16040714443) (lf 16040714443)) (node (lf 1657386792661942320) (lf 7969714090555602108424) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 10805715085) (lf 123154631229492) (lf 10805715085) (lf 10805715085)) (node (lf 132503030849705) (lf 128656551526476) (lf 132503030849705) (lf 132503030849705)) (node (lf 14564384919) (lf 9371999931821271629878) (lf 14564384919) (lf 14564384919)) (node (lf 3383707) (lf 7969669056758351577100) (lf 3383707) (lf 3383707))) (node (node (lf 18143619768329) (lf 1144037459715145824) (lf 18143619768329) (lf 18143619768329)) (node (lf 17114325151) (lf 819747495050919976) (lf 17114325151) (lf 17114325151)) (node (lf 17114603727) (lf 8265105227498765598796) (lf 17114603727) (lf 17114603727)) (node (lf 3522869) (lf 1071938082557460500) (lf 3522869) (lf 3522869))) (node (node (lf 15100813471) (lf 8633895965198249279512) (lf 15100813471) (lf 15100813471)) (node (lf 48933703852101) (lf 1144014369366392876) (lf 48933703852101) (lf 48933703852101)) (node (lf 66527500754985) (lf 1026943867188707424) (lf 66527500754985) (lf 66527500754985)) (node (lf 3539307) (lf 765699904562872352) (lf 3539307) (lf 3539307))))) (node (node (node (node (lf 1106053) (lf 3473785) (lf 7305703376888051138596) (lf 1106053)) (node (lf 29140078370853) (lf 7896161310237346398232) (lf 29140078370853) (lf 29140078370853)) (node (lf 99740291179273090748661770) (lf 1117021358502264876) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1630363545429098570) (lf 1117021358502264934) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 1663115) (lf 15704580202) (lf 1071975465952804952) (lf 1663115)) (node (lf 90068884532267569981440010) (lf 15033172020) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 132506252353681) (lf 1144039658134208564) (lf 132506252353681) (lf 132506252353681)) (node (lf 135255098540210) (lf 7453277314084833198088) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 14161207443) (lf 1053942375476805643) (lf 14161207443) (lf 14161207443)) (node (lf 30239992635415) (lf 139652339056726) (lf 30239992635415) (lf 30239992635415)) (node (lf 66526963769429) (lf 981896874993221704) (lf 66526963769429) (lf 66526963769429)) (node (lf 3227925) (lf 936825695286984716) (lf 3227925) (lf 3227925))) (node (node (lf 119307817394325) (lf 125354526933016) (lf 119307817394325) (lf 119307817394325)) (node (lf 14161633475) (lf 8265060171711282511912) (lf 14161633475) (lf 14161633475)) (node (lf 15101272225) (lf 8265105231896812109908) (lf 15101272225) (lf 15101272225)) (node (lf 3227975) (lf 7453232285785140805654) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1409359877) (lf 756688309341978648) (lf 7305703377987562766374) (lf 1409359877)) (node (lf 88858040197222780681601030) (lf 9150593950447406153752) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 5436448843) (lf 123151745237044) (lf 5436448843) (lf 5436448843)) (node (lf 69826572574827) (lf 7231790284410349322248) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 647215) (lf 92368305455144) (lf 647215) (lf 647215)) (node (lf 7449485359) (lf 128655075131446) (lf 7449485359) (lf 7449485359)) (node (lf 14698569923) (lf 1026920777310076982) (lf 14698569923) (lf 14698569923)) (node (lf 17114783927) (lf 7969930263337716285448) (lf 17114783927) (lf 17114783927))) (node (node (lf 116558232961156) (lf 1144026463994478603) (lf 116558232961156) (lf 116558232961156)) (node (lf 3691421721) (lf 131956697071716) (lf 3691421721) (lf 3691421721)) (node (lf 136904298930389) (lf 1008923970718318664) (lf 136904298930389) (lf 136904298930389)) (node (lf 3293473) (lf 6493947549655459119124) (lf 3293473) (lf 3293473))) (node (node (lf 981871590588432522) (lf 8412471985918548705304) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 125908377182341) (lf 1008898682353614888) (lf 125908377182341) (lf 125908377182341)) (node (lf 1603338648727339076) (lf 1144030862041202772) (lf 1603338648727339076) (lf 1603338648727339076)) (node (lf 3342673) (lf 7305793441184017317910) (lf 3342673) (lf 3342673)))) (node (node (node (lf 13221798021) (lf 1080947482513244184) (lf 891806191687614506) (lf 13221798021)) (node (lf 57727112241189) (lf 11274715176) (lf 57727112241189) (lf 57727112241189)) (node (lf 5436465227) (lf 1008918473160097844) (lf 5436465227) (lf 5436465227)) (node (lf 1144046262788374702) (lf 7969669054559328321544) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 7600842271574581133446) (lf 131950724382764) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 16040583343) (lf 15301640264) (lf 16040583343) (lf 16040583343)) (node (lf 118761551593620) (lf 1008906378935009334) (lf 118761551593620) (lf 118761551593620)) (node (lf 140204310388927) (lf 7674512144379207122956) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 100615985488019) (lf 1117010364392734806) (lf 100615985488019) (lf 100615985488019)) (node (lf 11584834533905444192282) (lf 1144006672784916520) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 745557) (lf 1117018059967332424) (lf 745557) (lf 745557)) (node (lf 3457325) (lf 6494019607249497178132) (lf 3457325) (lf 3457325))) (node (node (lf 1302683) (lf 963853888912785432) (lf 1302683) (lf 1302683)) (node (lf 117661570228358) (lf 117653515960364) (lf 117661570228358) (lf 117661570228358)) (node (lf 108203214782563847118798886) (lf 9371972927815693402198) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3408231) (lf 7674728324857902694426) (lf 3408231) (lf 3408231)))) (node (node (node (lf 79791760605869320014209030) (lf 1105992) (lf 936853183077679166) (lf 79791760605869320014209030)) (node (lf 7046766601) (lf 13690830892) (lf 7046766601) (lf 7046766601)) (node (lf 1712209) (lf 1117010363385823284) (lf 1712209) (lf 1712209)) (node (lf 16175186128) (lf 6493992579054663139336) (lf 16175186128) (lf 16175186128))) (node (node (lf 11879456905) (lf 131948911951883) (lf 11879456905) (lf 11879456905)) (node (lf 132503030800529) (lf 117661971955796) (lf 132503030800529) (lf 132503030800529)) (node (lf 16577650887) (lf 136347495497786) (lf 16577650887) (lf 16577650887)) (node (lf 3260681) (lf 6051252709085342334988) (lf 3260681) (lf 3260681))) (node (node (lf 48929945346057) (lf 1144039658134208523) (lf 48929945346057) (lf 48929945346057)) (node (lf 1564849) (lf 8264961092519480180776) (lf 1564849) (lf 1564849)) (node (lf 14698602655) (lf 8265123241897275113548) (lf 14698602655) (lf 14698602655)) (node (lf 3277113) (lf 6493947550754970746902) (lf 3277113) (lf 3277113))) (node (node (lf 15100813457) (lf 1116976278525132824) (lf 15100813457) (lf 15100813457)) (node (lf 48933166948361) (lf 6845693996) (lf 48933166948361) (lf 48933166948361)) (node (lf 62129454227497) (lf 1053965465221382240) (lf 62129454227497) (lf 62129454227497)) (node (lf 3342703) (lf 7674728328156437577760) (lf 3342703) (lf 3342703)))))) (node (node (node (node (node (lf 155653) (lf 3482023) (lf 909815092638990368) (lf 155653)) (node (lf 2886000675) (lf 1008889885857742872) (lf 2886000675) (lf 2886000675)) (node (lf 57730333745161) (lf 1117004865827602476) (lf 57730333745161) (lf 57730333745161)) (node (lf 66528037642281) (lf 9371999954911015813216) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 756683911430455428) (lf 14228185172) (lf 891820485338775620) (lf 756683911430455428)) (node (lf 792726454291169416) (lf 15704342572) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 62128917192777) (lf 1080983764853276724) (lf 62128917192777) (lf 62128917192777)) (node (lf 974947) (lf 6494001586253917896712) (lf 974947) (lf 974947))) (node (node (lf 7674638256168252833928) (lf 100064618414134) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 3959873587) (lf 128657088397396) (lf 3959873587) (lf 3959873587)) (node (lf 53332287348821) (lf 1008923970718318650) (lf 53332287348821) (lf 53332287348821)) (node (lf 3244301) (lf 7969741114352389636108) (lf 3244301) (lf 3244301))) (node (node (lf 5972893717) (lf 92369177608216) (lf 5972893717) (lf 5972893717)) (node (lf 1597507) (lf 9150404808059149271080) (lf 1597507) (lf 1597507)) (node (lf 1144037465285902542) (lf 8855464088253328293964) (lf 1144037465285902542) (lf 1144037465285902542)) (node (lf 3473723) (lf 693636812966674454) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1204359) (lf 3359103) (lf 7305766427282834440228) (lf 1204359)) (node (lf 88255274414891845003001860) (lf 8265105198911463276568) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 120410282221763) (lf 963870381587218484) (lf 120410282221763) (lf 120410282221763)) (node (lf 131407411962059) (lf 9372063014101892137072) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 112709673787525) (lf 16644104312) (lf 112709673787525) (lf 112709673787525)) (node (lf 26941055131685) (lf 16643981364) (lf 26941055131685) (lf 26941055131685)) (node (lf 1080987069898653840) (lf 1117021358502264884) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 8121147447) (lf 7969849198544423469064) (lf 8121147447) (lf 8121147447))) (node (node (lf 46732801155093) (lf 136348502523962) (lf 46732801155093) (lf 46732801155093)) (node (lf 105015642742935) (lf 131956025983066) (lf 105015642742935) (lf 105015642742935)) (node (lf 66526963769417) (lf 1144026463994478664) (lf 66526963769417) (lf 66526963769417)) (node (lf 3293463) (lf 6272568606372032331796) (lf 3293463) (lf 3293463))) (node (node (lf 972865490711134356) (lf 139648178307096) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 55530505183301) (lf 954855486825070632) (lf 55530505183301) (lf 55530505183301)) (node (lf 6913040483) (lf 9371909876321398472788) (lf 6913040483) (lf 6913040483)) (node (lf 3424585) (lf 7010528442413815775254) (lf 3424585) (lf 3424585)))) (node (node (node (lf 2483200005) (lf 819738698689216523) (lf 8781505954281794551846) (lf 2483200005)) (node (lf 96218610196643) (lf 9371972893730832941080) (lf 96218610196643) (lf 96218610196643)) (node (lf 5167947789) (lf 112155286896692) (lf 5167947789) (lf 5167947789)) (node (lf 69826438324303) (lf 666607518621007880) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 1433745) (lf 1053934681110429736) (lf 1433745) (lf 1433745)) (node (lf 7449468967) (lf 13690830906) (lf 7449468967) (lf 7449468967)) (node (lf 5973385237) (lf 918834386387435574) (lf 5973385237) (lf 5973385237)) (node (lf 1693419988264484952) (lf 5534689831825006821388) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 47832447000599) (lf 1008922874092453972) (lf 47832447000599) (lf 47832447000599)) (node (lf 3557105689) (lf 16643981414) (lf 3557105689) (lf 3557105689)) (node (lf 1008925627905638552) (lf 1117010363385823304) (lf 1008925627905638552) (lf 1008925627905638552)) (node (lf 3227943) (lf 6051252713483388846100) (lf 3227943) (lf 3227943))) (node (node (lf 2214846487) (lf 9371702677753190219800) (lf 2214846487) (lf 2214846487)) (node (lf 1026937276964839556) (lf 1026913080863129640) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 15369781444) (lf 9372026969911710318676) (lf 15369781444) (lf 15369781444)) (node (lf 3227993) (lf 7969903249436533407766) (lf 3227993) (lf 3227993)))) (node (node (node (lf 1122439) (lf 1105964) (lf 972870984980430890) (lf 1122439)) (node (lf 7046766631) (lf 119858042454056) (lf 7046766631) (lf 7046766631)) (node (lf 7449731143) (lf 1144026463994478644) (lf 7449731143) (lf 7449731143)) (node (lf 1974385) (lf 7305604282303086018568) (lf 1974385) (lf 1974385))) (node (node (lf 2214731785) (lf 9060286516) (lf 2214731785) (lf 2214731785)) (node (lf 62125695672361) (lf 17046683720) (lf 62125695672361) (lf 62125695672361)) (node (lf 12618104419557713788950) (lf 1026920777444524086) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 3187075) (lf 6051207673089068548108) (lf 3187075) (lf 3187075))) (node (node (lf 7896026202252887867526) (lf 1026943869671735392) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 11732412989545260630046) (lf 981877083783725096) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 15101288663) (lf 1080992560946430024) (lf 15101288663) (lf 15101288663)) (node (lf 3260721) (lf 7674737328758622568468) (lf 3260721) (lf 3260721))) (node (node (lf 1297054836638023696) (lf 1143997876691959832) (lf 1297054836638023696) (lf 1297054836638023696)) (node (lf 40136939708425) (lf 136347495333932) (lf 40136939708425) (lf 40136939708425)) (node (lf 66527500755045) (lf 8412724223781565628506) (lf 66527500755045) (lf 66527500755045)) (node (lf 3228009) (lf 936833391868379162) (lf 3228009) (lf 3228009))))) (node (node (node (node (lf 155659) (lf 3473779) (lf 6494001601647080685604) (lf 155659)) (node (lf 15235063971) (lf 1116976278525247512) (lf 15235063971) (lf 15235063971)) (node (lf 99135754527527676485861384) (lf 1117009263874179116) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 108807751488355205487820840) (lf 1080989262411513956) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 106507) (lf 14630871130) (lf 936857581124190278) (lf 106507)) (node (lf 96768366002312) (lf 12214255668) (lf 96768366002312) (lf 96768366002312)) (node (lf 101553901350691461298454544) (lf 123152148201524) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 1666396739890462770) (lf 747672311913824264) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 1812127763) (lf 963870384875814966) (lf 1812127763) (lf 1812127763)) (node (lf 3557072917) (lf 119861129461846) (lf 3557072917) (lf 3557072917)) (node (lf 53332287348809) (lf 131948912361530) (lf 53332287348809) (lf 53332287348809)) (node (lf 3211535) (lf 792710507210866700) (lf 3211535) (lf 3211535))) (node (node (lf 5972893705) (lf 10201022488) (lf 5972893705) (lf 5972893705)) (node (lf 13356277955) (lf 963862685005971496) (lf 13356277955) (lf 13356277955)) (node (lf 1144037465017401502) (lf 1117004865827815500) (lf 1144037465017401502) (lf 1144037465017401502)) (node (lf 3277119) (lf 720658410730946582) (lf 3277119) (lf 3277119)))) (node (node (node (lf 1597579) (lf 3473791) (lf 7674737337554715590692) (lf 1597579)) (node (lf 125355601207458) (lf 9150548914451132366872) (lf 125355601207458) (lf 125355601207458)) (node (lf 129207314768067) (lf 1080963973643681844) (lf 129207314768067) (lf 129207314768067)) (node (lf 130857656139978) (lf 6493884492663606050824) (lf 130857656139978) (lf 130857656139978))) (node (node (lf 112159649513604) (lf 92368305225768) (lf 112159649513604) (lf 112159649513604)) (node (lf 1351106279510458404) (lf 112162400469046) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 14430150867) (lf 1008906378532044854) (lf 14430150867) (lf 14430150867)) (node (lf 7986798679) (lf 882780300735184904) (lf 7986798679) (lf 7986798679))) (node (node (lf 10182981059645284720644) (lf 9060532296) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 855784546461073558) (lf 15033221216) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 103972048137830297584173080) (lf 1026937269984591944) (lf 103972048137830297584173080) (lf 103972048137830297584173080)) (node (lf 3244315) (lf 7453160227091591118868) (lf 3244315) (lf 3244315))) (node (node (lf 1269787) (lf 756688304174596120) (lf 1269787) (lf 1269787)) (node (lf 97926681115941660810297348) (lf 8265105207707556298792) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15369789635) (lf 9150566961834990714964) (lf 15369789635) (lf 15369789635)) (node (lf 3195211) (lf 7305703369191469744150) (lf 3195211) (lf 3195211)))) (node (node (node (lf 11074084997) (lf 954846692946640920) (lf 1071947978162110502) (lf 11074084997)) (node (lf 783718705347707014) (lf 1143997876692369432) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 114912724033677) (lf 125351037042740) (lf 114912724033677) (lf 114912724033677)) (node (lf 132507192090831) (lf 6124994647185017716744) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 1695883) (lf 1116985075625295912) (lf 1695883) (lf 1695883)) (node (lf 12819243183) (lf 16643981370) (lf 12819243183) (lf 12819243183)) (node (lf 119311307530389) (lf 8265105215404137693238) (lf 119311307530389) (lf 119311307530389)) (node (lf 16712122584) (lf 6124985642184786214924) (lf 16712122584) (lf 16712122584))) (node (node (lf 84023517546408279848181766) (lf 1117009265149542484) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 1405152774043533336) (lf 139653681234026) (lf 1405152774043533336) (lf 1405152774043533336)) (node (lf 1794139) (lf 1144034160575987784) (lf 1794139) (lf 1794139)) (node (lf 3162411) (lf 6272631656766815633428) (lf 3162411) (lf 3162411))) (node (node (lf 4228112407) (lf 918817891967926296) (lf 4228112407) (lf 4228112407)) (node (lf 98531217785703672605851654) (lf 1080956277062680616) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15369535652) (lf 1008923971121053782) (lf 15369535652) (lf 15369535652)) (node (lf 3375461) (lf 738675008263716890) (lf 3375461) (lf 3375461)))) (node (node (node (lf 1122313) (lf 425995) (lf 972874283515314224) (lf 1122313)) (node (lf 57727649128485) (lf 128654135607336) (lf 57727649128485) (lf 57727649128485)) (node (lf 16040730831) (lf 1080980466318344244) (lf 16040730831) (lf 16040730831)) (node (lf 62129454063665) (lf 6051252706886319079432) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 5436088337) (lf 117656804573236) (lf 5436088337) (lf 5436088337)) (node (lf 11216124826914795094032) (lf 123158993305676) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 119311441748119) (lf 1116992771199909942) (lf 119311441748119) (lf 119311441748119)) (node (lf 3350935) (lf 7010438364923710062604) (lf 3350935) (lf 3350935))) (node (node (lf 18143619768341) (lf 1117015861950873696) (lf 18143619768341) (lf 18143619768341)) (node (lf 12819292319) (lf 1080956277062271016) (lf 12819292319) (lf 12819292319)) (node (lf 15101255887) (lf 8043735291414593568844) (lf 15101255887) (lf 15101255887)) (node (lf 3391797) (lf 7969903248337021779988) (lf 3391797) (lf 3391797))) (node (node (lf 1297089471455625232) (lf 8043600154838469885976) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 57730333745223) (lf 1053942375476805676) (lf 57730333745223) (lf 57730333745223)) (node (lf 62129454243913) (lf 8855464095949909688410) (lf 62129454243913) (lf 62129454243913)) (node (lf 3391851) (lf 7453223284083444187168) (lf 3391851) (lf 3391851))))) (node (node (node (node (lf 548883) (lf 3408249) (lf 7453250307880231714852) (lf 548883)) (node (lf 12013887651) (lf 8412634115505134338072) (lf 12013887651) (lf 12013887651)) (node (lf 58829979623499) (lf 1117015860944044076) (lf 58829979623499) (lf 58829979623499)) (node (lf 108807751488355205353373736) (lf 9372026978707803340900) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 1155211) (lf 1106022) (lf 1071967769371410506) (lf 1155211)) (node (lf 58827831877675) (lf 14227767348) (lf 58827831877675) (lf 58827831877675)) (node (lf 132506252353741) (lf 125351171489844) (lf 132506252353741) (lf 132506252353741)) (node (lf 1859795) (lf 7969759126551875895304) (lf 1859795) (lf 1859795))) (node (node (lf 14161191059) (lf 1008906378532012043) (lf 14161191059) (lf 14161191059)) (node (lf 4228309031) (lf 128657222615126) (lf 4228309031) (lf 4228309031)) (node (lf 48934106505241) (lf 1144046255204073530) (lf 48934106505241) (lf 48934106505241)) (node (lf 3326223) (lf 882782499758440460) (lf 3326223) (lf 3326223))) (node (node (lf 88520954929289) (lf 117657945423896) (lf 88520954929289) (lf 88520954929289)) (node (lf 13624729795) (lf 1080956277062434856) (lf 13624729795) (lf 13624729795)) (node (lf 53332287299617) (lf 9371999943915899535436) (lf 53332287299617) (lf 53332287299617)) (node (lf 3195205) (lf 7010501420816051503126) (lf 3195205) (lf 3195205)))) (node (node (node (lf 7158066364012550996100) (lf 10201653272) (lf 1071946878650482724) (lf 7158066364012550996100)) (node (lf 1368103) (lf 1008889886260592664) (lf 1368103) (lf 1368103)) (node (lf 8634058124478159274122) (lf 112155286782004) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1071985919098699946) (lf 5682263782215928414216) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 385035) (lf 819747500218302504) (lf 385035) (lf 385035)) (node (lf 3288719403) (lf 123157516910646) (lf 3288719403) (lf 3288719403)) (node (lf 14698602707) (lf 963870381587365942) (lf 14698602707) (lf 14698602707)) (node (lf 16712130775) (lf 891787499989942280) (lf 16712130775) (lf 16712130775))) (node (node (lf 954846693886673028) (lf 981896878281670732) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 1107989974220062870) (lf 139653010145376) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 136904298930391) (lf 1117009263874179144) (lf 136904298930391) (lf 136904298930391)) (node (lf 3211553) (lf 6051225691885624573972) (lf 3211553) (lf 3211553))) (node (node (lf 85232590957989897410068490) (lf 7895963151853741735960) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 125908377247941) (lf 8265123222106065813544) (lf 125908377247941) (lf 125908377247941)) (node (lf 1053967672365564066) (lf 1053958868151615572) (lf 1053967672365564066) (lf 1053967672365564066)) (node (lf 3211601) (lf 7453340372176197894166) (lf 3211601) (lf 3211601)))) (node (node (node (lf 13221601413) (lf 1008889885857349643) (lf 7305766430581369323562) (lf 13221601413)) (node (lf 26940786663461) (lf 9372026936926361485336) (lf 26940786663461) (lf 26940786663461)) (node (lf 112713499443340) (lf 139646433034292) (lf 112713499443340) (lf 112713499443340)) (node (lf 140203773485263) (lf 7305586267904576503816) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 1433759) (lf 112159514787884) (lf 1433759) (lf 1433759)) (node (lf 16040452267) (lf 14362001480) (lf 16040452267) (lf 16040452267)) (node (lf 118761551708308) (lf 8412697182392592056374) (lf 118761551708308) (lf 118761551708308)) (node (lf 1720444884563640382) (lf 7231790286609372577804) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 100615985504407) (lf 1026938372113596502) (lf 100615985504407) (lf 100615985504407)) (node (lf 1414164371814629418) (lf 92362466754600) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 14698504347) (lf 1144037459110920264) (lf 14698504347) (lf 14698504347)) (node (lf 3309867) (lf 7969741118750436147220) (lf 3309867) (lf 3309867))) (node (node (lf 1319071) (lf 819738698689445912) (lf 1319071) (lf 1319071)) (node (lf 963883583311200390) (lf 9150666016837537234984) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 56631493189671) (lf 1026938369630568534) (lf 56631493189671) (lf 56631493189671)) (node (lf 3506533) (lf 8781397861293667696666) (lf 3506533) (lf 3506533)))) (node (node (node (lf 79791760533807327459983364) (lf 1105978) (lf 882809987549134910) (lf 79791760533807327459983364)) (node (lf 3288670217) (lf 426028) (lf 3288670217) (lf 3288670217)) (node (lf 1695943) (lf 1008923970718318644) (lf 1695943) (lf 1695943)) (node (lf 13577312605488242360368) (lf 720650714149552136) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 11879456909) (lf 125351036878859) (lf 11879456909) (lf 11879456909)) (node (lf 16174686383) (lf 131955086458956) (lf 16174686383) (lf 16174686383)) (node (lf 119311441649815) (lf 9372026953419035902006) (lf 119311441649815) (lf 119311441649815)) (node (lf 3178761) (lf 675616916899020812) (lf 3178761) (lf 3178761))) (node (node (lf 2214797335) (lf 1144037459110920203) (lf 2214797335) (lf 2214797335)) (node (lf 140200551833775) (lf 819747495990444072) (lf 140200551833775) (lf 140200551833775)) (node (lf 17114603679) (lf 963882477289128012) (lf 17114603679) (lf 17114603679)) (node (lf 3178809) (lf 6051225692985136201750) (lf 3178809) (lf 3178809))) (node (node (lf 10805780625) (lf 9371765728147973521432) (lf 10805780625) (lf 10805780625)) (node (lf 57729796874309) (lf 136347495383084) (lf 57729796874309) (lf 57729796874309)) (node (lf 57731273269289) (lf 8855464099248444571744) (lf 57731273269289) (lf 57731273269289)) (node (lf 3162479) (lf 792721502327144480) (lf 3162479) (lf 3162479))))) (node (node (node (node (lf 1138821) (lf 3506553) (lf 7453277329477995986980) (lf 1138821)) (node (lf 55528357437477) (lf 8265096191712208519192) (lf 55528357437477) (lf 55528357437477)) (node (lf 99740291233317385788735498) (lf 1117024657037197356) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1630363545429098538) (lf 1117024657037197414) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 1155085) (lf 15704342539) (lf 1155085) (lf 1155085)) (node (lf 95668988559498) (lf 15301640244) (lf 95668988559498) (lf 95668988559498)) (node (lf 1080987069898670284) (lf 128649974825012) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 2023543) (lf 792708308187611144) (lf 2023543) (lf 2023543))) (node (node (lf 12013756563) (lf 1080963973643681803) (lf 12013756563) (lf 12013756563)) (node (lf 34638307581975) (lf 123159932829786) (lf 34638307581975) (lf 34638307581975)) (node (lf 53332287332377) (lf 1008918473160097864) (lf 53332287332377) (lf 53332287332377)) (node (lf 3162391) (lf 972854492306014220) (lf 3162391) (lf 3162391))) (node (node (lf 119307280490633) (lf 10201382936) (lf 119307280490633) (lf 119307280490633)) (node (lf 15235375299) (lf 9150503887250951602216) (lf 15235375299) (lf 15235375299)) (node (lf 15101206689) (lf 8412679184486756958292) (lf 15101206689) (lf 15101206689)) (node (lf 3260743) (lf 7969741119849947774998) (lf 3260743) (lf 3260743)))) (node (node (node (lf 2483101701) (lf 756688309610414104) (lf 7969786164642314584102) (lf 2483101701)) (node (lf 88859811084653856798556166) (lf 9371954879332323426328) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 44535388921869) (lf 6845579316) (lf 44535388921869) (lf 44535388921869)) (node (lf 69826572574823) (lf 7305577260705321746440) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 81605370723245044590002182) (lf 1008898684568207400) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 3154468903) (lf 131953610063926) (lf 3154468903) (lf 3154468903)) (node (lf 14698569875) (lf 1080963973643829302) (lf 14698569875) (lf 14698569875)) (node (lf 16577650871) (lf 936823496263729160) (lf 16577650871) (lf 16577650871))) (node (node (lf 116558434312324) (lf 963886877550231636) (lf 116558434312324) (lf 116558434312324)) (node (lf 8120623157) (lf 136354743648356) (lf 8120623157) (lf 8120623157)) (node (lf 123709622493337) (lf 1026938369496236104) (lf 123709622493337) (lf 123709622493337)) (node (lf 3326241) (lf 7305604288900155785236) (lf 3326241) (lf 3326241))) (node (node (lf 119857371897994) (lf 756688307127386136) (lf 119857371897994) (lf 119857371897994)) (node (lf 1026937276964839618) (lf 8634085125178692206632) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 1603338648727339044) (lf 8855491114249139077204) (lf 1603338648727339044) (lf 1603338648727339044)) (node (lf 3391829) (lf 7674728322658879438870) (lf 3391829) (lf 3391829)))) (node (node (node (lf 73735) (lf 1080947480969019403) (lf 8781541985277836836906) (lf 73735)) (node (lf 3288670247) (lf 100066832859176) (lf 3288670247) (lf 3288670247)) (node (lf 5436465223) (lf 1026932871938015284) (lf 5436465223) (lf 5436465223)) (node (lf 1080995317913600174) (lf 675614717875765256) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 1187857) (lf 136348502523948) (lf 1187857) (lf 1187857)) (node (lf 8781505959783715651750) (lf 835656) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1761367) (lf 8634085132875273601078) (lf 1761367) (lf 1761367)) (node (lf 17114783935) (lf 7969660049559096819724) (lf 17114783935) (lf 17114783935))) (node (node (lf 118209782145171) (lf 1117010364661170262) (lf 118209782145171) (lf 118209782145171)) (node (lf 1564735) (lf 819747494782468136) (lf 1564735) (lf 1564735)) (node (lf 745549) (lf 128649974825032) (lf 745549) (lf 745549)) (node (lf 3522861) (lf 7305676346494193844244) (lf 3522861) (lf 3522861))) (node (node (lf 12819095703) (lf 1008889885857579032) (lf 12819095703) (lf 12819095703)) (node (lf 963883583311200390) (lf 119852807651372) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 108203214755541699262988326) (lf 1117010363385954390) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3424615) (lf 882790196339834906) (lf 3424615) (lf 3424615)))) (node (node (node (lf 92919001325701) (lf 1138760) (lf 972881980096708670) (lf 92919001325701)) (node (lf 97318121824421) (lf 14227767340) (lf 97318121824421) (lf 97318121824421)) (node (lf 53331750412361) (lf 1144031961552699444) (lf 53331750412361) (lf 53331750412361)) (node (lf 16175186096) (lf 7305649318299359805448) (lf 16175186096) (lf 16175186096))) (node (node (lf 14026940553) (lf 136348502523956) (lf 14026940553) (lf 14026940553)) (node (lf 16174686353) (lf 119860995244116) (lf 16174686353) (lf 16174686353)) (node (lf 14430036119) (lf 1008918473160097850) (lf 14430036119) (lf 14430036119)) (node (lf 3293449) (lf 7305649320498383061004) (lf 3293449) (lf 3293449))) (node (node (lf 5972893719) (lf 136348502524006) (lf 5972893719) (lf 5972893719)) (node (lf 1564833) (lf 8412535045109425029160) (lf 1564833) (lf 1564833)) (node (lf 17114554575) (lf 8855419052257054507084) (lf 17114554575) (lf 17114554575)) (node (lf 3309881) (lf 7010456384819777716246) (lf 3309881) (lf 3309881))) (node (node (lf 1008894837821472912) (lf 918817891968155672) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 57729259970569) (lf 128649974579244) (lf 57729259970569) (lf 57729259970569)) (node (lf 66527500738633) (lf 1080987063388258400) (lf 66527500738633) (lf 66527500738633)) (node (lf 3375473) (lf 882793494874718240) (lf 3375473) (lf 3375473)))))) (node (node (node (node (node (lf 286725) (lf 3359091) (lf 936836690403262496) (lf 286725)) (node (lf 11208532131) (lf 1026904284635660312) (lf 11208532131) (lf 11208532131)) (node (lf 99135754527527676485877828) (lf 963886874261880876) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 62129453998121) (lf 9150666047623862812768) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 756688309476966532) (lf 14228217940) (lf 936856481612562500) (lf 756688309476966532)) (node (lf 96768366002340) (lf 16107044908) (lf 96768366002340) (lf 96768366002340)) (node (lf 101553310987325458780586000) (lf 1117012562409111604) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 974899) (lf 7305658325498614562824) (lf 974899) (lf 974899))) (node (node (lf 1204243) (lf 918834384642424843) (lf 1204243) (lf 1204243)) (node (lf 12282388643) (lf 131955623329876) (lf 12282388643) (lf 12282388643)) (node (lf 48934106603593) (lf 1117010363385823290) (lf 48934106603593) (lf 48934106603593)) (node (lf 3260685) (lf 7969759128750899150860) (lf 3260685) (lf 3260685))) (node (node (lf 2214797321) (lf 10200907800) (lf 2214797321) (lf 2214797321)) (node (lf 4765294659) (lf 1008898681950650408) (lf 4765294659) (lf 4765294659)) (node (lf 1008926177661403294) (lf 9150611993433217990732) (lf 1008926177661403294) (lf 1008926177661403294)) (node (lf 3522875) (lf 8781343815899115896854) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1335431) (lf 3383707) (lf 855774096133701668) (lf 1335431)) (node (lf 125905424130211) (lf 8412679151501408124952) (lf 125905424130211) (lf 125905424130211)) (node (lf 129206375243971) (lf 981884780365135924) (lf 129206375243971) (lf 129206375243971)) (node (lf 131407411962027) (lf 5460866824533992112136) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 79174300680324) (lf 16643981323) (lf 79174300680324) (lf 79174300680324)) (node (lf 26941055131661) (lf 17046683700) (lf 26941055131661) (lf 26941055131661)) (node (lf 1728595) (lf 1144042956669141044) (lf 1728595) (lf 1728595)) (node (lf 8523800679) (lf 855758702970912776) (lf 8523800679) (lf 8523800679))) (node (node (lf 10182981044251920580612) (lf 116557561364552) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 135802505322663) (lf 136354072559706) (lf 135802505322663) (lf 135802505322663)) (node (lf 53332287234073) (lf 963886874261880904) (lf 53332287234073) (lf 53332287234073)) (node (lf 3326231) (lf 6493929535256949604372) (lf 3326231) (lf 3326231))) (node (node (lf 972861642219094152) (lf 756688303235072024) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 55531042054213) (lf 8855392010868080934952) (lf 55531042054213) (lf 55531042054213)) (node (lf 7181475939) (lf 8265123246295321624660) (lf 7181475939) (lf 7181475939)) (node (lf 3457353) (lf 7305676347593705472022) (lf 3457353) (lf 3457353)))) (node (node (node (lf 4630814725) (lf 83571943997464) (lf 7674737338654227218470) (lf 4630814725)) (node (lf 100616656707747) (lf 1053925882802782232) (lf 100616656707747) (lf 100616656707747)) (node (lf 114912724082885) (lf 116553870278708) (lf 114912724082885) (lf 114912724082885)) (node (lf 110620845065368920025317422) (lf 5682272789415183171592) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 1695889) (lf 1080956277062172679) (lf 1695889) (lf 1695889)) (node (lf 7449600047) (lf 14227767354) (lf 7449600047) (lf 7449600047)) (node (lf 5704818709) (lf 9150503894947532996662) (lf 5704818709) (lf 5704818709)) (node (lf 16712122584) (lf 5682263784414951669772) (lf 16712122584) (lf 16712122584))) (node (node (lf 84022336846697872777953286) (lf 1026937272601968724) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 8120606761) (lf 17046683750) (lf 8120606761) (lf 8120606761)) (node (lf 1117012018962530456) (lf 1144031961552699464) (lf 1117012018962530456) (lf 1117012018962530456)) (node (lf 3260711) (lf 7305631310497920057364) (lf 3260711) (lf 3260711))) (node (node (lf 4228128799) (lf 83566373732376) (lf 4228128799) (lf 4228128799)) (node (lf 1630279) (lf 8855464068462118993960) (lf 1630279) (lf 1630279)) (node (lf 15369781412) (lf 9372062998708729348180) (lf 15369781412) (lf 15369781412)) (node (lf 3318163) (lf 909809595080851478) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1237127) (lf 360459) (lf 1071950177185366058) (lf 1237127)) (node (lf 57727112241161) (lf 123156577386536) (lf 57727112241161) (lf 57727112241161)) (node (lf 14027448523) (lf 963886874261880884) (lf 14027448523) (lf 14027448523)) (node (lf 62129856913489) (lf 7674539163777948139528) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 3288473609) (lf 4832264203) (lf 3288473609) (lf 3288473609)) (node (lf 11215841098488869093392) (lf 116561923440716) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 103367511405016791359471638) (lf 8855464076158700388406) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3227907) (lf 6124994649384040972300) (lf 3227907) (lf 3227907))) (node (node (lf 7896026205551489900678) (lf 123154362843232) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 11732696719070832476190) (lf 1008898681950601256) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 15101288655) (lf 1144042956669141064) (lf 15101288655) (lf 15101288655)) (node (lf 3309873) (lf 7969885233938512265236) (lf 3309873) (lf 3309873))) (node (node (lf 1297089471455674392) (lf 819738699897421848) (lf 1297089471455674392) (lf 1297089471455674392)) (node (lf 48933703852103) (lf 139646432870444) (lf 48933703852103) (lf 48933703852103)) (node (lf 57731273498697) (lf 1008926170144309338) (lf 57731273498697) (lf 57731273498697)) (node (lf 3309929) (lf 972862188887408666) (lf 3309929) (lf 3309929))))) (node (node (node (node (lf 286731) (lf 3506547) (lf 7305658340891777351716) (lf 286731)) (node (lf 11476983971) (lf 1143997876692123672) (lf 11476983971) (lf 11476983971)) (node (lf 1663051) (lf 1117010363385823276) (lf 1663051) (lf 1663051)) (node (lf 108807456308923179341512744) (lf 1117018059967348836) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 221195) (lf 15033524320) (lf 8781587036667273412678) (lf 221195)) (node (lf 96768365985928) (lf 475188) (lf 96768365985928) (lf 96768365985928)) (node (lf 123709085573325) (lf 1080987063388209204) (lf 123709085573325) (lf 123709085573325)) (node (lf 2023651) (lf 6494019600652427411464) (lf 2023651) (lf 2023651))) (node (node (lf 10134659219) (lf 963870381587218443) (lf 10134659219) (lf 10134659219)) (node (lf 1387137825643986964) (lf 123159664394326) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 66526963769431) (lf 136347495743546) (lf 66526963769431) (lf 66526963769431)) (node (lf 3244303) (lf 7305793435686459179020) (lf 3244303) (lf 3244303))) (node (node (lf 88520954929301) (lf 10201137176) (lf 88520954929301) (lf 88520954929301)) (node (lf 13624713411) (lf 1008898681950765096) (lf 13624713411) (lf 13624713411)) (node (lf 1144034166482518174) (lf 1144026463994691660) (lf 1144034166482518174) (lf 1144034166482518174)) (node (lf 3309887) (lf 6125057705276382412822) (lf 3309887) (lf 3309887)))) (node (node (node (lf 1335443) (lf 3506559) (lf 891802893152731172) (lf 1335443)) (node (lf 1026913085091496068) (lf 9371909843336049639448) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 8043708269824413548682) (lf 1116992771199516724) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 130857656139946) (lf 7305541231908302716936) (lf 130857656139946) (lf 130857656139946))) (node (node (lf 253969) (lf 92368036855848) (lf 253969) (lf 253969)) (node (lf 1351104630041640972) (lf 116560447045686) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 14698586323) (lf 1116992771199549494) (lf 14698586323) (lf 14698586323)) (node (lf 7986798647) (lf 7453376393276635529224) (lf 7986798647) (lf 7986798647))) (node (node (lf 117108257235091) (lf 9328967752) (lf 117108257235091) (lf 117108257235091)) (node (lf 1107989974220161190) (lf 128657893703776) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 123709622509781) (lf 116555078336584) (lf 123709622509781) (lf 123709622509781)) (node (lf 3277083) (lf 7674521155976508391444) (lf 3277083) (lf 3277083))) (node (node (lf 50031738740763) (lf 756688305114120216) (lf 50031738740763) (lf 50031738740763)) (node (lf 117111747289283) (lf 8855401018067335692328) (lf 117111747289283) (lf 117111747289283)) (node (lf 15369789603) (lf 8855446078252865290324) (lf 15369789603) (lf 15369789603)) (node (lf 3244363) (lf 7453277321781414592534) (lf 3244363) (lf 3244363)))) (node (node (node (lf 13221568645) (lf 963853892201398296) (lf 7305703380186586021930) (lf 13221568645)) (node (lf 819750800968704134) (lf 8855491081263790243864) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 114362968260804) (lf 6845694004) (lf 114362968260804) (lf 114362968260804)) (node (lf 132507192090799) (lf 6272568599774962565128) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 1302663) (lf 1116985075893731368) (lf 1302663) (lf 1302663)) (node (lf 16040468655) (lf 17046683706) (lf 16040468655) (lf 16040468655)) (node (lf 117112149942421) (lf 8412679167994082541622) (lf 117112149942421) (lf 117112149942421)) (node (lf 2040024) (lf 6272559594774731063308) (lf 2040024) (lf 2040024))) (node (node (lf 84023517546408279781031942) (lf 1144030862041055243) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1405189058061467672) (lf 136355548954736) (lf 1405189058061467672) (lf 1405189058061467672)) (node (lf 6107521051) (lf 123152148201544) (lf 6107521051) (lf 6107521051)) (node (lf 3195179) (lf 6493992585651732906004) (lf 3195179) (lf 3195179))) (node (node (lf 10805829787) (lf 963853888912719896) (lf 10805829787) (lf 10805829787)) (node (lf 98531217821732469624815622) (lf 1116985074618515496) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 61029942616135) (lf 8855446079352376918102) (lf 61029942616135) (lf 61029942616135)) (node (lf 3391845) (lf 7305658335394219212826) (lf 3391845) (lf 3391845)))) (node (node (node (lf 40133852209157) (lf 1138740) (lf 1071953475720249392) (lf 40133852209157)) (node (lf 2751766537) (lf 131952670539816) (lf 2751766537) (lf 2751766537)) (node (lf 13893198023) (lf 1117009263874179124) (lf 13893198023) (lf 13893198023)) (node (lf 1657386792662138960) (lf 7305631303900850290696) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 5436219409) (lf 119852807651339) (lf 5436219409) (lf 5436219409)) (node (lf 11216124826914660876304) (lf 125358016593996) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 14564384967) (lf 1144014369366786102) (lf 14564384967) (lf 14564384967)) (node (lf 3449251) (lf 7453160222693544607756) (lf 3449251) (lf 3449251))) (node (node (lf 13745439023113) (lf 1117015860944044043) (lf 13745439023113) (lf 13745439023113)) (node (lf 17114325175) (lf 1116985074618105896) (lf 17114325175) (lf 17114325175)) (node (lf 17114603735) (lf 8265096220299510841420) (lf 17114603735) (lf 17114603735)) (node (lf 3424565) (lf 972858890352525332) (lf 3424565) (lf 3424565))) (node (node (lf 10805829785) (lf 8264961083723387158552) (lf 10805829785) (lf 10805829785)) (node (lf 48933166964745) (lf 1080963973643681836) (lf 48933166964745) (lf 48933166964745)) (node (lf 62129454243881) (lf 1144034160576086106) (lf 62129454243881) (lf 62129454243881)) (node (lf 3441003) (lf 738678306798600224) (lf 3441003) (lf 3441003))))) (node (node (node (node (lf 548899) (lf 3424633) (lf 7969759141945038684196) (lf 548899)) (node (lf 15235113123) (lf 8633995044390051610648) (lf 15235113123) (lf 15235113123)) (node (lf 58829979639883) (lf 1117018059967332396) (lf 58829979639883) (lf 58829979639883)) (node (lf 1925227) (lf 9372063007504822370404) (lf 1925227) (lf 1925227))) (node (node (lf 1269899) (lf 835595) (lf 972891875701358672) (lf 1269899)) (node (lf 90067113590792198824411146) (lf 14362001460) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 123709085556881) (lf 1080989262411497524) (lf 123709085556881) (lf 123709085556881)) (node (lf 1859763) (lf 765686710423339016) (lf 1859763) (lf 1859763))) (node (node (lf 10403111059) (lf 1026920777309929483) (lf 10403111059) (lf 10403111059)) (node (lf 4228309015) (lf 131955757547606) (lf 4228309015) (lf 4228309015)) (node (lf 66526426882073) (lf 954875276826345544) (lf 66526426882073) (lf 66526426882073)) (node (lf 3178773) (lf 7674737324360576057356) (lf 3178773) (lf 3178773))) (node (node (lf 119307817394327) (lf 119856968712216) (lf 119307817394327) (lf 119307817394327)) (node (lf 14161600707) (lf 1116985074618269736) (lf 14161600707) (lf 14161600707)) (node (lf 1585320401054597152) (lf 9150666036628746534988) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3162439) (lf 738672809240461334) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1089541) (lf 10200743947) (lf 7010528451209908797478) (lf 1089541)) (node (lf 56628003282983) (lf 8634085116382599184408) (lf 56628003282983) (lf 56628003282983)) (node (lf 1679437) (lf 117653516009524) (lf 1679437) (lf 1679437)) (node (lf 1957999) (lf 5903624711100845686792) (lf 1957999) (lf 1957999))) (node (node (lf 385055) (lf 819747494782369803) (lf 385055) (lf 385055)) (node (lf 3288719399) (lf 125356540198966) (lf 3288719399) (lf 3288719399)) (node (lf 14430134467) (lf 981884780365283382) (lf 14430134467) (lf 14430134467)) (node (lf 16712130743) (lf 7674755336560062316552) (lf 16712130743) (lf 16712130743))) (node (node (lf 116558434312338) (lf 1008918476045942860) (lf 116558434312338) (lf 116558434312338)) (node (lf 9076653868811560468630) (lf 15301656676) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 123709622509721) (lf 1144030862041055304) (lf 123709622509721) (lf 123709622509721)) (node (lf 3244321) (lf 6125012668180596998164) (lf 3244321) (lf 3244321))) (node (node (lf 120407194820755) (lf 8043537104443686584344) (lf 120407194820755) (lf 120407194820755)) (node (lf 117111747289221) (lf 9150566937645734903848) (lf 117111747289221) (lf 117111747289221)) (node (lf 1876069) (lf 1080980466318491732) (lf 1876069) (lf 1876069)) (node (lf 3244369) (lf 855766399552307222) (lf 3244369) (lf 3244369)))) (node (node (node (lf 11074183301) (lf 1026904287253135384) (lf 7674737340853250474026) (lf 11074183301)) (node (lf 2751782949) (lf 9372062965723380514840) (lf 2751782949) (lf 2751782949)) (node (lf 114362968211596) (lf 963882476215304244) (lf 114362968211596) (lf 114362968211596)) (node (lf 140203773485231) (lf 7453160220494521352200) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 1695903) (lf 119856096297004) (lf 1695903) (lf 1695903)) (node (lf 12819226791) (lf 14630469704) (lf 12819226791) (lf 12819226791)) (node (lf 972894631594852500) (lf 8855419040162426601526) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 210015244697662) (lf 7305577262904345001996) (lf 210015244697662) (lf 210015244697662))) (node (node (lf 118208171548823) (lf 1053959967663112203) (lf 118208171548823) (lf 118208171548823)) (node (lf 1414164371814629402) (lf 819747494782402600) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 120410617757850) (lf 125351171489864) (lf 120410617757850) (lf 120410617757850)) (node (lf 3391789) (lf 747678908983590932) (lf 3391789) (lf 3391789))) (node (node (lf 10671579287) (lf 83567715975192) (lf 10671579287) (lf 10671579287)) (node (lf 113263053914246) (lf 9372062974519473537064) (lf 113263053914246) (lf 113263053914246)) (node (lf 61029808136231) (lf 8855464093750886432854) (lf 61029808136231) (lf 61029808136231)) (node (lf 3539301) (lf 765696606027989018) (lf 3539301) (lf 3539301)))) (node (node (node (lf 79791760605864921497911300) (lf 475147) (lf 7674737351848366751806) (lf 79791760605864921497911300)) (node (lf 7046832169) (lf 12214255660) (lf 7046832169) (lf 7046832169)) (node (lf 16040714439) (lf 117654589980724) (lf 16040714439) (lf 16040714439)) (node (lf 1657386792259289136) (lf 6125057697579801018376) (lf 1657386792259289136) (lf 1657386792259289136))) (node (node (lf 14026940557) (lf 125353654517812) (lf 14026940557) (lf 14026940557)) (node (lf 11879653521) (lf 136353133035596) (lf 11879653521) (lf 11879653521)) (node (lf 14430134471) (lf 116553870278714) (lf 14430134471) (lf 14430134471)) (node (lf 3211529) (lf 8781325796003048243212) (lf 3211529) (lf 3211529))) (node (node (lf 48930482233367) (lf 125353654534244) (lf 48930482233367) (lf 48930482233367)) (node (lf 140200551833759) (lf 7822239234749645635624) (lf 140200551833759) (lf 140200551833759)) (node (lf 14698602703) (lf 8855401037858544992332) (lf 14698602703) (lf 14698602703)) (node (lf 3211577) (lf 6125012669280108625942) (lf 3211577) (lf 3211577))) (node (node (lf 123705863905425) (lf 918817891968040984) (lf 123705863905425) (lf 123705863905425)) (node (lf 44535120437257) (lf 116553870278700) (lf 44535120437257) (lf 44535120437257)) (node (lf 66528037642341) (lf 9150612004428334268512) (lf 66528037642341) (lf 66528037642341)) (node (lf 3285391) (lf 7305766425083811184672) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 1204357) (lf 3187075) (lf 7969786163542802956324) (lf 1204357)) (node (lf 55528894308389) (lf 8412670144302153367576) (lf 55528894308389) (lf 55528894308389)) (node (lf 113813212455107) (lf 100059450884148) (lf 113813212455107) (lf 113813212455107)) (node (lf 1630363545428901930) (lf 1144050653250650214) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 9887652990688889487364) (lf 15704612970) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 1053937981793255562) (lf 835636) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 1008921229322190992) (lf 131948912361524) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 8523817079) (lf 8781442887394336833544) (lf 8523817079) (lf 8523817079))) (node (node (lf 14161240211) (lf 1116992772206690358) (lf 14161240211) (lf 14161240211)) (node (lf 105015642841255) (lf 125358956118106) (lf 105015642841255) (lf 105015642841255)) (node (lf 66526426865737) (lf 112157031759944) (lf 66526426865737) (lf 66526426865737)) (node (lf 3211543) (lf 5682272796012252938260) (lf 3211543) (lf 3211543))) (node (node (lf 119307817394313) (lf 128653061865496) (lf 119307817394313) (lf 119307817394313)) (node (lf 8338874188302428700867) (lf 7896161319033439420456) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 123709622460577) (lf 8634040113371674230868) (lf 123709622460577) (lf 123709622460577)) (node (lf 3293511) (lf 747680008495218710) (lf 3293511) (lf 3293511)))) (node (node (node (lf 4630585349) (lf 83571943833624) (lf 792724800862027814) (lf 4630585349)) (node (lf 88859811120682653817520134) (lf 1026904284770107416) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 42336231399437) (lf 131948912001076) (lf 42336231399437) (lf 42336231399437)) (node (lf 69826572574767) (lf 7453151213295266594824) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 1187979) (lf 1008898684836642856) (lf 1187979) (lf 1187979)) (node (lf 4228243499) (lf 136351656640566) (lf 4228243499) (lf 4228243499)) (node (lf 8043744303020015894674) (lf 1116992771199664182) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 1144050661371592886) (lf 972852293282758664) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 1237015) (lf 963886877818667092) (lf 1237015) (lf 1237015)) (node (lf 3691323417) (lf 139653278580836) (lf 3691323417) (lf 3691323417)) (node (lf 136903762026649) (lf 117654589980744) (lf 136903762026649) (lf 136903762026649)) (node (lf 3195173) (lf 7674539170375017906196) (lf 3195173) (lf 3195173))) (node (node (lf 981871590588432522) (lf 8633832914803465977880) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 954875284410613892) (lf 8855446054063609479208) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 1603336999258325028) (lf 9150639019429028773972) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3359063) (lf 882787997316579350) (lf 3359063) (lf 3359063)))) (node (node (node (lf 188423) (lf 1116976279532273688) (lf 909820590197129258) (lf 188423)) (node (lf 26940786663433) (lf 11274879016) (lf 26940786663433) (lf 26940786663433)) (node (lf 7449747535) (lf 112157031759924) (lf 7449747535) (lf 7449747535)) (node (lf 9372026984762365821102) (lf 8781325793804024987656) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 1140957193) (lf 100064618266676) (lf 1140957193) (lf 1140957193)) (node (lf 1450033) (lf 15704342600) (lf 1450033) (lf 1450033)) (node (lf 48934106488855) (lf 8855446061760190873654) (lf 48934106488855) (lf 48934106488855)) (node (lf 17114718399) (lf 666609717644263436) (lf 17114718399) (lf 17114718399))) (node (node (lf 118209782210711) (lf 1008926172358901850) (lf 118209782210711) (lf 118209782210711)) (node (lf 34638576148527) (lf 92363808997416) (lf 34638576148527) (lf 34638576148527)) (node (lf 794709) (lf 131948912361544) (lf 794709) (lf 794709)) (node (lf 3178801) (lf 7305766418486741418004) (lf 3178801) (lf 3178801))) (node (node (lf 1302679) (lf 1026904284635496472) (lf 1302679) (lf 1302679)) (node (lf 44535120453701) (lf 123151745187884) (lf 44535120453701) (lf 44535120453701)) (node (lf 108203214782563847118569510) (lf 1144031961552830550) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (node (lf 3457383) (lf 7674737332057157451802) (lf 3457383) (lf 3457383)))) (node (node (node (lf 92919001391241) (lf 13691314252) (lf 8781623061066245931070) (lf 92919001391241)) (node (lf 92919941079177) (lf 14630469676) (lf 92919941079177) (lf 92919941079177)) (node (lf 53331750395977) (lf 1008926169741606964) (lf 53331750395977) (lf 53331750395977)) (node (lf 132507124760752) (lf 7453223270889304653832) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 11879587985) (lf 136348770959412) (lf 11879587985) (lf 11879587985)) (node (lf 1080961229026295952) (lf 123159530176596) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 16577650839) (lf 1117004865827602490) (lf 16577650839) (lf 16577650839)) (node (lf 3326217) (lf 7453223273088327909388) (lf 3326217) (lf 3326217))) (node (node (lf 18143619751945) (lf 1117021359509012586) (lf 18143619751945) (lf 18143619751945)) (node (lf 12819243169) (lf 819747498003709992) (lf 12819243169) (lf 12819243169)) (node (lf 17114554527) (lf 1008918473562914892) (lf 17114554527) (lf 17114554527)) (node (lf 3359035) (lf 7305604289999667413014) (lf 3359035) (lf 3359035))) (node (node (lf 1335331) (lf 954846689523990552) (lf 1335331) (lf 1335331)) (node (lf 57730333810761) (lf 136347495497772) (lf 57730333810761) (lf 57730333810761)) (node (lf 66527500738601) (lf 1117015860944093280) (lf 66527500738601) (lf 66527500738601)) (node (lf 3408241) (lf 7674737335355692335136) (lf 3408241) (lf 3408241)))))))
set_option maxRecDepth 524288 in
private def p34316 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2160328084a1930134864520783a2036a902c47923c508be103822ea29f453c14d50b3813242ca901c04f217545860309160a40303e48a947118bda1292041c065010502f638880bc810714dc04151ff820611a406d51fd820647ee23580daa3f319ac24451f7812246228fac7970de947ce8d481eaa3e30e2c8e651ef80ba061c1318073000e08ea8afd15f017947b615e913aa3d7040c8f351e98f321eb641087aca3cf026416480da8867026c2195161862a090a385c05d017a1c2c40f86f500ee001c8e4479b817a45840a4470f817a1c2c387881f10221bd43cd807500120f2a8f2c32506f110d604d8434a3c701a416580daa31701ec8c581eaa3b7072c04791daa3c3164424651df88d6163a8eec31d2299476e08691d9863a46228ebc6391acd475601c80a2a3a701741f583cca3a302f438786f900ed1c5638a80bca39f01740b98148a39b186420e46e980ba1ba28e5c70b0179472689e823c901305e48a64749904620243464709813e1c243a451c780ba096401e8072a38b0d4c1b251c38df21d8a8b5c17301ca097c15b914d80ba45ac3e387490476004c003914ca2d7017437e872522d5457e8af82408f1b1fdc3c651c1a2c61cb23aac7c70ea946fe1678662a37b019c0ef84f302c51e863c887a0a3770824115470d8e1a02f28dcc2cf0cf546de8c581e4a36b015c8d9c207045546c637c8704a35f04340a3429786a60a5a401c069100546b60488296a35720a43c0c8230f0146a68b187368ea71fdc3a951a78eaa1c263e38708a2f7025407a917aa34b07e42d046eb8dd61eea878c2cb0495200e1658802902f206440b47138e2602f2417c7c30f9620ba3dec8230f791d363a690f105cd468e124832ea3431aa436b519f860a0d841ab519d81e644d2412c827104a446a8cdc195010d466623680daa32f11e42c551958096021a3a0c0f10e81453e05e914f0e9d464e40f874ca3231664280518f840a175c121518d90221d128c5c7370df3204437c518980be02f48b0814ea30f1d7c176477f904e1dfa8c2c0d706f1460e3a7876105d5386633485d11c311c0e4108702a30344e4175517fa1561f328bec5bd228b1a348a287cca2f7014c053517990421d3a8afd15f0e8945be030916ea2b7070c05e80a10e16207c3804741812a012405346ed8c762d1a375c0bd0dda1c52372c7410e921b9437586f50f3e456a8bbc70f01791ba605e870b0e1e1b9437486f50f36456e8ad8076a2eb20443cd51738e921f1c3cf517188e2163a8b7c2050479285e30c843d142d45b60bc91368e43017c073827502f202f4385870f0dca1ba437a872122d701cc0028146a2d3027c17387030ec320843b051678136119c06d5165a2c202f28aed15d0179458e4088720a2c31c848afc8110e1d457638890e9028d1d9e3758766a2b700241e65135812a44d238ec81f0e39456602f803d01ca05cc89bc073017a44dc37a51578fee1cba8a4d1490e8145560e48146a2a701940415151903e1d02040c06501011cae410872a8f2f207c3cb514f90421c320dec09703791c8e39187f70e8d45360a3807322971c748a4c81f0de9451e39a871990421c628a2c827100d08ce04c8232a1c7026c87151438dd61d228a0c2d7066544fe41487ed90461fb289ec749017a1bac389423385a60a82116c22d004208ca0dfc097037d44ee102823a837f045c0df5139817a1d7c89bc81f0e1544d602880a6a267030c06283789007081c125408780ca021a378c6f1100544c634f86d5215b42b4362512f804600cc11546f3809e4302377c82510561bcc37787fd0fba19c412e85daa25b11ec227512b812e06fa894c68308da198a893c6bd02b20c1c19851258a621b2a891c21104261a6a890c07f0351447e0ac8332a23b1a842f886c4a2371a7c36b476d90461db288cc6ad0792138a88bc6b70d9544568728034a2271aac36b508f8c7a0f24847480b90161a32888c4990d01443e35986e08f7f209c3df476f90321dba886c2fd05ea036a2dac02f006216d2885c14509c94426169829ca20f0b4414f5105876a113a881c429089d1296369866f104a209c3fe449d893a031c2525069803e00c41df4f139e260aac834510184120a7287fc4fd09ee048287ec06501f60a0c04050fb822604ca87cc09b08de0e5421a418f831e43de08781329d7743dc75d83e91d6543de8768ebd07da3ac287ac2eb21e71d04878c81f0ebd1e2640f8788a1df031c06b81fca1db0ffc1f38eb4a1d701ac1eb50e98fee1c8a873c0cd01a600d2872c20b041a1a6a1eac06b08de0f52871c4710869438635986b50b094346032810121a1437e33d868321bb0b3c86dc47901b5436608a84bea1af07542c350d581f207440ca81fca1a703e403290d1833e020a867c6b30d9543362ce90cb88d6128a864c06501f60a0c04250c7859e198285cc09b071e42e2862c4690b1301ac1c683d68b0b162406b8584a18711a425150c180ca03f404250bf83aa1674235858aa17b019423483d6a177019407e8082a173111c233842ea16f11a41ea50b589f213ac0d250b385aa0a82858c20f053942be40a87cf90461f3a856c8132157209c41250a98a821b2a0ddc11f0375429e25884b30069429610782d104a1428e286847f213942868508cb50a4a3332850c50f0a2632e284fc481090a360a84ec3c9080d) (ReplayFast.packedGroup 6 0x4afe2d585c6a57b0c0c1ac50438126024495c4fb5902e1fba7cdcfb51f360c6482152bb88d6126c06d52b98b4e188295bc0610f3e45d48a19177001e08f295ac09308c61f2a959c09501e6036a958c01f04554abe2ed88078fbe201a956c05501514aae2198435071e115a954c38b07e24a9e1e692a5a3ea01da951c1d5020247ea380c71d0e014a8601f80e704f20ff403b529f807e0f941e6929da3ea01d294dc04901514a66167867908da19727dacf9b1f694a5e08b92168aa7075c08b81b88377154c0dd52958cce173c32352938b0e4a4635c86e0a51f0c5c0a3528d839a0c740a3528b82c205a427981aaa5130ffc361861285330a941018298a50f0bfc06c84a0a43716cc90d5285863a0d92941c399072e1a6a940c7a10795453e04882bf06a6453a93fd149047946be18e91af0e4608ea93ec26323d949ee8ea83bea4f311a48755277895a134a93ac68f0d9149ce23b90eaa4e303d489a526f80ce077406d526d83be0582935c5ab0b8949a63258630a40f0c548f6519380ce481a394c353057e1ca48c9926700260a6a933c353039606c20f2c0430552027c383873903c9499616681e123f9436e0f090daa4c703ec8a952618c9a036a92fc10f02d1497602d83bea43b0774033921ca4b71c0c39a5259809a021292bc01f22a5495601c91b6a4a708f400b83cca48711e4921524588ea4912928c32906421a6a927c2b70ba219a432350db85b6436a923c475248d49362d58632a4971c6c3825249863245543918240a48f13f41ed5245871a48f2905d20b23d9490e36f922ea4830c648aa523f86060d5291ec4fd07b948ee234849ea4730e3491bc4ef07b948d601983c0a4631f2c38a86f50f4248c2919d22b0df948c603b8009079543d615b85d10cd243d411e43ad847a1d0c3a587950f421fa41d683cf0a121842917c2db0cc148b60178230a38305248e081b2a4571d9c17652298c6616ac2d98230a44f0e341ee5225a1ca08c2911c6f900ed488623b8588a4171d1c3bd834ca3ff0b6c8c1c47701b50a6615a918305311f0e18c91ed0e464552346c7c30d1947c60e1803b236d45a607b844d01511d3615382b5012245a4003874ca3df013490051dba29601ca8eac39307221a6a8e9c073229645528e7c101093d47360269152a39705cc8aa51c981ee029a19ac1630d7a0cba196c32d0d260cd28c7c6c3069d462e02e918a8e9b0ad43a65169811a45a2384c08d0e1145ae03091c8a2bf01848af515b81c2456a8acc04b22a543b607291ee8dcb018c3724827838a4562397c2bf0e5d0a5e048829690470ae417648218126473240fc09323e1206616191da9023018c8c7480f838a482a406c06b23fd202e0e291ce900b07148b547fb88ba474a3fcc08d23a91fde20090ec80ef017403b407380ba01ca03cc05d00f101d602e807480f7017403d41b1811e06c211dc0610475028e04680a28533024414c41b3811e06ca0dac08f03690f3e03183ce879b018c1e6409f811a027a20dc09308350f2e03183ca87a7018c1e943d180c60f4211fc061047d090e0308242847b018411e424180c209020a7c05f029d052602f81488297017c0a5414d80be05320a3c05f028d1066049841881430234050429b81220a6a20ec09308391fd640c880a8fbb20643ee47c190321f023d2c8190f491f4640c87d08eaf208c3ab4019902200623f2c8110fc91f1640887c48ef320443bc471b90221c6a3e5c81f23951b8e40f86e28f57207c3fa4793903e1eaa3c3c7930f0d1dce3c987728ebb1e4c3ae47c98f961f223e1c7cb0f851ea63e587a88fe320143f847df900a1f7a3d3c8050f4d1f4e40287d28dcf209c37347eb904e1faa3ecc8270fb11e463c887fa8fd31e443f447bb8f221eea3e3c7c70ff11f9e3e387e68efb1f1c3be477b8fee1dea39cc7f70e711e5641087948e7f208439f468d901e1a32403c80d0d191b9e403868c80331b9c00c46e38dc600628dbc0e500ba46da1b2c35303960afc1b251ed80c247b28aac10d00be4552878c06921e1449635a9124a20f026488351098132442287dc05721f5440604c9100a16f01ac85b50c381fa430a866c101219910be04d842e815b0254056424b80d2092a218c09b086109460348250849b01a4126424f80d2093a14ec09905390a7e04c829e8543026415050b1813242c2151c09905450586033816082cf019c0b3416980ce05a2044c065011102a604a80a881570254055416580ce05920b1c06702c506ee04b81ba8373025c0dc43d980d60f621edc06b07b50f561ca83d4a1a7013c86950a580d2429290fc04901e2454a90ec2db233146de8db8072a3171654200918aa43716c401a475b900a1d6a90cc0f3014f0254053521780ce07440ca8160a42b03ac173474d8e9a0a623b0c3150e891cbe04881cb06a61cbc0d8474f8ec21d3a8d4d1a903c946be0e58061063a46ba1ebc02500620f5a909c1d50b3607f21eec06b07b947160ea858e9013097c404472f8e5e0a6a89dc58b0b1a1d4e25a85568e5f1d4c397478f8f8e1e3a404c0e710111d161618061039647143a2913aa42307248a6c31922991d163a288110f153e6e18a83171f351ec63c887b0a1fb013487e4729903e1ca2384c2b701c644ec1538708a41f11b4229520d811a038c1558043013d482e084816d028d482604b81db23f9)) (q (ReplayFast.packedGroup 6 0x503602081268e5b049c38d872ca817033c01281b8a8130104070924aa80f1714a02c69509b1500e2a58549280312b426c4eab87d23aaa9ffc025003604ec29e8132a7fb0c7440246eb8556028a33ad3250ce9122e375848aa7f718f42ec53e3a7c6101a9fcc0e704be0adc3e5879b0dea001403953f7a362471a9fac3ef07d60fc484b53f3840a45aa9f8c7710b8145be15e916ea6831af49a053ef802a0f4a9f6c25527554fae15382ab1cf14fa61548e8ea7cf1a242ec508ba11610042019090a117422c202908c9d570f8c75553e58d2a1a3c2804e9d9d3a3a329f1c7a91039456e047915aa7c31eb43a153df8b4a16ea9eec2c323b94f6e76493d9838a3b129ebc4ad25d54f5634f86d2a7a710a431653d1863a0b0c8b253cf87161062324c5d70c914f3609d81a0a78b08842e0524b8142492c09352a7802e001c953529f80ce01949e2503b870e4a7a807d00f04d640ea9e5c6b5279301ac03384ad0a0139260be8e48a78b3c849e28181278f05d471953c580ce3c8403293c39c9205c471b4135804a006c09a4f21830e060c0bc8f20a783090c391814ea77f0de41c153bda76a034c06793bb8d921ad42c64e9d84aa3a72442c88510694ee642c88470792213a9dbd3b7277220ec19c883ea7730cec19f88aea76f210c45a834511bd4ed635986c8a767157c48453b180d24ec413a826f20194ec603480651d0a09a473b468d8d5a1a3488c479980d2019c1b7832c844b08043cc879f0e7e450c3f38225047e0cf430853af8df61e741f583cb001201d29d6c25d05d94eae15b916aa29b05e48a646e58dca08f29d4c4f50332058a1f0c38707c20f2a9d3c201274b0b1411e5223a4461eda9d1c04f010d439e87390eaa3cb0b5c8f251a788961d561c7842e8e0f1aec37041b186a60a9c38381b1000a004c8d347078e62455c3aa8707052e001c04f53a184ee0bb28d3c2b5234d4e7e0e4810d029d4e760e6810902e24a3a9cdc39d0d354e6606080bf071e016401a5397857a090a9cac05907814e4e0e6814ea3830724086816d23814e461dd80570b954e3e2398625073a10c29c6cb250ab62c1a9c5ca9d13360494580488590d60494442538980ce058c01480daa70f01a4126802b01b54e1635086c4a70712b49c0c6bd0d354dfe1d3937d8b4e16ea9bdc1d326454de630d913f0da54dd634f86c4a5ff16ac92692ff0c594dbe2148454a5ef171c2e2805b25ed4d3e31d927f8b4e4be430d4fb98c7216a430d4fa58a7a4bc27d0c05501593ca63e888008d9714fc3654e53a4fe01da434c86910f1393e35a86c890e73ee418a8fa090d321cc9ba934f10d24dbc29a93530196032404c88891ca6227c14a8e4f0d961acc1bc88ab06c23e92727c0bf0052007404c853b0a8204d441c9153028a3c940c18e4e9ca714d444480bf013600b4014801d013249349b588930d9614ec2a08887026a20e443e9153078605141d38f290306394a9b5c09b01324daa7d2d03706323e929a7d34f11514dd69a7937512e24de49ae855912c54de69a7937512e24dde2af894ca6eb4dd49ae912526e54dd6447855f110d4dce06680c90b0d4dc6240866ea4ab070c92a536f819600ac12852f38a7e1b3a29ac53525e54db606680c90b1d4dae34786328ee31f4c3b853698a5e4b728c3d2b5230d4d9e04d8095092a114a9b2c5a70b794d8e14a861ca6bb026c04b935ca6c320e44378125110d4d7e2d38295082a18829aec4af0aad4d6e256853309a94d6601c8072a6a70324014816902c24d3c9a95357852a0d6430e93558fe21e129a9d34911514aa623092a8a6a3026c04c9268a69f21cc19e886e8ea7026c04b8752a69b026c04a8452a697192c34053498d6a14e4365534785a2083c1265345a296051a9a1c2cb040e09f412646898d0a1a24271534182b212b4269850108ea162210ac215042e1a6a8f4c46107160f4c8f4841ca67f166c2c646e380c20804371533d88c60e2c2eb83d2a677175c1e853398d4e1b5299bc0ff266b074c06d533381fe4cc60ea80daa65f11dc1ed532d85924402995c0f9009a02026acc5eb0be217946ac4825904a204a1ccc4b709f60e6434d5329887a10e476a53278ce24c96378881aa53b4a741e5417b9dba05ec76251ad820203cc76d4f59856e0aec7ac51a7854e027c8d391aca647026416980daa64304240868ec68f37017c3cd531f80b600d298ec2b505ce1d3c8d6531b88ca173c1e6531981b2031c98bc24d262b008404253138cd60bb2988c1d7022e05a2987c4ef261b11d41ed52fb88de4bea8b2c1c522ca0532985c5410d9d4c262d285bca60f176c982c7d90f9945f62d2917c827b1adc3644137827a007c09b53038d2a1712980c4af09a54bfe16a9100a5fb14ec97852fb872a43aa97cc5bb078b1f443f743bd877a008c1e252f7871e0efa97ac68f0b8d4bce35a86caa5e312bc26a52ef895e1362970c69f0b5610a4970862ca5db12bc975c3b509b14ba614385ab05b2198a973c6bd06614b9617c867ca5c712b426b52e18c6e1b4a96fc6950b8e171402d8391077d4b7625684d4a5b7125496cc2f90d054b5e2148556a5ab0ed42e552d3822206e2968c4950b414b3e35e81590661187e31d861ea59b16ac31652cb8b5e00d23cac7950f694b262d785ad00694b1e0ec81b8a58b194c06d52c38eba0aba960c3a1089d) (ReplayFast.packedGroup 6 0x335aaa3c69109961b1aaa2c46d0945550e31e85eb0cdd550623b83dca11f1204847553fa1ca08aa4f7c34913dd54f61ce85c4aa770f249fd55398ac22bcaa9bc2f3050954d6345830eaa6703d43405531966654be2ac8b26aa5b316c2ae8c7ea5f3169ca6c85e525f1461606c9184aa572a6c2ac8a98aa530d244f84b7d867a0d1c5be55278bfa14942de9525a15e1b122dfc76f0fa20c3ca8b85beaa470d244c55395895e4e52a90c33d1985547e2d782270b8d54762b08b2caa37467422b55198a4a31129cac4d325e20e3c9ca55178742048c26c551595ee15845995513965615845775511966a158457c550f862a1fbc3ee85daaa1b2a6c2b08a92aa1712bc02d805709b1542617c8286a27f1904a6c913f2671541e57e855915fd36b66d685591b6151dea6c85e528ed5416a6c913f29f9540e1a189deaa03048c18754ff8ab6157c58e54fd8c821a9c36954fb96d20d046154bf3867a2fcaa7cc55b0ac6157c6bd54cba372532aa7bc7e70f3d2d6e10f8b5aa1e3008487854f58abe2ad2a79c81b0fbe1762a78c5a90c82521a8dfd1bf0cf54b2e2e685c707724b2aa77c525188d46e68dc8682a37f46fc34154ed8d221b22a75c33d156953a62af8a9aa9cf0be434054e5892a19eaa71c2fb05e6036a9bfc5fd26fd53862b18aeea9bf158c54954dd88f618dc34054db80a602b29cdc39b273553662d486410c35535e1df85caa9ab534c573856115fd534e2b1855f15d953468579374a917119ca4554cf88ce10c26a0c5090a3e3502a66c39508de10c2a65c4730cc55326223846709a612c42578434a98f144c36254c58d721a6aa61c0c70869530630485f1178952fe7dc8fb5295152f61a38a5ca9770cf41a38b8297030d1c5c049e593ca0d0c61854b9886a119c22b5467813600d40999466a96f0cf46734111822204caa5ac031004604e2a59c34b13c952c61ce8434a95f1aec19754ad873a0e3c2e254ab842e08242e354a98bd64e12a53c51b0a3e3542a52c6030d89528e31e85eb2261528608084a2a93f17dc338549d8d4e18f43694255a16219c412a85da9b6b36f431e8db4a93718ec3208d5ea9330b0c8a654978c7619046fe54958c7619046db54938c76190464f54918a1e14946934ebf89721a6a75dcebb1d7d523e1a08c28a91b1244a45c4730d01514ea2981a8937f0d241a389bea91318e46dd548787921762311c5a90c82188aa42c7f529071fbc3105481a6ea1b143518c7ca11711ec22b4d65a1163592a3fc13f09c951f631d9130a8f71fc441686d4a8f318f499c516580be4592a3bcfb5270951d657185f715c127561a089d4a8e70cf41a48347135551c60f18382a8df146428d85051a8951b640b86c49213252c19e8908a8d7146428d8c5283630ae40d8528b83be4a2a8a7c1cb229d48461319210a31703a48c5470980c21c22a14c18728514c1e2f19306a7f71a9c9fd53af81d24eba9d6c2b927594536131914ca7430ae49d0531381de4c4a9a0c53326814a562329294a35f0b0c8d750f584c243d23a6c0e30e99202615b8808a8d303f48ac51d788f6475aa06c10b28191bae02186ea9d570fc4755533b88ca4cea99bc2cd266d4cfe0ea933ea51f073494751f182fe47c214bc2bf052d208e0758822903f118440f4811858220428d9c27f2365106622d8418a85f067ca19541d83b650baa07c1db28394f2e020940ea3cb07748f250b18bc64c22407c05f101d1fe606f87f8913b0b4c88048918a624f2a0ddc1db0375219e16890b08fe70234048889d10ce1fcc4484433886610c42579467871e1362a32c5d70dc91fce82182210fe5518e04780912579518623c82d501b548e623a9238a587088415747f3a5861fcaa2fc36f0e0d51762f4821d26111c3e387800300224a72953d2a7047d516e0b993dc8ceb19d43625459a29601d2a2bc699066546ce02691b2900709f44015455870e0f3aa29c16724be06aaa28c0f70155513e23982d50c521972372d2a70dc9513610082570475512e23c81e10dbe162a9cbc205272d512602b813aa88f156c2b18aeaa88b264c4c7851f1345510e7908e5b02e2390aa20c6ad0d461aa470f543f9e4205f40c2c1851c654fd62fc85ed0c06383a8ebc3eb2105358e84591d71ac5422e31e863b1ab917be2f785eb0c0a2e4a2f7cb970bde358275dd08b1d753afe8458ebd0fee3afa845d3f5211535666ad8d591aad50f605d80b9047650ee391814ca8730fb42e9823f0e8e1d2c87487a1029a02e41e851a982ea043407091a8a86f0804161823aa53703c494d543583b64b4a856c69f215a1b4a52bc38d216d27d64fa89e5067a295a20cc389087210620f2c0b701620792883c20f220d5046161831522bd403e807825f282150ce07c8088a863061c07280728757011c1fa85b9075546a60e291a9251d50be23885550b1550b62d884270c5950aea15942d14ea087c541542d8436087454e542b94b229a41108a5aa853071c8db465b840e094232cc65901b2196a983c5a5261218f4983542780aa029a798ce4302f23cc2a12c04f22a5508e01183dca74b175c9d253ed84024fb2a10c599283f15342c3541d8aaa44aaa0dc1c501d61e6aa0cc8ed079223e2a0bc44721724bc41df5083a1060fdc1fe908ca107420c2019084a82b07349ee5413858a0af482e541184b2406aa07c0e10141))) (q (q (ReplayFast.packedGroup 6 0x1641df563b82024662b1cc53d09a94b1632892c4ac6f0b3c999563586e60dc406d56338a7a15bc0fc85a108d615d40b481a90de601fc06d83712c630bc41c14825904a4dd25b1d63106920d2c5b1563193b20d1c4d9465f81aa035c32f562f812a026c22a562d812e026c2ab5279a5f649e4227562b82ba57942805629ab9e3afa89dc0970136032489d562782a20ccab12c2d90cf9588e3488693024158861da85c4aa5b0ee4ab54c5998b254b2b0fc5ad07661712b0ecf0b0aad586e2ad8563126906c607181b0ac3317342e385ad077d585e196827d0b8e585634b868f066124a628b852b125156c634f95b09b6316ac97b8db0abeb01fc14655f3895e12cc89554aba9560a7aa6bc5af29ad55d635e95749bbf51046ef53638b524d8aaf1c64f2c0e1a028a3c295055941465af852516cd407e02b822aa03b451c0935017876612c426c4db1abc657d26c1cd831b6215846b84d838abe158c6c150159dfe407415390149e17026caf94f07895234e2780cf0120a23c2c154901e9e033c0415282ab1e0d3c0678082a7202d584eae79380ac2311ac2c6560f886216b497b4ca79886328c6538be72c1b16a414a8620ac170b241505381896a4e02b04d4ad0861581e16482cf0c5d5816164829cac070a541aa5579818655e2b00d5d32ba157fe0eb8162abaf16ac2e395d700b617125c7cba50a36147c6a785f3171d57f610482a2ab031a5c1059580abf70cfc1a28c2e9e633cc40c181711cb557e60d4815903ba0de2958c02f256157ce1c78034a96757cca5955f7868e2e2aafad2cd0b565764a6bc0210066535aaf9c34706922712af8cc4117c90e6e1cd842eabdf13649b484db0d221a6425990a70a7a081caf6c333065e07740b155a78186569aad8d4412b6157ae0ac911f25ce57a616b824c9b37366c2ab55e785b6198aaf2c47521d5578e2d592cd0c660824aec49ad86a626b219ac33506595786aa18556aba31a0cae8867cabbf0e348735553854657649665551aaa65542aeec333194b046c34d4c4198820a5465255db89d613c48724ebf8d7a3afaaecc6330c9e0a72aebc5ab0c6646ec2e355cf860e573a8b4c05522d157560ef81a882a7054c0d055d3818a031c33155d188da127aae7c309006955ee235849ea8df0b641264d2ba8de27fc2948d2aa8df148c28d8a04a7f301849fc451d8a3a51bcabd8db0ab9b1af425c83090d35572e2559118ab932dac2f88b5eab8f056419655c58d320cbaae1d5690d89570628f8cf8ab7f120484e55bd86161a6a387c0630e1d56dea2595b6ab77044c08a869aab730c2419755b783be0cb28a7c205229d377e3508dde9b3f18ec2524bf998f2144c6284a23874e35a2283ca230a0e14842858d44883f114c955841f21c5286e28f852b1435273e6cf8bf90a56273a6cfc5130a2e272a6a0cd410a3e14245fc4d41980e144c5fb4d319a8234c42898d9e9447368c51185151a69141e50685071459270e19d89c2ab6b0cf46584de18d3e1a8c6f055b38bca17dc64f4c8998ca157464455b18d4e3772ad7c221043e2d62ad6c45b091556ae1c683d88c37169c30d55a9851a473414355a38bce3872993c63b264e4dd2885c4ab2215521e1d495a2a05318e4a434c1d983a08846544f139e2640a2272c6a909ca1b4aac7d58f0561525e2d382210602525aad3c0c70b1d56968a290b0ab470e9c6915529892e123c06d5503aa0654a46155503867a540aad0ccd5067a32028c0c66d2301567e63a8513189556761d784d889cb20bc27254b3a9662dc25f9cbf317cd447e35e911eab3703bc33582bb2301566636290af26c92d6e1108b5aa92f1b9c3e693649c03525c7008e088feb0c0435887f4ab2f1ea43ea5595a8ba2d825adcb5b17cd1d262d28748a8f751ecac9c5a70c39564611082af26ca563e3ae87d69b57157c2ac8daaab1b157c2ac8d28a30701ac8c1558b806612faac4c5e72611561e3ea87a90819561694183dcab07140423a858aab031714abfc05b045555f6063858caaf7149c69a557981ae127a896c40f225955de1728670aaeb12dc34d52c1881e4b02ab9c6c90d9e1ad42a2556f8d4e34fa3fec7d90ff953b6a7685569c0318e4700554388e210c2a7cd543264a52a26b6d4f91ad9369e0108033077d35be27c869a9adb35bc2b085591ad935be6b7855d1b4d2e965d285f10be62e2aab5c2290b99147628e946ea9df146c28f852314092e966978609174952462d782270b95147628e85211aa551ae1a38b8ea8870b941564deb867a2dea634c55f0ab637aa28ccc6918a6324428c8c6e98d331a4a3594ee98d3312c28f8c68a87f50fca21546f9476283428c8a229b3711c42c64d3b9a7651bca48956a9a77366c69d956e9b37366c6d885131a5534ee284851f1a7555c624c8452aadf354c2838dd0aadb0cf4489556b9b46143469a55698d3e1a943508ceeaacf0194034828caacb120c2428c44aac7143c62455618b5218e430e555f8c0617b4650555d86ba0e0aaadc2df070555662a484d2aaaf18ec8564c598ac2156462c555588f2435aaa9c5290a1e149450054c5895a5312aa8d5510a2e14ac69d5551940a144c512554f818e161aa5cd4b908a9422e04e908a93e70cf41a489f2aa9b0ed4aa5c38f08614f5631d93d493df0cf44f749f5869227d2aa4c69f0c7a17ac2524cd7867a) (ReplayFast.packedGroup 6 0x45caff51fb861a06044c4416582ce05940619256a3f317449d3874b0fd2183a112c5d3044a0f32896d2b7079a4156008801722d541061c7954294a73704529853d1c093ca633784190c352bfe16c824e92ff0b7c33b497382b206a24b6c45b091125ae02d823092b71a8432086d2873b1a542ab839d2a85214e238842e89cf19bc79485ba8817102c54d44c58c7a42c4794949e888b4c1c18a89508817102c53386d115920c0c2228b3105f21314599813d165a1b24341867d156a1a9c34786b508da18dc19d8361161e26649798ad9265e2bfc1e484a909ce2cac1138a81100e2cbcaf382a3052a4152403c5c52bb2111c6d844e78b4a25ac40385d8898b086419e8349156a2664429888f06061a7c17c903925ca1a0c31b846d098a0d741b586d52c76036c41480fd0eda0a3418783252c7913161c1963b0492256a222cac9060608644478a6710a619942228b33067a0d2455a899923f2139c5958227045213141ae896d049209f481c8383165a07d42f580db12e62c3c96786972b9e17141d88ad9093a2bb423c8481213125ce2f5912d215925b6599834913320cf455a888f10a60cb40a880350b5a587c2e28aff0762534a262c69f0daa20a43b6896d061e44c426281230a0644b457f92dd161d139e10c91f915b217dc34f86d3105220ac41687cf102e1bc42e086c507e619ba222cb2d0c7a1a9c09e86c90d9e2ad435a850306760d84587899928f24bcc414882b15fe2b643c087c10fba12a42f683c9233e48fc2ef87c309cd102e533840b166625cc5959041166217dc4bf82df05ee2a6c5408b31088a1ffc33891f98c7a2cb2222c2210f9e1d5c9e2936505620e84597809d088a2bb422b84a3084611524bfc9731656299c205904116620a1c59985f70d3e08d459685a512fd410654d840b1666223c429833d06922ad48208998a3a3522c326862ca2ff1934317512d8a262b624bfc63d0bb61f7c4bf504185f21a0c33e8287051e11b416c80fd01b640e60f78f9986da0e0a4b9ca6708162ccc34f86d1111e214c4b38b3112e64bd4a8f85c70b9a168c34b85ab0b5a2cb432c8a9b0bd640d419e830d156a3dcc02c8035021e0ccc198823506ba176c99c897d8fbe20b23f0d12d297d17869f186c48817102c59592f50d91102e59686a70b4a25f459882f90d06178436486cf051e11ec3f086b50a0601b456c87a9161e25ac1e4840a92fb2cb44be897f905a52724bec63d0bc616943e987df0de216ec9fd866f07be2b622f0cb2d05f2542433e86c9046a18dc35a85e115b20f2458749738c764afc597496d8c062b624b5c5e71659259e17c86830cfa171c23692e892bf12e4280495b865a0e0c86a828c92a351e48bf90b08ddf16a431d869f0dde4f524a5c05b1e1524c607791f8922701748e843ab88720eaa486c31924f91c6622e84df07c104a69ce81090e3e1c64094490581fa01940f091fa91f3026416880da91e311841c583ca842f0a8414e82170c59203e08b940e8e034f2c380880e914b03f42cc957a913716ac31748718c9619f2435c89b114a2544435833d10e12376325862e90e31e64438489ba76a254244ac53f219d21fe2af88528637254418d887f0f32237a43fc951063620fc1a1894a86371e64439887f06760c6a43fd3bd123d21d6073807690cb0cec48646e78676247a18dd3bd10bd034e0d48132819f034c47880cf06361632270c06900ce0cb218dc31b11ba23c442980d3019e1b9c2c3940b0d76138440a87ed0d2221fc2ab840f085221d444a889b2c1a219243fc56110fd1b9e35d88530a1e1b9a439c33d0692210a270c4e112251b9e19e890c8bab185c32e44e1a23a0cf4482431b92b61aec46f88dd10a623c4035806900ce0c6c27089311f311386478941911c90c6e47c88ed0a1e1a744af85d30d8a204c47c85d50d76237c34e887309c20c6c37348738dba1b6447c85d70d76237c034806710e5257e35d88df00d6019c36e8319062a3eca4adc8f112a3034c067858c92974ef447e49318dba249618b904092330f9484348dd91e2034c067858d0d1e0344035806900ce009c35986bb12b624c44be891f07921b6446e8925053a18bc4bf829520720c647d348f180d2019c03286b50d7a23c448c88fd123e0ce419d88cd10be14cc0d4894387020a3248cc6bd10d60cf44384913867a2462478c6b510a623c42af894a91e323c4429855f11d123c642986bd067a4eca429d3bd12da244c4a888f110a61af4ab64853a77a25b442988f10d3201a403383332ad922f609d81a690a723c49de896d117a25ac4b3891312a201ac03385010a06214ca548943102642aca4e89730af2156c4af4853922625449de896d0a660d2442948bdac9622f4034806505f20a32b26c81b0d89244e9de896d12260cf4478491380d2019c489832d1226137406980cf06de1632b25d64b2c9a04f44b6564d868e23c2b25c913067223c212ac5a5105220ac41687cf0fba1bc412a5649a80a172ab23c1e106f1541e10a829ea60f1a9c983531385764c4a404c319101153fea7f95068dd7038c37556458d6e42a2a1cc4df28714f4603093d0844b09c4112515d80be4572925c0412495590e18a9436a7430ae4389876727414ebe1fb803f00e94a760b993af07d643a44058015000a4a72b20c04d222958fe35185170d8958f609181a0877f)) (q (ReplayFast.packedGroup 6 0x1132773cf3d1e7e0fac71a4ee383b606e270cc1df02cd285e0c087c583c63c849e3473b819a1c269ae858e81470c941c1400b83c6013c05180c301fa03ec2d0852f0a7a021c005816502c60c24017838306520c94aee82870b8625aa380c2bb22724c4a32fc203054a4c72296c1090f89113601883c0825700cc01887088017078c05180fd0b4214f402780f109a214ec297923901f6164426083830a5a002c32f8681025605d49908c03088104ae7788ec51dd63bdc0c0866b1341002e260804f014603f407880fb03c6168491c852f0996134429e808704a614b41c1853b018e030c06280650b22113418883790ad21b7436f868100161c0414e8a170eaa386439d8041025606040f6412b8e6e1c6c095833b024d1c062c884c103fe448c8728e190e01285e2298a17083d38660ba8c0393460cf44c447c5838a05b4020901d03d51c060468e1900821f140e181e90e6e1c6c0c08126801702340f18383020e004c601912321ca002a226c08d0982013c05180fd01e203ec0f185a1247214bc26584d10a7a021c129852d0706019422681070026197c601870110ce0824005c00b1c32042c3e2d1fb1ee9002e005808d0f89300e05f9467006a155cad386dd06de1c2618591d48e03002c083808d009e021c12980fb01fa02fc03280330e021b74b2091230e121f160e28109021a3cec79f8f431e6a117c155959a8e03004c12980c701860314ad383790aae091c50b8433086e1c24380810d1e6e3cec7a18f391e820a9c87a4709802600140468e1902163de47bd87091eed197e07d80fd0cbd113605180fd01f6078c1c1844d0cbf1a0c921444d814603f407880fb03c6168429784cb09a2130402792390a7a021c129852d0f8a02341c180c700ca16443408c032212219c0ff82150dba113432f8e199e5e3cac7938f1f1e663c8c22e8f590386175c8b54c0384a616442608a17255615a4226808d0cbe3cbc7958f271e3e3c94799806308ba070c153959a8cbf060432f4a178c5e1a5c2d9812128cd1f160f1838308a6155cad3836f0e0b2acc2ae8aac8a5b078c1c180c3018a16440de81b90ad215540178031020e0de4229829d07820c4492695d30d0214b422687048883071422047058e0a060439dcf2f1e5a3c9c7928f33087a19ac1538c028e0b197c7978f2d1e4a285c799465fa496263c4d08995134a423c4ce452d889a3bc47628eef1dd63ba477b866b03021864527444d838a05d4220d1f3028d028e0f194250146154ca1a8ff68147078ca12816b0cbe14f42d0859109823b9c26e92dd0322113405181c303d61cdc3e284411de614b43618ef48883078ca12816b0b22028c0e181eb0e761d9c39a87030e561cdc3e2853d0b423b9c2b290b925ba06442b884dd0cbe1bcc2608441086e028400281b30e0a14b42a78fc48e0b153c7e286c31f8d11060b5825308d60194250866505f20e0c99187050a5a11045498883067a24141b58aac8e0b3ec43758fa8888314b43618fab0dd611047d746eb856a0bb2051c1e3284a14f42d08ee725ba06442b8816b0cbe1bcc129846b00ca164405184a10cca0be41c18f7b26463de415a82ed0eca1ce40f640a383c6509429e8ee725ba06440b5865f0b421134771856521723e043798f830ae21374235804f00ca16442608437092a0ed40518f7504fe43244b58f851eee0e0c7bd802b0412436c7bc92291f0e186470c40a380ca028c38287c50a5a1b0c7c2444d889a4a6a051c6eb00863dec05191e705523de2773c1e3284a05ac32f853d0b421bcc23580650b223d5c14082f905e20a0c78284a122d20c4421b84471eaa21a40c88fd501b607040f587350e063bb47738f7d062a3e3a773c3151dcd3bb67768f951efb010c0504f578de601941c18f5703c23f447ea836b096605a40d24f0583c650940b5865f0a7a1684379846b00ca164417c8f05094207ac22381c703863d540c88fd51ef93d5e379846b00ca0e0c0f08fd11faa241425781a526a60dbc2c74f058e6e46340f194250a7a1684379825308d6013c03282f9050612848b48437075e111c85b8f051eaa06440978fd5065a21a47ab803503fe08fc11d85d305863eca7abcf97286e3eda7aac53d0b4211ac0d28fa509aa077c2c786950236479c31981692532517a782c7350e061cdc3bc816b069a3c148c78f9f202206441868f569e0b3e74782819127963d5232fc1e3284a04fc29e85a10de63fdc09781c504a611ac032859103d61cdc39a873322c6463432f9155029a051c26e800d00263f541c1828105f20bc419684a1241221a41d784472c6642dc8638fcf00be085c7cd9413058a0b0c26f907e9f9f3f3c26f8fd29f3708ec3e58f9b1f9d3f5626781e125a63f460f0846b1fa2111c7ea4fd183c211ac7e88fd58aae163cb1a86df28be21a27e8c46b0942026c86d92e48cbf509409f853d0b421bcc7fb812f099e11ac03283110cbe0e0c0f08869286a58cc48290db05660b5c7e8844725ca12827e8c05f0aae163c26e8149021a3f4495a83191fa93f4618c8fd09f3711842328fe28cbf0c443d6813f0de611ac032828105f20bc42508437075e111c4349633120a036c7cd8571216e24941c584610836185cb05865f06320c5c81b86192089249618c89249fef14f40d24f5fa04a3fdc8fd8f5ea5eb485c00f919aa5d3083c168824aa4fb) (q (ReplayFast.packedGroup 6 0x12b474ac6bd02b21402745d265221d39fe9bf851f2a4939a69b4852f1cc701642694e6186c20c141aa4e5b85f6093272bc5e30c7a1a9c2524e51892a113a723c3151c69142e6ee8a4b0a1636e271ac2c304812f16120917328a9226634895c490f3174c89648358122023c7eb47c588ca51923bfc5030d861b3c5ce476b88f2197239ac2d5053d1c6e23483da8ce719cc13b827104ca4032339c67304ae09a481f4673a04209748084605874a16ea2fcc1df1c32163c1b587068bef174c2eb8f728a5b22a445588a12a922262096c0fd216e00b401180db010a0dacb18412b825a04aa0f4c21b043a3262096c12d03d22f1c2f58bc483d317942fb8bcc825b17cc2ff86051c1904ae0958b97179217e45ea412b825635a43008e128257181c2f740e181c24f2c92d81ec81a700f4792401984f201ea005c03d00e90006070800b003213440958001013f05d40c3818b1cb500060f180e100160064095859103da1cdc39a870303d214b433984d10b4211ac39986f9286a04b438d805902461f140008253035226344c38989060638d418792290ed6267c3bf8295257a495443c40018f8a078c070800b003204ac2c881ed0e6e1cd438181e90a5a19cc26885a108d61ccc37c9435025a1c6c41a82b301a638d404f80390002070c7304e35813a3c0471a8e7b07de406a71ac2a727d60fbc80940d389a201640f192b101a520d63e281e301c2002c00c812b0b2207b439b87350e0607a4296867309a2168423587330df250d4096871b099e155c04e838300b207840d48997026620e441a898700624ac4a94901513220f0420a924d133d21e674a8e9107da3a5a3e2c1e301c2002c00c812b0b2207b439b87350e0607a4296867309a2168423587330df250d4096871b00b21f12000c08d000200e43e58e7d08c239fa3e2c1a9070604cc39ec02f22111cee01781328e3713442d0810308d6048c1d0871b09420ed40d4898d134226244cd8303061e17e49f8471b85f206a436786e3934610f639e8984825b010c04f80a1086e04b408184a105f206a44c2821b131104b6021809f241a023438d812d087a398c74d8e9910ce04341c586e31d0904b61548219013a04b44338f0107de413a38dcfb11ca20fbc7d6467383c6006426890c50b41190e08681488a5b038409581e30032134400581a9131d07a60f1801909a2168402c809b088e42e41c78eef0ad615a40f48835078211ac099802f037e0e0c884889b21b6126c91741bf8b5606fa209d5bb026507a60f1801909a20384095800b035104b60218ef700e6471c80783ef207904ae0f1801909a21684267805901c2002c2c88067021e077c09681ed0e6e1cd48ba86f90e0604ac04d844721720e3c7858eef0aca16cc92f95cf0d360ca41c181bfac0e47f2095c1df099e04ac9698556825713442d081df021e019c23d84cf00b2048c0df838305be04cc0f4812b0c6e0b3c8fe888d10de21e445083030ce61ffc3b6830f0aba3df2095c38303d2040c0ef924500ce11ac29684dd09fe05649a9812b23fa478c01a82f121ca128421b83b5014250ac01c84128a5b514c383858e83d3077c033846b221a19e4434870702b2163a0dfc4d10b42077c087924500ce11ac2678059013a0dec0998f2d1e6606fc0f4836b05b60b5c92f812b09ba00d4872852d007201cc8078ef7013e0fbc780452d887a104e2098e7e887b010c90693e9013d104e73b8e83267a39f20f4c1df00ce168423580db03d215bcafc41e9a8a60dbcad341bf817e21a40ac873a825b062c0f185a1021e077c0b581630aca42e42b784dd24da1af492280e1011a06fc0c381e30b4211ac2c88eb31d72018c1c584611cd2070c09681e90c2e1cdc39991750f960f4c15986430cc63b02096c591038607a439987cb056604b474a8411842a0a72096c729057a3a948f28e8a803300640c080e10016006402084c10b2214b409681e31de607b439b87350e361c0c093940d0142041c2088599237a3964723843d281e395a208c5a11e4e3cdc723412d8982164407080190a5a01040f1800b1de64da40bf81ed0e6e1be438d8ef700e650340968347134614ec2d091171e4e295c70c8f228033078c070800b1de64da400c85a10a76104420981e30b4248e401c8e35030e1f1271ac1c3038a3b9c93e8eed1e5d1f168db89a30e7b0d1c4c4441381c2002c9b481e31de600642d08411247238f472083e91c8910460f185a10b22263c0c38e410f8a48e471e845d01c249f48de8e35020e070c0f487350e7a1cac3dd81b3090e153421b843d1c7e0a4e23887548033038400581e31de600641498187131d0a4e2cc8f371c8638cc0bb898e803300642cc8f2680334da452b81e301c2002c779808d0b223cd40e181e90e6e1cd439987031e7238f401c80a1013e10dc02e81c30b3211ac79b84d525e23d9c795839b031204347b189970826104400c87cb03fe0a4c159829d1eb93ce6070800b0b323ce472183ed1c893ce61f783f11edd3cde9b4859903be135425981629e6b295c71a8f3d07e23d02799c21522113cb60f0832909fe514a173d1c305cd3c9e0dd84d49e4b09ac0394f239c8e3e0c1f78f7e9e3f1ce40f5473b83be0dbc1b5873b24dd3c161ae94709def00e403a4ef58186035c2504ef38a7a06aa778c11b02d13bbe233954a9ddb0fac795444d803e) (ReplayFast.packedGroup 6 0x4ab496b85848093049c02280491d5602a484383e51d7902a61f583df1d590126341867b024e0114367864d01a2251407d86c90d6a01249b5933f22a6437c86d810b0332076c88180a90251012634180fb237219ec00e80492666437c86d81df03b604a6094853907be3efc83a8f151ffa46a47ee45399fca41ec7e4900723523c6a094c3e307d241cc7de8ffb1fb646a47884127a61e4c3427d86c6808b19ec32691b90d062514022908d024e3aec75a908301d204a40b585410a7e14e4492858d2092077c0f081db1f8641e47f082c3242104a602280d10cf619348dc8683024e3aec75a9083026a4ccc800908d0fee18dc4a2812901b60bec39789250d92412435a818704c6211a397c53b0a621632396c4292b4d04d600e802d1f023ebc1e14129808a049c75a90830186077c0f081d503b63f0c7f0900120f246a4a138f18824f0114846867b0c9a1a0c4a280fb024e0be40444127a1924afc09390850d921b3c35a810b0a8216340ed858a824f05ac81783f3008e42440cc85410a7206747e1858d0d923da40f086b7061a41e40948317074e30aa022c67b0c9a46e434180d1128a24bc999804501f6036c86d81df03b6049c396858b22064a6c09a458ba1924afc36486cf0d2214fc96b83bc826b162c09a83f520e23c3c7dd91a91ff104d67ff813520ed1cb608586ce824f03ec86491530096013c90f858b024e3ffc1fa8ff88b173f7c1fa8fd8824f3d7c09383f5026b3f048d48f16824f3c3c8d48fba8217150429c8584808b034433d864d23721a0c4979333128a199475d81271d6239bc1fa80ed1d52011408585910a6a14ecad3858f124a436c0e081df03b63a1c7508c3d1caa3994161808f026a46a47174135a34e01540548eaf086e56b2085c0ed0b161614a2581df03b613742988ea11caa3994492810d1d0e04d418e845b273e3abc38f86290e56499c7484045928a1a0c33d91b90c9a03449998e6f0a9a1c5c0858e872686249473e84c10a6213442c68e3d0382077c0ed80451caa3994086816d0e5a06ca38bc67b0d06034429d856b21be03d438b872988524e3c0bf471788a60ef497f92be8217251433d864d0216076c9dd410b8c2e3994a768429271e18a4748820502fe14c4268858d1c7a0784085872f1d4105fe97b83bc826b162c2c2944b03be076c26e8ea11caa2064732412781a219ec32691b90d0624bc99984031ffe420c4a28617026a2584260853109a2132c2c685851eca077c0f081db02fe00ec7e090770aae3f7c084862920ae049c394871692c3034433d864d23721a0c49793331ffe2494823826712c20ef421b89b3205a27141e1803313692716072805900aa3d9478b817f27ee4f2a4dac3c307260e3caec49b380b60f0c019896a92c31a0c8dc867b124a411c068864d26663ffc0728945257e016c4b089b305f6036c0c381df1f82436c0e093dd20ed26ce11592be92c34afc1138da72bb6575c2148584826b034433d864d23721a0c497933308063ffc841853b026a411c492d343257e04f4128802100660f0a09ac5410a6a100c1338134908f26f44d989b5138a20be35384a90da620bc88c413581ca46e44a281870d921adc70c96471f82505483b40d1928a0194033806900d603449de853512c2211c75d853b0a8204f409a859b2c8e4a7c9dc8843124a3f0c72a84031f81211e9de88471f5b14ec367484792c21a0c9de86cf0a82211c09a8e8b87024a7a4b0d3bd12a716643674945a19e4d443258e8b0cf616649de492f925e3ecc4a2893712c125164418fb68513094414448838aba220a49fc1f9070524be7d6892f125617c44bb451b927e142428d8952927f24fc28789449f6f22349ae89611f65221e9ae88870a12146c4448565111d3ece4508fad0c0621f24b0c8870ac6157c4419367111d23164628f81118124de1da962e926b258449b8559126925862ae856112c1197e077865e92830e043414933ac3625042ae8932925f3eb42fe85e5125d3d3e15482a71e9d3eb67d688a89f630fc48414faf819a03249ae853b0a62161a7d6c13d10d138b6133827904e64032715ce2b1f5a38a41528e2c9f5b0a9c1548e7a9f573b2c2dc8ed49d1f04f44bc4e79895a14bc28048b989a20f0a456c8c5115a0a5445c4e2b9c5639e41558e8e9f53033489d4f9f806600c41854ac9876a501496a4ac79592157c5634f9d806212ec7cdcee30aad3e56a92937c9cff17f473f4f8f9612157c5994f878abe2c027c2c45708a60e84207934e9f0715845644f818132026c9264f7f863211027bec473245d1fe68d887f89ef708d41424f7988ee464a7bbd0af21613dd6ad98c950bd6325a7b9c34713693d8e1a3948e9ebb155486b4f59868e26ba7abc34713753d5628f852313ad3d0e8a285ba9e83102c59a4f3589363cd279fcb09024a2a9279ec6530cf93cee179824905193ce674e867a9e6f147c5c64f3583ee1682380c0ef0e013cb61818f27852a0d62792ce9d28bd3a2e325867b1d1619f2791c4ef07a93bde25784d51ddb50d42ab4ee7804248d2760c051015927be4f789dc9d730ed42694eb3ac5200d274ec4792c6d32762f6902884b3096474e8e8084b3327412f825920413276808826b207d30f602e8eb297c32f8461e829519393ace02f80631ca93a96069826b05cd3a6e81c836f0e0e0e0c0fa92c49d33))))) (q (q (q (ReplayFast.packedGroup 6 0x450c23c8ea11d223b42750c0651d393a5e1bf8ed29d2703bc336848c8e331ecc77084790f663b8449780f900ca1c643cf91431d23075406d82b305aa0b647678ecd040a174c130823c8e330e1c07c8e8d08ba1c641f083cd1d8a13742e981d1032a4e2416c8ecc9d1b0fac1f383df1c4e3a2676e90d31da93a1e31491069d0b173c76a8fab07c64c6c307d4f70c1d39f614090f1010939de0aa83309ce705d48aa4e6f8712139476a4e6b81224fca4e2ce71058a175c232804d01fa3b7c44b89c507c60fb48a98ed51dba434c0cc8ec91d8a03ac0e2831922bd271676f8669009a39c42eb8465138a03ac76490d11dba1b0c30987e30f2e454473549c59dbe19a41628e711cde2712738c2611dbd39be2eb846522ea4634735c3cd002e4e92733c0ef058a097c1f587c49ccb111c7774e5580ca03f4729d0db1c9324bc76f4e2f88c2117476c8edb01362412716c4471da935366a68ecf22de1d2c3c886470c2e186476c855521f1353623a81e100ca4c8c07c8ec9038a154c7624d2b8c3234a697d8ed893cf07fc1028ecf05a60a7a44ec66904c224bc15b924f08be3b6c44e8007040a3b3c16989051c4e48cc03b489d8cd2174413082b713ce08f2150c6690ba2098415b889d0122003c767823d05a61d2c15087910c2e191a44ec2b722d64fb41028ecb113a3b3a65bc4fd07a932ce001800f1ca520264048ec499633b140bd91dc901f0df476981cb039a3b1c4078ec498573b4c1be8ec897ef1ecc76f4a0384d63b2a3d9c2770b9e0fa433580ef08ba1ecc1e6917514051ece33580ef07d211743d98a038f6e280a3d9c3871daa005c004866b057603bc5fb82eb0b9e0fa422e86f9231a1f9403b823d0c1e389c76685b7009e30ac76582a51d9e441c30b92950f561ecc5014c2b84fe08ba5fbc3e9057611743b1875f0ed245d43d587bb26364a5449883850716185c21b95431db1287676882bb0cd6094c07783eb1dbe48ac50bc79f0dfa4c6c0048076940724c42b0848c93cf46344e2c76305d926d60ee89b502ce0584279801f1dba0f9c1f78edb2176389a4dac9b31c4e066476e83ed1dbd26ce1f88ede92db432412b8eca92c313f485b4953925e199c3348edb1da20b3440649458bae0e1c23283d2924f4b4c26a492581b64b1423586808a3b0bec34180fd051d13ee28e84f79a5653bc29585251439110e27b84fb2245093e221824e908f211c73981791f15211e0c68e488fef1fdc15482a51dd51fde77282a71f25110e32d828e887f573c973443988723dac21f8eda8873110c21c8ed88f7b03a491185388f6b05cc0a6472f838a137c0a6472988ba16541f3848c8e2f008c87546c7887214e430c87b50f5a106a2c5c059027514e621c896c89cb013c04244c9933a2c0c0928a9e808b011436442598abe298a0b6cfa901b5049e08e81b8809309640b68e2d024e09640b68e2d1cf50116022894512a601220b6c25904da09cc12d8e84824f098473b410bac0e0346327867c80931ad4348846b21c21634abc81db25ad011636780450cf6193431b868323720344281804924d605b429a853b0a82132409384e5027a1b4c415810b141227fc50389e7095216943fa89d689cb349c2b1855b1a32440c69c410b8da620ac3e088290f9e13944938d2f1a5a32cc8858d290ad6036c17d810a89cb12a427281450ac6156c6589103196d13264a28d370ac6156c69291031a9905b60248045128a393c2c29103026b2b642b08ad0824f1aa4ab7410b97ee51745c540498cf619344a2804903b64eec02481db026a19ec32689450a6a1c5c2c740498092034433d864d23721a0c09a93330742011431b89450216049c29a853b124a1c5c2c781df03c205b44ff855b140505b64a2816d1a6e156c6a6416d8a0605b436481290d3a048c36988290f7a156c78384c882db349c69484ab09ca05141968cb2824f049c87086c8824f042c02480d10cf619348dc8683026a4ccc022894529da1ca4268872f03be1b2435b812713ae04a67908a172785049e09389e7068a0be45ba412786760ce417c89ae821719ec4a2810b0a7e1ca4a764049826a1a0c0688945024d011634180d1128a1b3c0248135008a049e07d804f21be454c0ed858b02150116068867b0c9a46e43418127008a1b3c02481352666251409486c707e20fa4738853903c2076c7518e670fee211c29d853f09a21614720854d02da47041e4899c908f19ec093804502521b1c1f483f10a72076c73381e11d46034432691b90d061b3c0248135266639c44928e890ba60b0c132817524911fde26e8531124a3a242e982c3063a4e7c392872722861e849cb82431d26005c31483d308c23ada29cce4f237219ec32686cf009204d406880db128a14e2094c7f7024e011409483f107d23962094c7f7024e011409483eb1cb91fde33d86cf009204d432691b901a225140ef84f30a72036a363c0d10cf61a0c09380450d9e012409a812907d61b1c75382fd21b51b1e18b80d10cf619348dc8683024e01143678049026a4ccc09483eb1cea0714076845d0d921adc0ba910d03b639ac047810d22ba0afc1618e97214a3a32094cebd0cf61b3c02481350c9a03444a286c90d221ad409480c30a73569c38b858c825319ec32691b90d064ccc803818701ca437c86d81df03b641ec7e48fe50a720c5c08684410b22) (ReplayFast.packedGroup 6 0x3f3c06d8ed70a1611b476d8047808e08bc744450b925e019428592a31db53f4616b81d300ca0074026804f1d963b547e8825305023b4476f8fcf1dae0e1c0238edb2c763b843348e849fa30b5c010824c9f9f019407c81d3125e0b5c23a80da9f8f199c9444fc587fa3eee875838d1da93ede26f817d02993ece23b80f900ca026416a93309f5f24bc2e985d11dae47fc7704f939d8a485c0ca92569f1703ac764825d01de3b6c05880dd00ca45bc120823d1d9e080404c8ecb062a0c647698ec526f648742348ee1138a3b5a7b5c35303693d960e6805f063a3d948bb9189231a004c1214f65801a003c9e0472385660b2c1668ecd1da6081418e82430e464e7a7afc1c5038e3b141928ed28f6b0464652400b81f6389c01e80ff1d92040c76d80dd018a07140b98f5f1d9a002c22d845d1eca3b6476b824d04a20f54129831109ba01cc8a587b48017037407d8e2701fe3b247af8ecd02e6071401e8091018e03140058ed71ed609341288253062201cc41386f5057e1c74769814d063e0c9c26e9584801703fc76480fb1c4e05cc0e2809100ba040c76d80dd018e030c1f5929d0016137437a86ff0df21f2c3dd8ea105823b4c77092430dbe19948f0858c9ed700cc06390ea9ecb116c22e8ed91dae110c1ea4f5f838a0af48a64f2182d605cc78bc1611d89052e083802f027e025c26e82d700d20934128825306223c5c7678f2102961c943b390db248603743328e5b0dd63b42790cec502fa05d40bc8edd1d921e547134f1783b20c7c16b820f053e189c9c08ebf22553c5638e90a506220c94762817902993c468a68ecc9e1f1d1c874831902993c1e03280fb01b539ce18883251ce63b12777c3eb07de3b6c2cc8edc9dd7023c757441982063b6c06e80c701863b5499493af07ee1bd437f87930f761064243854d0b22161a75bc3f104f60f348fa807a9d5f06e47634ea38c520a7a750c091057e45da3c5c15500ce05ac18884590642389c3c58edd1d5e3a8476b846108ca3a8c76c8ee11d9a026c16c80da9d43056422c83da8f17056475b83211c4e11640ac815500ce1c6c76b846108ca3b6477085990f16026c2c685871d9a1aec2a8832305b21a6c06d938f0c4a12643b5432183320c823c5c06d017202ec22c847b02b205440aa816b06223a847698eeb1d9206ac2cc858d0da20da43c586f9231a43b2775c0671d2246b47518edc9dcb0adc15e8ed123d63b3a756c46d0dbe16642c64ea182b20554033845908c2119476c8ee101361b7c86d858d0b323aba190c159032a3ab476d8ea11da60c841948ee51dae119471782db1dc13b9694190b69d5b05647564eaf82b23abc0d580fd1d6f3ab476d4eafa35a3ab622e845b1dae3a9e1ea8ed89d433a8407e81aa9d433a840d54ea3816602ec22c83ef08c2119476c8ee10136036c16a82cf1d9e3b44102825f0476452403d4ea182b205440aa8067062211640968ed708c2119476c8ee10136036c16c82d5059e3b347678ed104ba1d14a078ec69d23065c8de4e87a3aa4c7a3f3c06901a601cc7658037040e00fc01a91d51da91e768de8edc8f2b067c07c92128efb07040e281c31d8a3b1c0cc84f3022e058a397cedd033246f238cc3251d99183e0ef81628a73066476e43e18ba63b7a1e5c03d25510eae98a8225818e00cc22183dc802b081c13f824c802309a41128ecd02fa005400880b1016e02ec15a82bb029a3b3c77090e90df6034c71383ab1db60f9c4788e871db10056034879d0f4243a437f939f0e5e052c0a68ec71d92001405781cd012e01cc7698e2705ae03e448290db1dbe142c76d4011844a3b340be80111c4e039c1f780d30dea1c740a5814d002a02e41e5401182fa0f8422e83e701de0f2c00891651d9208bc76f43e180d205f476d83ab01721194230814d1dc23b6439282d9013638bc3c787670efa4a8c7698ec906d2208c1a7918f0d3e12921d5c50307c23b540278edf07da23c41e58ed9070a505a112c17d056e0c641128201289a3b84a1e87470e96454487487a10dea4e7c397814b029a3b1c7648015000a02bc0e68097079601cc7698e8d1c4e0b6c4828eda844b0aec2328e710bae0c6412087470e9643a43d093ef0295011e1c38e8d08ba24bc28580470b723b44077866d044a174c76682d90c1e11cc76c85390f2a0eaa307c0f900ca4cc2305c0e900ed089630783cc808f142c1178edd21a63b541c3819f01f23a3422e90fd1d963eac02382251d9a0a04040802128dd142e1178edd21a63b541c3819f1dc21ecc3338ed121fa1f9c765422f80ca142c76a83870e3208bc768804d1d96182c77086670fcf09c4742460b925e3a72285c92f01f20194027822f0022005c1c58ed90a163a44239860b0ba63b3416c93308c1703e4746806508ba0f4426e84df1d8a07440ca919b24fa4e2474e90db04a63b1c16c8ed11da6072c76680ef2755142e02785031d1a117477085cf0d86182c1e884dd09be3b140e881951c32058c88b811b09aa142a305c7b31da2199c2e7822f002a03e43ce879f21d21f9c944825304ca09c4040919b1d9a3b2c0b58ec51006137c188814a845f3a347508ee10b9e4c6c333879f0fce4a24361825304ca09c43058ecd1d9616dc1174ea181f23a3422e8e91079a0f2c2e984dd09be3b3476282d903a2065423c93889d2324bc07c80650f3e)) (q (ReplayFast.packedGroup 6 0x1e460f1880307051e260f08ed28eff489c76a474f80d624bc06d932305660b5c1668ecf1d9a3b441028faf047a1d2c3c88d2b249d1c9e0428e268d9b083c76782071d961374019802b004e550476b84df1dba11e486d86df03c2002c99f8ead0209192615a800b1da118360ee8168879724bc3068ed30c923b3c05d80b10566040c8f1880d08da119c76b8ee11db2173c1c586cd1c4e1c9c974880304a60f2c7654727864a3b140bc8eb68d9b083c2dc460d85720b1c3064649856a0b04306ced11dc2040c23691e28b730a042c9c2cb049912361378eca8913117401e84030c161bfc3dd80e908f23b84333848d0ac21222285c8671d9d0fe63338ede85d33b541c38e84852f0a045fb8ed0833f0fa4749414d852e067c76980471d9205d40e2806501fa0ba476683ad0e8e1d2c8748791029a051c26e932103b639542cc846b219616347708ee50cca1b4432443ad84020f8411f42e985ae3b7c4978904852f09c476f419f833e3b6c117c063008e3b240e2817508ba03b41178ecd062e0ba41d691630e6e0a5a1d6c0471d9207140318147001a4c8405e809703b60ae41638ed11dc203ec90242e9808e3b240768175038a1ce414bc59303d508be18b820104ae0b0c11d8747231a43a48bb800d028d067e18b80471d9205d40e2819f1d9a080412b82c3047646bc3a38ec721d21e340a6836909ba1b440ed85992c21067e023835d033e3b5410186f2833f03f41ae813f033e58541d0804706ba086476f85c904e20f8c2dc8b9104070a041c1419f808e39f41c140479dbe03bc2858ed3033e3b5c101822f04fe3b2c0238edb052e0eb476a8fab07c60ba476e90d1003e173490b8cbb062e3b12174c0ef045e09fc765819f1dae0a5c1018edf008e3b6c2858ed3125e03e40328f93062e0ba21d6c0ef045e0a04768827f1d96067c76b850b1da6434c3d58edd032a3b1418b801189be004214bc19f1dae080c76f80ef045e09fc76580471db624bc0328249254508be76f819f1dae080ca178edd07da03bc2858ed3045e4bd4762831716e908be76f8203285e3b74361819f1dae08bc76d80ef125e019418882971d960ba4762919b06560084366946f179e173c77042e989be004476882cb25450a5e188819f1dae3b7ca178edd045e3b6c3798ed5070e0fb4077850b1da60134103919b1d8a07347db87270f424c6ca378ee0833f067c101c2531dbe03e413892591d95067e0778edf125e03e40cf81d1032a1eac76a82031da20a0416591e3285e20342378edd08a210e43bf420381f23b7c49780ef033e0fe4770866908ea0eb4077827f1d96142c76982b903a23b7c49780f900ca036c47c82491d9e4a5c15282031d8e0ba43a7829687f30b647bc43ad833e0654a19419f81de142c7698edf1d8a1e5423a8edd075a0c5c0cf43ad81de019407c81d51dbe24bc06d82d91dc2478c76882b30f2a3b742858ed30ef21d8c3ba871d0f1207540e6831702fa0da4989814d0da23b6c26e859d0b19067e0be918e81df3f3c0cf8edf125e01940778edb075a3b3c16a92a2875b3b3476f87c31dae174c0cf80ef1db6183476a83f9075a094c49780652546035416d82cf1da63b445e287e322de3b143a587a128aa13740b3927d06221d1476347e3863a47b43a587a109be5152077c19f1dbe24bc07c8065045e3b5c23b8fb31d9e4cc40cf83ad04a63b3476f82db059e3b4c76880ef0cda0c549d690f323d91f0e0cf8477075a3b7c49780f90f863b140ca9193239a0b3c14347c3833e03e43e19153004649ca3e1cecd033e3ecc7678477075a094c76f892f02d62f1476887c3059e3b1c0e78f068c1b067c76f860d1db608bc9108ed68c1b3b7c3618ecd0a061b3c8628ed70ba60fb46b0419f9dbe067c8698edd0c1a0ffc1f686139db618468628ed68c1b3b7c0cf90d31dba1eac3618ecd032a3b1418c83ad02d6013c77085d104a618347658201274e1d2c3f494390c26184476b86650cce16dc1c68edb078642dc9b490c28f57013c900460d833e434c76e8edf1d9a3b842e882c5075a094c1418ed10cd218320cfcedf1d9a3b842e882c5075a094c76a8fd1033e3b741fc8e8905063b44306c6c30c261f8c8a887ab1c8e08f47c58ed313ce185c44e419f9dc23f4476a8edf1d9a17441d68253033e3f4c7658fab1d124e9c1fa874b1db61fa42cf860d0d82500a7e9c19f23dd3f4676a8edf1d9a17441d682530cd23b441418ecb1f564e9c3a587e91f8e3f3e3ca8edc9f8f0fe43618610875b3b3407c83ad1dc202247e78ed11dbe1744162819f032a3b7476282650d860c64120874b0fd23f443798fc71db53f462e88ed507f218448648faa9f9f3b7c2e882c504c219a4a178edd2866065476286c3063209043a587e92512184c76d83f90de63b52744cecb1f5647e21d6cecd01f23a24768942f1dba0eb476b8fb31d9e02245e2c205056e3b7c130816b032a3b1418c823b0e8e1dec8c743ad9dbe0984a178edd056e08bc2e983ed1db61bcc76a83ad032a3b1426f831917890eb676f8261285e3b741178edb0de63b541c383ed0ba60adc07c8081265600dc7658fab04020eb2744c0f91d12067c0444e899d9a3f3c1bf8e889f9f3b7476f86cf06fe3b4c18a82650d862e12744c065065a466c00e8e9c8a1703e47e8808505ae074c07c806504a609fc7658edf125e) (q (ReplayFast.packedGroup 6 0x3b420abc31d287638d20a4c25b04c23b2c8648ed0816b450c9cb40838382052476680831db603a405a81cf1c4e011c76481df03c2076c7628ed31d8e4c84161831d011e055c8ae847d0881055e0ef8ec5039e389c0238ec904463b5c06b80c302d605dc8a98edd004648da077c4031dbd02d60418edb016a116c76c82231dae03bc7918edc81df052476680831db6078476981df1d8a0c740ea8ec903b64c84074859502ee110205ac78901063b6c074815701de389c75281491d9a020c76d80e9016a070416182231dae0c747b2915f09ba094c7db40b581063b6c07482231dae052476680d70126023c05a8ed91d8e0e540eb81d91d8a3b4c7b284dd07b903be0778ec901063b6c07481491d9a08dc0478003001a3b1c0eb81d91d8a3b4c0b99459251908de0418edb01d2055c0a48ecd03823b7c133870b05863b4c0ee81d91f9e3b14763807b0dea1c7492040ef81063b6c07481491d9a070407781d103a6389c76294991da503a607480ed0f85055e11b8e27008e3b241118ed702923b3406b80c321d60f6c97d802309ba3b648a9809302d6055c76293d10f1108de1118ed702923b340e080d7046e43ac97d838d1db23b54049803f04c6244a11bc1491d9a0b0c11c82371da63f3c7e889e6847f098c37242239d4a020c76d845d02923b3403081c103aa3b2407681e103b63b4c763932105860c74047917722ba46340b581731c4e052476680c3239a02247658253286d020e0a48ecd1dbe099439f82231da2073c71381491d9a020c76281dd1da6590c8648eca8107020c0e78e27008e1cfc1118ed11dbe052476680c3027e0c640d290fd1d96080411f8613075b008c8a940838e7e088c7688edf039e389c0a48ecd01ae030c8648ecb2c86080476981dd1d8a0c6411d823f075a0b143098ed71dc2008c1ed86790106128a39fc1cf1c4e011c764874721d21cfc76281751a551cfe76f81cf1c4e052476680d70186077476989ad1dba1cfc2e986131dae008c1ed815722a526b60a48ecd03ba3b4c0eb8ec7039e389c06180d50332454c3b080210fd30a74767473f8e8e1dec3a58edf039e389c0a48ecd0e7e480c0b58315231d1cfe0e78e2704463b4486487e919763b7a111c1cf1c4e011c76480eb1dbe052476682610382035c0618f7909461644111816b135a1cfc77a8ed303d61cdc3bc83151c8e17ac1a74ef582d616440238ec901d6052476681dd03b23b149908f7e8e7f05ac0238ec901d6070478f87468447030c7bc8ef502923b3415b8edf04c2073c71380d52406454c8e68fab0b9a008401180371d960804309823d0e861cfc11182a51d9e0a7c22a86291dc219a470646138ba6184a7bcc665135b052476681cf1c4e3b7c1308f79135a0b7c1434f79808e3b2407581491d9a0adc06191cd02d60bb43b191631a5707847c98ed2935b05247668edf04c2073c71380c30de6021492c8ed51f56008c2e68b9107c6184e85e8ed6839f3b7c0a48ecd04ce184c0728ec903a2073c0e98ec51d8e3b4c18e8f791a5646bc87480070df626b27e8d14b00f53f3e0e981dd1d9205cc762461382923b3413381491d9a07040ef81e103aa3b143098ed29d473a8c76c4613a8b63b220a4c61302923b2402381d11d12389a7c5c3fd07e218420a4c6130292078c7c58e27050205d476281dd07053e2e0c386138292184c76882811f153f1e06b80c30945039e07580e70f873b240238e268c27184c3b186f90f86389c02382df03c20e0a7d9c66509453e4e0ef81db1d8a4c849474ea583be3b12309cf8b0c2605247d9804704fe3b24765889d056a0a9490a4cbb9daa3eac7e347ab85761eaa3e1cedf02923ecc3e18ed104fa3b2c01e89ac8f87184c06a80e701a6196c7654613829232ec71387c304fa3b4476f80e71d4a1bd495080191daa100c1f886129d4b05243e1827d06221c746958f988f8732ec71383111f663b2c01e8edf135a1bd438e89e70f8526b6039807901d20ff41f88edb0c23184476a47c399763b2c76f8e27007a0c447d981c10e3a34ac76480e50f8650c476286fb02be055439c877b03d6463c1a78591135934ae0e881cf1d8a455476349e783a607740ec8ec913ce3b12285c0e705723a94152850a9977052402382811f312f161ed8ed6935b1b042a48edc8293077c0a48f928d9b05d47644149818600840428d2b1c4e3b140f181730292068c4d641499c4e3ecc0728173178a3b847c982071d9600f403986f50e3a32ec0e081d90d9a4c840a44bc59c4e05cc07281c11d0a2f147e78003000a00f48ae8ecb05760b04768932d1d9d3f3e0b98fb3178a03940e08fcf00e600349a24fcf9ef201747d981c101ca2f148e991371d8e0b1c0ec8ed29f173e2c76f4fb781ae030ca1180849f673ecc7d7427784ee3b427d9c2530186035498b4faf9dbe09ec7134f9381aa09327c5c1df03c2075476287c31d9126b63c48e27040e12341078ecf1f163b240e789ad1d8d3e2e1ae8edf03be1f0c7624f79830e3b240e88e8982f23b12742c46508c63b5c7918ed89cfb1bd438e928e9a5707547644cbb8f863b7a5e2c1e1062e3b4a3f1d3471d9d1f0e713827b1da60c5c71380e50f863b2c01e91d30fc5279e8e58ec68f23389c76982b901ca1e447658ea5054a22768528ece8fc7076c76347c383c64d0c1c147ab8cd20bb23cad0c51da9) (ReplayFast.packedGroup 6 0x1e2639e823f08fa579c7694765811e457c896831113691cfe18883788e7b11f436f8ed28e73185c20e954107163b5a38cc029047e11dc766870b8dd23b7a36dc6db06520de211fc4771d9a153c11f853988ea3b5a11fc46b1db611dc7668451047e3b3c29c864788f23b8229cc205003e4e942eb874b0f4214e41c584711db1153e7388ed104c625b4713423f88b211dc76681171d8e00442a781c31d9211e423a846b008e3b8476b8edb1c4e175c746823e8a9f116423b8ecd00c2045c763808f00221c4c3e384791dc2153c23784671dae3b6c3238617252a3b7a323c02f053d14e622c80c7079a1fec1f38e270a72454a2a7c1171d8e11dc7668479005e0a7c76c8ee108b2023c00880610e2a1ec48bb91750e261f1c30b847508d63b5c76d85d70716191c1e68481083511f623e84790a9d1ba6041826104ce3b447838e268a9f00a4012808301b61ba48ab847d0c26045c76381cb08ee3b3408d8119020e00c4017862b0a9e3b6438c829f21c63b3c2a68f6a8a9f00c423e86eb1dae184c08b8ec7011e00440e584771d9a018408c811b0052009404180db0c561c543d886e922ae041c017838b0e160a7c76783530a9e06d2385c0610106185c20e854d0e721a6c313870a8e731b6427f858e8e33018430b86290e17453c767462b81061bac76b845d1db618ac2308ed88c5718ac24c849b2a864e3c325869b09fe1632375c4fd2a811ba623e8613022e3b1c0e584771d9a01840478011017a1ba422e845b1dae32dc76c46e98062046408d847d022e3b1c0e5808f002211dc76680610c2602f401480250106116406d87651db647f407e8ed11c4e097c176866524e63b5c2308ed90c57197433086250db21a6a309c0250052020c06e80e901b611b476d447d804a00a404183cb1dc2045c76381cb08ee3b34030808f002211f43899177228645d430984dd09fa3b5c2eb83d3002e4582309c4771d9a018408b8ec7011e00440e5847d0e26450c01883d91dae175c18a9411289a39c41318ecb1da217de8648e2688fb046408b846508c63b5c76c90ff07a90d96389878f06c911de0128029010611dc1e5c0dd01d20f2c06d447788fa3b5c03181171d8e11dc1928ed30396046408d832b0d360c4404780110bee3b843098edb08ba1c4c3c7802f06ca3b3c31387348c27045c763847706220c94769847d1dae17dc77080250052020cb1d846d01b6040c05145f780c6072c0478011005e1194389878f06ca1fa214bc46504a60a5c71383eb0dd2173c76f447d88ee057401883d888a303a41e5c46b1db50af63b387aa802300bc15982bd00220942163c047050203f403f8ec91da23b6c0ba866d07d2282a160c083028e053c26e84df0b1a3b742cd86cc829b3b6c8d6810301fa3b247688e2702e60fc400c401186120c441608ee108fa3b5c2288617057a02ec05b80b10566041c018801f004a00a4017824d04a60b1c76882b505723b3c76986270c520c94193869b1db23b14853811f07163b1c1e58e27008e09fc7648ecb257e39cc008871f1dba1eb40a683c308364ca476d43cb82f2051c87486fb136601ea163c08326860a047658e271dbe09941e58eda858311f476b82bd017602c4159802f058e0aec7698ed105823b641c58251064a3b1412682811c4e3b7c0bc85cf1d6d0b0615e82b3005e094422882c11d9e18ac15d8ed1058e3b4c15e80b1056600bc1888309064a0c9c34d8ec5023e3b1c126934304a60a047658e27007a05e48e9447d857a02dc05882b3020e00bc23e8311061217dc76983251d8a184c77082c105763b3c768932d1d9609342dc82531c4e05e401e91db028d184e76280312a8212e40a581208bef0c242288031058e0afc7708ecf0c4e3afcaa0447d857a0acc23bc02f04a1114615e84511dc20b048838ece88a311e415e82b3004a00a4017808301b60a7c76782b51da2396c32e42bd9d9a0b0c76982bd0e7a3b3a220c2c51dc2020c2368ee487f3017c03087191d890fb676480dd1da201b40828173038a0c44041827507da051c87486fb00f63e2c76f43ed820e06e4990426584a6020c76f892f04ca0bdc8f1426588ee122476b425b88be0b1c8bb423984be21d211bc0e91d9a3b5c10093a50e961eec0238ec907f21ca2111c0e5031201d20ecc74b22a21e8437a83cd001201e20ebcedf09123b2a075c46b01fa03ac76e8599094601940418edf125e036c0eb82f51da1075e76f81d708d603f40758edd0b32128c16f867c83af019423580fd010624bc06d80eb1dba166425180471d921df40968ed705b20b549628ecd1d9e16340a485d322de13742798f0f1d8903ae07e846b025a3b5c0238ec900ca020c76f892f07da036c0eb8ed101d6076472a82d905aa3b4c7668ecf038e05242e9916f0e8e463439c876303d61bac2c88fb283b33b4476f80fd1dae3b8433481d90de64964765826d05d1076676f8ed71dc2173c768806501fa020c0ec88f904fe3b3c76582a517f5076676b8ee11da23b344e2828683af019423580fd01063b7c49780db1dae478c1678ecd0bee05241788b92825b3b7caf28395071a3b54096845108724c3c76d83f5008e3b2476e85950b423472096d5e5006211d402380650106075c76284fd025a05a20ebd5e5071a0e540eb80fd0046454c023813f0349075e22a88a4839f020c15982bb1e0e)))) (q (q (ReplayFast.packedGroup 6 0x44083879b02d6484c0bd407580e23b1c08b8ec50022041c0128029005e020c1e58075017a3b841e9847904a2036c1889189038a07347648ed30dbe052c0fd858c817b01d40a683cb07ae3b5c08b8ec50b72389c94e80bd1d91050e0bc807a817b16e471383d71dae0094014802f049a094c50e934303ae4cca03ac14d079601c476383d71dae045c7628011005e137426f8edd00ea050c05e8ee10b72389c0b98ec90b36121c76c8093052e093205ec1171d8a01d40a18145079601c4763811d07ae3b5c02f8011020e00bc1e9847904a202f487482c10dbe1aec1984075829a0f2c08b8ec50022041c01780751c4e011c76481c50b723b841e985f68b730f5c76b802f1dbe16e43d98ed080eb045c76284dd029a0f2c0088107005e01d42fb81c5039a30aa309c4790dbe4cfa243c4711eb901d61eb8ed707d601c476380310106024c0018ed900ea11c42aa842f0dfe161c21b87bb0b22121a2fbd15d062209420a6c3cb00e23b1c1eb8ed7022e3b1402f8011004a00a40418edb254611ac76480db038a03f471381730bee137426f8edd0b32161c2aa8ed901261f2c37a814d1dbd17de0388ec707ae3b5c08b8ec50022041c3cd870f01260f9476c8ed50aaa42e21e9c02f0122024c7518ece86cb05d43cd423f8c521cd20dad2b720aa0f4a038c23f1da600a42fb8ed1036a0094041836501b601c477087891d9a045c1eb8ed71d8a1b7c309845d1c5e46b47138ec90e7e2012309c0711dc208fc76986df0bee3b440da80830e7e17dc76880e70ec908fe2fb8ed10f123b3408b8ec5063a08fa2fbc0711dc21e2476681171d8a0724008802901060b3c30983651e0e4534713436580e2191a11fc1b501ce01c477087891d9a045c76281c9011e0f5c76b805f00220094014802f010608fc386871310320d943d6878f09ba3b3c23c829f01b6185c3148ed9071610742a695a70da20da211fc3d71dae045c76280250052020c22c845d01b63b6c07e91ad1c4e4ff476441b581ce01c477087891d9a045c0d696231d8a07241eb8ed7020e00c404180d905b60b547698ecf063a0d4c11f8365036a118422e854d1db23b6c21a86570b1e465c25c919080e31e2476681171d8a072404783d71dae00442eb84650bee1c8c76880e70c5601c4713831d0e7a3b4a391c5f701b20f5c76b87891d9a175c08b8ec50392041c04182c9059a3b3c769872306a60c7426e84df102201c476e874301d21cac76d9421036917de1e581171d8a1e24766831900e30f5c76b8465022e3b140e48011011e017c38a87a10e26450c3c48ecd0bae041c8ae915f048639c400b82011da20f3476580710bed0f2e012802901060f2a3c4c0250052020c3c480e901ce3b6c76882cb23f91e263c481171d8a1e3416882d71d9e3b4c18b83648f1b1e34770808f022e3b140e48011035a1e241eb8ed7020e00bc0418251049a0c4418482972312048476d84dd09be12f476e846b0b32161a3c6c08f022e3b140e4801100be06b43c480bd21d2588c1eb8ed7020e00bc16c825106220c2423c82c10dbe0cc23c4c3d71dae045c7628025005200bc041845908ca11747708edb05b258ec8fe825101b603f41f68e268ecb045c76281c9011e0044083915d0e4205d43e14365822e3b1404781c90022017c1b2474f88d23b6a39ec2cd05a63b4476780e704be39aa39cc2671dbd1cc676993231d9d1c9e08b8ec5004a00a4041926502063b4c8f1831d1d991c66332866b24863b821ebc47507ad1bae07380191dbd11de12f8239000e08ea1b3c2671966457a150c25107ba0c4426e939e847f1cc43c79284822f00c41508ee1022e1bac76b4117847e0a8477082cf1da20b64766825d05b63b4c16a8ecf240e08fc1508ee105b23b3403081171d8e0b6c76982d51d9e0d4c10282cf1da2039c23b80d9011e004408380310e8646348bc872b22ee0a6c0da84610c2e1c62150c7270e8608fc1508ed105963b341668ed305923b3c1b38ed7062a2042393c1171d8e08fc1508ed1059a3b4c1648ecf06a60b2c766820508ee03640088107006245e4395829b036a185c30c87198a9a10d476c42a185423b5c1b3c23f01b20f5a150c107022e3b1c11f82a11d9a0b5c76982d11d9e0d4c23b80e7011e004438c8e2700ba119405e9157036a15343c6827505be0d9c38086d11db642fc1c14719847e0a8476682d7008e556a150c23f018a007c150825304be1c9a315c0e70bae4fb47658bf7138a3b6a2fcc91308fb00fc7dd42a180620a8422f84651db6258476b42a181ce11dc1508ed308ee045c763808f047e0364018923d1dae175ca0842a181ce0a8476f4477847e036406281171d8e046c0088025005202bc05c81c303963b2476990db008e4cdc16b8ee11c4e3b44766825f08ee3b5c3e28e6707de0f947778edb1dba3b54abd84f3032e111c2ab85f888ef020c3a78ede847f00c411f8477247a3b5a23bc62b1dc21c640148025010608fc06d80dd08fa3b4c23b8ecd022e3b1c00885d708ca1ce476481c30ec91ce606e8047235a1b6e74687c51c4d18ae38c8029004a020c11f80db01ba11f476984771d9a018408b8ec7011e046c08c801100621cf43c486170f8e3b6436d862b0d36189c1bc8ecf0622057410291ed0e8646348bc87ad22ee0a6c0d787388db7020c23e86db1da51f1e31286db0d35) (ReplayFast.packedGroup 6 0x3fc768414f8022020c26e84df1d8a0c940b4414d84be0adc073801101061be48c6807b08ee05ac0bd831102c1052e76a803f0802097c38c87bd1a5104fe76281cd1961047e37f87bb0dea1e4c22d85891daa4ca401f87bd071224c420d86650baa3b8208bc3ef07f6184205dc5ab0b9502ce4048e268163019c03680e71da203a476d8083125e01e48fe4081925e039c76880e91db6020c0368079101a3b5c1f880b301623b1474491fd00d209ec76685d30632076412040799c4e039476480e71da203a476d80b301ba004404180d9059e0b2c1648ee11d9a3b3c2e8826722de1d2c3d080791dae0fc4040933b03b20e2c1c384dd02d63b6476a8163088e05ec2cf849e80f3389c0738ed105963b3413382cf1dc217441648ecf22de454437a80e51d9203a476d80bb020e05ac0cb8edd080a01e401f8794820f004404180bd89fa058a05dcec501ce3b441658ecd04ce0b3c77085d105923b3c8b791510dea1d1c87482cd1da603a476d80af02f2055c94784dd000a01e41fe8a571da902d69638ec681030fc498d4071810601a437e8767125e036c8f182d91da23b8407382790f55017e71380b3017202ec0388e490106017c03ac2cf23f901c60348f1080bf3b247138ed100be116404180db00e23b3403a83ed1c4e05cc3c840759d92389c0388ecd08b2020c02f813f0dbe01d42c6944b0102507476c84611dae13bc22182511dba068c978813d09f5020604184590dbe163426e805f02e602cc008932110160de4874831f064e1bec13a87e680eb020c95d924280e302cc05c80bb2299017e16c82db1d9a4ff47694011810600a40128031022e3b141eb8ed700e23b1c08e811f00221164232846108ba3b8476c8edb0aaa10d421786250d361b6485f941d1d921664a948edd05b20b3c16d81771d9a3b4476980eb27fa389a008c0711d8e045c7628011020e00940148083029a02d40408ee107a611e406d805f1db646b490480fd1d923b4471381732835017e05a80811dc20f4c1e5814d022e3b14008810700be3b240e2836480bf02f405a80811dc20f4c1e5814d00ea3b341eb8ed7022e3b1402f8011004a00a40238e9d1d1a389c768923102961e7c3d091430dfe11dc0a0807a82970f5c76b8e8d01023b8405e80471c4e045c762801100be053405a83cb07a648c4478880f1db102f60408ee100ea3b34012802904a602f476480471d3a389c12f8ed0817b02d40408ee107a60f2c0a683d71dae045c7628011020e007c0e2929d017a1e6a040c0b5079605340388ec707ae3b5c08b8ec50022041c00f80250052020c0a58ed124123b6c0a7825303ae3b240e2929d1c4e3c1c07d847101023b640b580930f35075e05a814b1da2053408b8ec500ea3b341e5801107ae3b5c2eb8f651d2d053e05a802500e23b1c0a58ed124123b6c1eb8ed700ea3b342eb83cb029a045c7628011036a071476480470db5052e1eb8ed700ea3b342eb80b50796053408b8ec5002200940148e71036a071476480472546389c7338eda816b053403a8ecd07ae3b5c08b8ec50022052c05a81d71dc2175c7b28ed3059a0b4c7688ecf1ce22fdc8b78edb0e961e8499e89451db242e476a40b581b2053403a8ecd07ae3b5c08b8ec5020e02bc07480e71db63b4439382cf0592053c7708ecf0e4a175c05a41d7829a01d476681171d8a004408382db05aa3b4c76781cd063a47da0a5c14d00ea3b340388ec7022e3b1400881070aaa3b64049814b03ae3b8416d8ed3039a47620ebc14b00e23b1c2aa8ed90a9a053403a8ecd07ae3b5c08b8ec50022175c7b291e91da618641698ece829703640a681171d8a041c05780e901ce3b6c7688727059e0b240a78ee11d9e1c7c3d6814a829b01d476683d71dae045c762808309ba137c76e814d01d2039c1e58edb1da203642cc8727059e0b242c38ee11d9e175c9cb93e1029505361eb8ed7022e3b1426f8edd09ba01d47668011004a00a40a681c5039a3b2476980470c26389c77081d725463b6c74682630f89075e06c8371267d053608b8ec500ea3b3418c81eb1da60f5c76b81171d8a137c76e84dd0022041c0a681d71dc20f4c30986cd22b907ae1eb8ed7022e3b1403a8ecd063a05340eb8ee107a611e41f0801100ea3b34014870b22bd075e0a680751d9a01c476383d71dae045c762805f0022041c01285d703ae45dc8ae915f22ea46340b58e7104863b4400b820124120f347658edb07d643f471341d787ae3b5c03a81d71d99053603a8ecd07ae3b5c0a680911d9e0b5477081d78bae225a0a6c14d1da2031403a8ecd022e3b1402f8011020e007c8bb915d231a05ac0eb8ee105aa3b3c8f6825304be020471341d787ae3b5c00885d71ce209020a6c0751d9a0f5c76b81171d8a017c00882cf05923b8476785d7012244f49cb40bd82d6021c713407580ea0b4476782d91dc2024400882cb1da2039c08b8ec500be0b5c76981cd0e2a1ec40a587cb0e661c4c3c780d9020e020c05e8ec906ca073426e85870b1e164436881eb028a0da20a5c0711d8e0f5c76b854d0aaa207c76c40bd80ea0b44767809100220b2c76880e7022e3b1402f82d71da6073438a87b105b23b8406c80711d8e0f5c76b80bd09ba137c76e859b090e435c76c854d103d02f60238e2700ea0b2c76880e7022e3b1416b8ed3039a0b447678091018a)) (q (ReplayFast.packedGroup 6 0xe341c98ed70c6a0fc42e78d5c8333011c00a8e2703323b5c13a819e8333066476d8069010611a472480da833f005471389b3033d073e15d859f05da199431c849d086e106a0cfc1991db601a476f804701ce00547138083125e036c2368ee1057a285a0ccc069008e020c76f892f01b611d476b87b30c8d052615a8148808f3b440238ede8317111c250417b87d6182a03cc47b07ee10e43de83890c1618e437a8793083501867908ec8808f00547138083125e0184023817b1d9a01a40eb93431d96062c76b85cf1dc201d403c418b802a389c074874e82f7018449780830ba2174c7708ed7059e460a030c061002a389c0358ed707e224b2030c0151c4e09ec0304107a4723b72040c16b02c1018649780151c4e020c0308ecd03ae0b2c9a18ecb0102041c76b880d01d23b6a096d1230499041e00a8e27007a4aa476c846700f3122476d406180c23b8449780151c4e020c162810723ce036c767807922de454437a812d1dae1194058412d802a389c7e280151c4e11f403b4107858a00547138459010214e4058c3f10dc9020600a8e2701620202030c92f020d011e00a8e2704ce09cc76693431d9500560968ed71dbe24bc0238ec9002a3b342e98061018a031c06e80fb01fa1ba47688edb03d60adc22e83e902f64f6489640619dbe00540308ee1125e0194041818b0332437476841999d9a04b40308ee11dbe24bc03280830332036c236811f1db5066676f8261025a3b5c2e980611dc2011c76482d505b63b3c769916f21e6208a0c5cedf00c23b84497804700ca020c0c58ed10cda3b6c23680db05b60e0a0c5c0611dc23b7c4978065020f020c86e401580c23b8408380471d920b6457f934728de00547af8ecf00423b2c0428091025a3b5c0318edf01ba03ec07e8ed11db60ad4152826d08ba4602075c4fd1d89018676f80610b9e3b5c2e88ecd020e03ac0628225049903ae76f810700c2173c76b85d101d63b320a4c2a505d503ae04293190e2d01860758edb1dbe018476b81070de63b541f1810701fa3b7c92c8ecb04e22e4a075c0611dae3b7c3d98ed101f6199c08390c909ca3b2c13882e880c311d476f806104ee018476f892f010603ec8f181491d99018676f892f0106018476680eb1da203ec8f140eb820e018476683ab008e3b240c58ed3038e03ac76d845f033103ae08380fd01d602220cccedf0cd20b7c31b81071db619fc46488c70e01062e76f866905be18dc083892f008e3b2416b890504963b6c33f8f5f07f2117c464870080c33b7c49781cf008e3b2404180610172071c0e18ed31d8e254c6a640619dbe24bc0e7818b1da2039c334820100c23b7c497806500221d8c3af918d256a08f49d38ed903fe3b2c1ca804d0069062e76f892f00ca020c07d91e71e0e3b3c1668ed3062a45bc3a187ad01f6041c00880830e8a3b1c895854d0aaa3b642318e6f1041041e0838ed101063b7c497818b05e23c1a0c5c451020e3b441408ecd1dbe24bc041818b1e0e0664162864683333b7c4978083020e3b440c58f070c8e3b7c4978083020e3b440c58f0708b20a04766806105063b2c12980471d9217449d3918d033245dc235877d08ea3b6c11b8edc83333b7c76685d1112d062e0838ed105023b341298edf008e3b2415982cf059a0b247708ed31d9e17440e38e6b08be3a140c58eda820f04b40838edb01fa039c1298edf125e011c76480650022020c76b8199033e3b8423680db05b20b5416d8ecd1d9e3b4c0488205038e4eac2308ed9281e1d84763419f9dae041c76d82531dbe19a40cf82e9240603ae0b580ea833f041c76d827f138a3b320ccc0fd1dbe24bc03280830ba6173c7668ee105b24662083c12d1dae076476681071d8a09fc7658edf125e01943d9822f1dc23b4c86d851d058d041e0238ec903b23b3476f866d04a60044041817b033205841928ed31046041c3b48ed70f7611740cf4199808e3b240ec8ecd04fe3b2c76f866d01ce094c0b581991dba0ffc361812d1dae1ca43db87b90ef21f943b383510c2a0884177420f8e023b820eccedf0cda094c0088083056e0764762817b03d63b5c10087690f764ea476e83ff1d2613f40b4832102c5080607382ec83d70adc22e83e90ba63a4c3db9175231a494a0ecc2b701ce094c76f80471d9207140968ed708ba0fa443c418b81d6062c76e417b808e3b2400885950e5d047e76b8bf70c8d03a623a80e91c92075a074d30f1dba100423a806900ba020c768811f07ba13f42218ec502f61bac37a86f90e3a03a41508ec7012e036c0ab8ede81d303a416b82d105b23b4c7678ee1039a024412d411fa61e3b7420080e900660e141c683951daa3b6422d811f04a64d1ca378ecf1dc219ac363411f871a3b5401f83951db24c3c76e840108ea03a403b87bd0cd63b8416c811e83af020c00591e283471bd438e9155016905de2f58ede801703fc764818726863b2c07f806d002205dc8528ecf00164a2c76241779dbe040c76d80ff1d923d7c18893431d96017406e8011010609cc201807b0df61be43bd81771d8a0c94769918f1dd63b7412d91bd1dc21e2c1328ea10fc505de9a18ecb04e603fc764803d00163b3ca14820f22123b4a0abced104f2055c37d877b00da03140c6824f0622463a0abc0dd02ae3b2c9a18ed1031a00620abc03d01ba088c03b8ec904d6) (q (ReplayFast.packedGroup 6 0x3c06e80151c4e01c476e84f51dae0fac0c3807a80e310040c4807a802f003c0758ed100e23b3415b80151c4e097c00784dd00ee1bd43cb915100f20f8411e8017079d01e600780151c4e0fbc2798edc80ef00547138ed100e23b3412f800f001203742798edd07de02f403d407180ee3b5c00a8e27002201c40048edf07e2055c3ce40778106004403881610646003c35e8009018e4a0c8754071801e05640078009018a13e427f912304a1003e00480dd018202fc00a8e270022020c0b48163062205ac3c5800f1dae01c476880771d9a0c9419583231da60ae413a87e70df61bf43bd8767069e0bb403c8ecb040e3a1c76a8177207501e60b580150a16389a03bc00f1dae0f840388ed1056e0054713825f001e3b5c008808302d2058c3c5800901ba02c2038c00f1dae0044041816902c61e2c0b583110012037400a8e2702063b6c1f580711da60c94766826300f61bd48a883e1254d01c60078ed70022020c0b481630f160c440238ecd07c2002406e80151c4e0b0c07f8ec9038e040c76d83eb06ce3b7a023c009002a002c713400f8022020c0b481630f1605ac00480c7002a389c0078077244e1c6c08284191d4d003e008808302c6002400a800f235a06aa007c0110106058c0048015008e003c7684047802a11ec008808302c6002416f81f50209003e07f81aa8013002476b847500123b5c00a8e2700e23b3400780471d8a0734769808300d64c8c767813f0dea4544486404781ce020476d80b300123b5c035804700e23b3415b80151c4e097c008808302d20c4409f86f522a247b411d82411d9e001c04c83d5244e036c76c8ed505aa01e4770413f81ce020476d80091dae0054713804700e23b3412f81170efd039e0738ed301023b6c0048ed7002a389c02380711d9a13bc76e8589029503ae27e8ed681cf003c0048ed7039a03aa007c0811db602cc0048ed700d6011c0388ecd056e0054713825f01ce020c09f8ecf02823b5401f83f7022e244c37a8093001e454476c823b08de4c8c18a8ed28283002476b838d00123b5c87580090a7104fe0408edb0166002476b804700e23b3415b80151c4e097c073805d012245dc37c81171daa0e34939820e822f00fc1fb860a810302cc0048ed700d6011c0388ecd056e005471380e700ba020c23480811dbe24bc06d82d51d9e024408b91770df24a843ca41178102002476b806b08d2020c76f892f01b60b6c0a4408180123b5c234806b002a389c02380711d9a097c0738083010205249918ecf218a3b5401f81170f5e1be48c68073028247b208bc0091dae11a487583850e3604fc76c8ee1010601ac040814926463b3c30c80b3083610dc91d84fd0b3a4f6a040c13f1db2024c0048ed708d202cc035804700e23b3415b80151c4e097c0738083022e39ac0408730822f011c0388ecd056e039c09f8ed901260054713805d01661c543d88ee1256a1d7c0048ed708d2097c2fc90c521d61c6c08b8ed5070a3b7401f84f5226e3b140b981cf1d910206059804700e23b3415b80151c4e097c073805d0022020c8b5915f000e0c4418e913701023b120a4ced3039a491c762413f8012047e97d8ed6817b00540c68e268167002476b80b31dc2118c69440b3808e01c476682b701ce0054713825f016602f409f8ed300123b5c0358e52817b3a1477080091dae13bc99740b380123b5c0088083017a002476b801101061e2c27e816880130044041811f017202cc00484dd02c61e2c0b4414186220044041816b02823c5a08fc0711d9a0f8400a8e27008e097c15b80e7016302c476f4077832e058a004c0b300ce01dc23080091db101de02380711d9a0adc00a8e2704be039c1f081b4801301dc76d846b002a389c041916700120f947778e2d093d002602380711d9a0adc00a8e2704be039c3e28ee11dbe0b542e98ecf22de1d2c8a887a10dea0f3c00482388167011c0388ecd002a02ca03bc3c7008e01c476682b7002a389c12f80e70106399c08f83eb08ba3b8403b8ecf01320b5406d80671d8a0524419805d0f9645dc48992310dea4634003807b028a08ea0a4c1cd03323b4a03bc0711d9a00547138047056e11741f58e671dc20f1c08f8011040a01dc76982db02920664762926f012e026c7638ed903860e2c76486df1d22579c0a686170ea21ebc14d81af0839066616d808303923b1c04b940b01b505260388ecd040a024422e80151c4e0fac02382b704be039c02e801101061f2c8bb92310dea463426e807b047605ac0a2814880ef01c476682050122117400a8e2707d6011c15b825f01ce0174008808300ee1f2c8bb92310dea463426e807b047605ac18e814982c63b1203bc45d002a389c1f5804700e23b3415b825f01ce004404181cd1d8a01dc11d874b22a21bd411c807b001205ac0b184dd250101de03883151d9901c6023819905b23b840a48edb00e22fdc76b40718332011c0a48edb05a23b3c15980e7002a389c76f840300ee3b2c97d807080ef00f413582a505ce01da0a4c19905a23b3c16c8ee1008e039c00a8e271dbe09e4334819f1d960a640a486170c321d8c76c86f91cca4a8476a419f808e066476f8071002a389c13c82d91dc2039c97d8ed70f560fc43b38a1680e3081c02380151c4e06641688ecf05b23b8406c80cb00d2004476c861900e24a8476a805b006a) (ReplayFast.packedGroup 6 0x473a0f5c0591171027604e87f71dd10766958944883af016426890690271073e181830e839b0cc419982d70259071e16b8250838b448ca3741c384421f3c3b695350b7906d600b869525ad068e2879598833f1c0c1b1870c833312bc2148eed09b100562d5801701764dbc1048053002906562c192c483131ab43df87d927cd061635686890bb905f602c94b50785027604e87f71f220aac7d1417b805e00cc6d392cb078505de6268c450752311a0b9c0f30155058631d959282af192ca2f414f832a0cb20a6c467085d052e95288f082930a54ab0414784060cb20a1c1f522410506124836b2b8d04fe28983c929e6447208fc61d26aa0d5208bc5c524d616b4a5c4107a5060f62003c00727ea041c2fe85f11c19041e9fa8e130b6e4fd4ad1403d807a17f4a9240ff80660a7415182d5285903be214926881d70674a344087809a021a074d58f0b79039e32586e081a70bcc79e40bd8c9e498205cc3b709b102de02b804d034d02d605a869f0d4237ba05ac6a30d42379c2b78dc8816700c401181328163026c2389330801300247868f03054a3c2204fc09f1e5e060c72c409f82e205e47204083868e278a040d0ef0b1901ee3488699066101de03b8a5480f30f242ef4077869232aa039c5e30b4a139a038c5731e6a036a037c06900e1018604f884680bf12bc34f92f109b2140c1d08f9480bb12b475c40478d16168c1da92d509b20864a80403f852a398201ec5fd0b8100660f0858c802f10a43194015814e031407b9103053d004e6348dac8023113c8e48454801f1a5c347832e801b3cc40be818d0309002e16d93348013002482982a92041002615582a72031001ea3a8d58800b196433084730c65000e0028311001e3b340058ec50006002400388031d96192476782f725d1001e0028311001e3b340018ed1056a2272002c00d00163b1400a8e27000a3b240b980030012037400880131da20ae40038ed31dae3b7c1f881a30031004e00780471d99003e001801105863b4c05a800b1d8a000c00480c108823b6c00680151c4e0014764817301ba490487486fb01de01ea006c0151f5d00160018009002a389c07f8ed1056e3b340028003001203fc76882b91da60ad476782bb1dc20adc76680b7002a389c0038ed7001a1bd478a84dd029e184c76e400d801246b400a8e2701fe3b440038ed707d6002c76280dd0285001e00182b91da60ad476782b71d9a02dc0058ec50012037406380bf002a389c00890a5063e0c9cac2817909ba1f9c78a86f48007002c762800901ba005471380030172001c00791ac800f000c00a8013001204140038ed9001a047a003c00b1d8a00542318006800b00145014013800602e40058ec50012037400a8e2702063b6c007cf11001a3b5c00a80e91c4d00360058ec50012005422e84651db646b4003c05f1dc1001600480c5040e094c1264003802a389c0018ecd000a094c13a826f1da23b2c1038592800b002c76280151c4e05e4002800b1d8a0724763800d00224b1a002c00d00063b34003800b1d8a002406e80151c4e017489b8005007a457476583110105001e008808f0169000e00a8e2700163b140bc800d0006004c37a40038a9e002406e80151c4e01cc0078003000d004e38e800b1d8a004492080b4801f00240058ec5038a3b248d680dd002a389c9d7807b1daa3a3420081071dad001e0078ed10a9e002c762800901ba031c00a8e2700ba1f2c8bb913727f21bd48c6800709ba01ec11e83c91789003e0058ec50012037400a8e2701fe3b240e2914c801b002c762800901ba00547138ed3039a003c76880ff1d9205cc0068ecd0e724f72006c00b1d8a00547138009001e3b4407f8ec902e6005c76980dd10063b2c01e8013104e01cc0068e7c8027005471388030919003e00b80151c4e003c135825f00f23b2c1038ecc801f002406e80151c4e01740058ec51da6073403b9177231a458c3e586f5002e031c01f8ed500c23b3418e93dd08ee0204007806f002605ec9c98ed709ba489a030c017002a389c030803d1d96020e1038009018a0942030c00b1d8a3b4c0e680151c4e017400480dd00ee45b201fc0151c4e00fc0304077802e3b4c0058ec50012030400a8e27002202440498003001a3b3c76c80771d9608244a58ed500f2018437a871d02f24a3a040c31d047501e600480c5002a389c129825f04963b32030c00901ba005471380110106045c03991ad00c101de76980151c4e002c7628179002a389c006800b1d8a073400480dd062e01da00bc0171da501de0a3914b01a5005e00b808f1d8e004404181b8801f002c7628009002a389c0088083235a003a00bc00b1d8a073400a8e270622005c3908ed080e3081c74340178012037400a8e2700ba002c76281cd22ee458c1888011010603fc007cec923963aba005c009002a389c00b80ff1d92061c0058ecd002a389c131800b1d9a01c48a88077062247b4767800f0d7a002400b80ff1d92040c76d80c5002a389cb02841103fe13b411d8edd016e462a005c0151c4e0024005801680ef005c00480151c4e01dc041801102c2002400b80ff001e005403c80710f2e002400b81031db6003c26e80151c4e0fac22e83e107a101e60d584f51dad01c600480151c4e005c038807780163b32038c6f5002a389c1318009002e03fc76481031db6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4b0430d44bb89761f5a288c2d3042e0e6c79941eda4d207b446e450b90e219ec280c01b24ca1c1a270c02f2b150f86ada8c44872b0eec9c884d8863710a4921863085430d2450742579a6a521c6ad42399522088456d422f8036486a0f6c5b110a504e611783e0819f1b8434793d2818308e4881406b875e134a034d4a50c064c949b8406597920d245b44027821e058a012c7b502c5006e0f6801b004a01940138535112255ca032c84f10ca23b2012c0270d6e095a00dc01b03da009c28580ce803713740f68027004a006c18d813910f6221412b86b7276e0304035806900ca250a035c1ed00d64a7c42c93b910b617b47b442578d92009a0f6c0270b164d2443541e78b523272067c6cf004d019e72e81871f19009e00d8025019e04cc1ca84e1019e01ac0348067004e20fc439879905421af40f385030a01009e00d8025019e04cc1a480cf004e01a403381ed253e095c46f44e1804e006c01280cf02663a2c270801b004a033c099806900ce14443cc82a103ce140c26a853883cf01a403381e7065a0d7401382f9019e164a288c873107d138600d8025019e04cc1cac8fd019e217c013806900ce4a7c1bf832d0dcd05d60bc81751ce9095e1bf832c83cf0e54067c0cf03ce1444013825710fe24244744027804e1624ab388cd019e22bc03380650aaa068419e88b506fa13822aac19b0aa9079e9ff81e68b1301a4032828d072b009c1ca455580ce0194012801b03424ffc288813a872b162446640cf80ce0e542aa80cf10d51656a9285c08b1322bc1a4883a83db0d0c19e883e83cf019c03281f90341009e0f6825311fa009c19c81e704ae247a0f6c34b0b3e07b40fc806700ca15549ff81a083db07b41a08589068e237a2c4c34709c21e641ae890111ca1464304882483db07b42cf851190d614cc06741ed8b1216540358067109e14440f645958b2a16242cfc347107d165626e886a8b27217c42d88632946216212bc37b09c107b61a081ec804f006c013822a83db247c1a5884283cf095c13193b0815f07b405781e68b1715042aa40c1818201a436782f90a8256a22c4c53d0aab019c03281f9035114e629c884f0a1221322a7c123046d14e629185171279144635e8e788a1714ec448831a84af01949d8825704ba39ea283c6390cdd13fe2d285e30b7513f6555833d152113d627a84fd1c1e18046b044fd8bea17a46ad44f5972e2f242f38bce815302a475e8919211913be35086a516fd13b6112908089cf18b431982d5082102a68eb80a91d69138e1da940689bf56ec26782b489af16bc10385c6832b0654b1a9290878b0f1430d44bd9f0e2caa0bbc17718d60e8c62e44bb8eba451a246ce07294e36ba244c55f0ab236a2243cd2f0ab635221cdc55108e20e6a23ec89f114218ec45544778cd219ac8034475868e2eb2237d0a709b111a6aba8eb288cb0bbc26b41a38d46068a231c69b097a12ec01a445f8dc2163a22dd00b2002175c7f84459822a5122228c1d50b41110e2d5820e8883133c86c4439a892162c2e5441d8d6e1b2a20cc5611e81101629585131455100624d868087ff166424e43fb9c02380a1b4c36915e90fe604c946087df16c42d982ee87db52a47da9560843f087410f8be687d3158c56943e79612158c57b43e59e9e000a1f1c103094508be26e95511aa614445064225845e0892111c4950d06114c07a83dc80e701cc1f3822287c355445168d450a4e37420ddc1bb286a13521eec453284e113a1ebc0b308650f4e2ad8b26879f0f3c57b43d18bce169430243cf8aba2c9a1e6ceb90d2a4b521e5c50d09561a321e3c5e707921ab43e687d50fb21ea412d94dd21390e361c6858121d50eae256935b0a660b44177838d09a503e607c92588753076c0de43978de625ca1cac01b004a019445e4393abca4f921c3c0cb2b9e0e1a1c4d0690b150e1e35e9141087d037e06f9358870b3cfc4d143698ac22cc21b3c5cb01760e721b2c4950d050426084940886c711347cd40cf819e4f221aad0a504a20b6444d43518d261a64a83432ba96e325a190cc290a4a308218ec4ab09c50c561b091a085e7180c2f042ef825e04c401a400b8202002a111c5e304450bb60f08eac85d71aa436940a987d202a2174c4251f390b9e0fc8ef28363072c0d842d788c24f3a05ac59101690b462998e98859b1b44ad842c38d820b0a164c4ad1cd10b1e0329640858b1aa488542c38d3e377a160c2050a0d0af62fe94c085770e341cb84d885730f5452b8452856b015c88a42b3826604dc02c9300854f072432142a583de0e0a02ac055071e112c1e0418b88ce062a150c69128ad041e3478697020d0a6eacb90a2853309349a182978b5e171a13fc605074a561a13dc6df065d09de0d6855684eb129ca3f807a8103075404042558c7a0954a4e42719de2497c26a426f84921972133c0b30781002e236800a84cb015490c4261896202ccace425f81ea107a12dc5a50bce1762125c479237d090e2ba8573221a1b7c96281fb070508f634c83070372587211cc3c300aa114a11bc5bd0ee2073a117c22f1c3a1904710422f8c7618f470d42259c3e389431c8e228233046418542238b4a52744be93fa841f18cc31682d50cc101ce31e8072840b08142898a1a840b081428b85231a4d08164ff85091401080e79c868282fb13440be42018b3e) (ReplayFast.packedGroup 6 0x432434140f98d82116402683b9125e0ec410688090a86076407c85530456135c31581ab101e1a4410184470922155c8e2480f86fa0cba07cc1a701f206920e9c3330662135caf4404d8d82083422c88090a8624bc2e685c50d2e1a3c026956b0d121d440a88249236606a419881a7233a074c406c43f08ad013622c85c50d1e1a5c34a892f009a1a2405bc1510399013610684590d8220242a185cd009a015c2e285af125e02dc0d581551016003c1b5837f087e1a0a405d46f268619f2404c92f100b587c1da84e30b8a200e2d782ee8ff714cc02e47f789ae0cda1c9c5ad0725083610684588f6357ac26b911e887f126424880da841b08341dc83b102b224bc3d8862b087e124488f868309ae0be4af4420d82b217342e2926b041a1a5cb0a95eb06d60be489492e48f6324bc3158159259e0e1c1b680db09321ec22dac5b52b751fa636687e789361a0a3f2c56315e11f8ea7284952996088a285c92f0c96142a3e5c0d3125e160c2c086cd01b6126434147c78bfa08e23e2c5b52b991ef63cf83dc8ed30acc978466986ba446a22cc76908b219a41b5836d0e9e0af23c8cca3069229323a7c2f9125e1a0c972846d0f2119a622c8769057a137e49782f90cfa1a0c1c1893f08da04040f980db05b256a222cc4590f7a1d3c2f884de8bf317e41c1451196d60d244de44598a221da422c866906d60db415e82f90d0624bc236800b01b603f428e828d064a091c0d08131046119a628887690cd20af222cc5110ed21b0415e82f908b2150c3e1c6690d060dac81c892f08da036c0a180fd064a0a32334c2f920720e0c3e18f3b05b2053a22cc769057a0be481c85110d7a05640a08683125e11b433480db01fa14740d0805708b248923e1c92f0d0619a41c147bd8bca17f4627834914111eee23887aa8f73322c1a38bb88bff00cc14e45118ed219f417c82bd857a17fc15e85111721085e10b86308f6f06940d4804b21811ed624f91cf02060e0a3d9c53d23491ec649787af8bc61a0a3d5c4af1dd91e862f1867c8f3f030cabe40658d821e7c1a5806513751e7e7ab89de8f3b12bc34d479b809613623cccbcb068e326a3cbc155065917a62f4867a8f2b1e5426a84d3075e0bba3cac4b10bbe0bbc1db84da8f23126c06d478f9a7a1424696425f84be0d923c6c55d15f91e2e0f881a88eff0b243bf47899cc613522ebc51f0bad1dfe1e092768efb0ad426c477b8ef6276428b8c668ef7142429189da8e9712bc3a5477183c2036a3b4c6c1000d1d9e1a48a2a8ecb11e4a2f476386de517c1c1875f0d191d861b582f1127d1d7e17b83828ebb156c58f47518612589a3a7cc95069228fa3a5d50b24491d1e09181ce88d318ac23447198e322b5a3a1c4fd15c51cfe29792768e7b07e49684739852a51ea399c3612156444a398c4af03f214f40dd85a10aae4e5421494c88e3b0a540b0461b8c76186a1ebc3d72a8508e69da82388b170854151424385fa444211cc23915c501c629e807084732b6c121873109fa162c0ab8adf14f22b7443e8ad70472179435087290e3a566213bc40f04ed1cc6121855915b1090e2c584fd10fa090a397c2952909090e121945e8e5315f42bf87278bc619b22e9c54925e116561d085948a2317cc6ab41ed81ce14440f6458b8e4e162c2e9889515220cec4c747278ba604f455545d395c22b6c2e9858a8e4b0bdc17880da8ba7174c09a8ae328ea2a4456c8a790ab2088456b857915aa1a8c28781a30d8a2b7c40a81990f9e0e849e245d38ad215bc5488ad515ae12ac53c8ac304420c0c2e98adc80eb0dbca2f807507051c8e3b586e08e431f343f595928e3b2b8c4c7852915b11c662ae8ad0804b00941964717852a4ae238ac0b90c551c4e0bc81711c891c3e2c080da8e1b0dbc434866a8e17555437047018432002226fc4df140d1bfe62989d70a2e312237ecd5b140e145c69e46fb9a9e15646a446f98516498c14346eba84a0a12374c28b050e013c93146e79a9e143c69f46e5851e091c11845ff8bfe17945c941958b02065236dc5730bc5137e1a48c4c8037006c26f446f803611ba1fcc01b07f1118e00d846288d3006c2344465803611921f7c01b07dd0eae00d83aa856b006c15a42ef80360bba1c3c01b070d08f600d823c8017006c00542438036090a101c01b04051b3600d94e28163006c058417b803605ea038c01b00e102f600d80bc832b006c0ca46c78036459a361c01b1d0d1a4e00d894a80eb006c03a468d8036437221fc01b087d1a2e00d89248d13006c964416d803605b233fc01b1e4919b600d8e9a837f006c0df466b803658d2334c01b2c75199e00d92c48c93006c7854647803657ba321c01b2c2518d600d95288c57006cae7461980364b2a30ac01b28cd184e00d91e68c23006c991460b80364aca302c01b257517e600d92a28bef006c86d45e9803649922f1c01b2219178600d90de81b7006c06d4035803600d22efc01b214d175e2ad85631a3503be325842901de4f4c10b868f05a6039a2ead4512a6602aa2e9c5a50d5a56922e7c4c70385162e2c585b98b722b4a2e0d5f7188d16e62af8ad88b6751ac625459f85be527a2c9c5a327a5162e2b4855487d3162c1f48d168b17158c568458987ba162405340f3892a168420f80f324320f742c4c02321c512ee25d93648aab2b4c2ad8ad68a73)) (q (ReplayFast.packedGroup 6 0xc8e22c800d0b8e1f0c0adc15102b5002e35d892f016e0e3411483230d1205443a89615268646cc341800b03510c8e1c68229016e1944a8f86bb125e1714231804d08d21b0c19195b707e10136184804c88c70e3411480b70ca2547c35d892f08c60c2423483230afe0fc6328892f0cce1b34afa4323a68646cc1918683239e06a21c6c0b70ca21c1c35d892f0b8e147434b80db06ff0ddc73b417ba4d61aeca2f872305b2202a02dc05b0bdd02de497867b0a0219f202dc00d071a116438386bb06de016c1bf912f016d016e49783f100b60ec4315817a87e320240ef8846871b116400685c70b5e1a5c35d836f1031052ea748a94806f052c01b88428297052c01b800d0f9615bc2bc8c58829700341b7800d0d76052c1c6957f060e081c87284f9066d0e3600685ef0e0e11641bf85c4829700342f7870708b20dfc2e340dd8d2e073201bc459006e20ec00680dd029624bc1dd83b30c564e0c2e19341071a052c22c80dd077624bc00683b30c564e0c2e180370b061604383851d01b5052e006856f029600342bc8486871b1d941b7929104de1ba213dc4b9031d056e1b796148297003401b87cb0af235b206ec4590b9a171434b80370b5a24bc413800d0d76057402cc36f066100de01b934109ad00de006856f001a17bc429838d174a16042c1892f0e0e036c06e850b08b213743608b8f04f6369cb07957f0b8e586434b803700b2013caf5854b02b604947b68e431ece3d4413983f1029509ee00685ef10a6160c497870708b20ee41d8843f0c561a0c14c892f0e0e160c21f867b0d7609ea429c4590b8a16bc34b95eb09ad211e497843f0d0645ec22b470786ea194c3834843908e210a427c147034121362598826801b00342f5860315b9003642685f1001a2b82426c00d1685211e30185eb189d210e64f85f118a120fe2af8a2090771af449785ab257e49ac232951f0913209c349839109cd121e24384889067157c6db44878bd6180c2434489891217c4ac68d50891312246fe4827aa3e08a401a48238bbe137a410c36b0659207e2b18a60901f17140ee84e28fef035406182fe83bb1a3c34b8695039a043c0b180d503ba0dfa304cbbf0abe2e9a2f7c6090d8217bc5ca85f31abd182630486030be22f32246c5250919137e1779638801b003426f87f6901b092406d47f78fee297c2f98adc8efb587c49785c50d2a1a3c3be480b801e1712403cf3b01b5137e97284df05b60db43a741f183e206823fbc6090be229aa3cbc49b092649ba26bc15b06960d24ae444cf8ae2036a232c5ab2b9905ee0bd881886ff16bc126800e86670db43cb42c7868e328a0ecc92f0f620544344417b89ae0cba026c151066646ccadd81a6801b1164006817b0099063e35e962a82f70be497289670d06574423691cf01fa1d7cae9828d0b5649ac97f8db1063e0c9c3ce8754816f171492e85c6810f132c34d404d88b20034026815b016e063c04381d90d2a05ec08784d482f711642d7868f0d2e1a5449786190d8605ea0ecc5c50b8e0eecac092b102664bc49c1816301ae07643aa95d6810f021c03090ef239e25020ecc0d72af246fa0c7c00d29a902de02686c10a96152435e845909e602da0bdc4592c3e24bc3be8618816f074cac080b6809b063c0bd8459001a1fdc0ec804d25e216120c7c459001a05ec3fb815103b21864163805b0b860554267818f100d0b1eb0f892f0b8a1a542d7846483b3054496f880b225e0764ac082c724ba1712163c92f0d1e16bc163837e901717342e3961929ae0e2434b868f009e0dfe40c81ab03ea0dfcae847f78f6217142e3805b101a0cb41be837b0f6e1a0a3d8c6970fed05ee22c804d001a1b042a1817b02a205540cb86190f62132c2e18807a4a224bc1c182fd2af617823d8c6c108b201342a1817b0326501a30cc92f0b9a171c1dd868882f702dcac081d30d1e1714268805b101a0cb41be837b03421bcc34140b78b9a171c26586970d1e0732026c7b10d2e03e2006c459001a013405b880f02f511a6497846882f754b4a8f82f925ca1a0c236849922a63cec331815f8b56201a043c087274617320adc15b0be61824504415b935e17c44de400d88b201340af80b7101e00340ad92b10c1d056e497845910160ec41dc862b274656ac40785c70c3205ec347815b10320dac21f8ebb0b7120661978811849a51bc17a867c901717342e285af1016003c1b692b102c5203e1da93031d710036026815f016e003422c480d89ae08aa404c5cd0b8a1a5c34785af10160cda006c92f026e20241d883b92b564e8c315800d03a61a3c2e3822b09ae0cb41b5836d087e3aec4c748098b9a1714ac087f78d1e074a234c0350d12080e1d885c482bf02dc22c804d125e080ca9682f90d0612648a98f3b087e0db40af8468840702dc10144698d7a24bc1c985c507620ee431587f708d1080e22c805d0406057c0ae87c32b0220242e1938129fd20263e1892f0b8a16bc344880b00a6003c1b5880c8f8724bc106c5cd07621862101c6bd0726074c07cd5810b8d02de02686c108b224bc2a585492c3e0ed425684e30d7a17342e2805721f61a240ae81cd0d7a0cc40f0892f070e0ccc21f827d0d0501363608459041a20242a1804d05f21f0c972404d925e116402683b1077218ac07c892f0b8e186434a868f016d03e602680f90de6) (ReplayFast.packedGroup 6 0x265a4f3c4270c65278e3e790b093bf21941b49515264e54424e2c3df2111165e242859687c727141f149d988d612824e2c0d9018e0bfa4dec5710ada178a0d8d06d1fce419483e81b11e390fde1fb8e5c8a435114290852b161126ee2fb8680936b4bec93992cc890735a469184831aa526ce50589fd090628121fbcfc907ee3efa4d6c9ad14721204509451587aa4cbc966442fa2fe10ba09cc515027124a6435838288b3116449449ad88fe121450c4515aaa21452002c0050c5d0b5616a829c935718bc318809b045d25b67808986873f07ec3334175a65e0e7a033c17500cd21ae06280d503f90c667e5904b063221aa1e2c6592135098e131904c80770f149b24039807600e400144599ac625b2054c4590151149e0819286800339d40008e308a2b1454293850d1459145651d85151ba126a61da849c84ff120413f496da93635aa4b0c2951819254e23f8d968ddb18e4376494b859e19724a2c3a709523d0a4a1d0ef294124a66b28d66891b529c2468d328baf142428f85630bae159468c488d932614ac2aa48518d1218ac9c14849925221442898848816b1c6405a888d15e22ba4a788af887e70fcc564488d8aba2ca458694f11641220e441888c928315842ae8b1c927b22740f38d7287e70ed480b94b900a6029c06380f7086a4412039c07307e6395a3c6c78d15cd24d624a8e5108a245c2498c52b0a26289a496ca7b0aba29fa05ac6a3016a157457449279532156c54a492594ca156c53145398f9e1fb429c937c8ebb1d74580438f895e22d41c78556923f1574576491985d218aa45ec6a31179244e11c8c54921b0b643704909926e2b2496a812f02621a22480cb050abe2cba47ec36128f1231e09188c691f314cc93b45898a6e4b4424a856503ee162420f48f1a6ba24d2476c8ed0a3e144c63348ed9892142462348e999ee144c68048e59b42144c69948df8a4a144c6e648cd95f62c0c1e48ad28f1f2c3c2b08ae8806f00dc3c748c98d9a1a02463c3a125dd22f62d4813e84bf097c2f048b986c251f245ac4af2bc122be4cb855d132122ae4ca8513131d229631d8f28913f0a543209592913b121428343ed852a0fb221dcfb90876141a387c5830e1d0b2e1658250908f01b47bd44f5908e2baa15ec2bd09e90c76354831c84ab1a9c12a4441892a115a1c8c3910881080e2d682028bf712c4ace423d861208f209fc5f1027d09562fd825485330b2c14c46efabe6249a2f9c5f30ddd06fe7c081be83cf1ab40f348958a3e144c66447bb8f561eec2184891874e0e945084885ac160a1a246c6c1091921fe2a385a090fb21f46a385091a6d21f6289851f1b4921ee702855f1b8121e65948559166921d62ac8b1e90e72abc2ad8ab290d74194905904a90cb54e4597485b8682216a2c0d2910b0219aa431c3491851217e1ae955a90b752ec61648598ac62642429cb030abe2cb2423c55915d91f963f28b029087537c54a483b960a158c579405b80b62c1a40fc1f90355206655e833d1545202e583855f1661202635186a5199d043e0d5810f0351093e127828c8fd316a49ab47cba9c22c02285c6a10a151f0e19e8ca283b30764361477f85f20a3c14696250cb51df637985cc8ec72c2c2b18af88ec353d4557473d8ac22982361caad0ac22ad233fc67f0d861cbe19e8a948d87158c19e8a928cff2abc2b18aac84b3207c531405980b209645d04619860a1cba285c6a30d4a3342280c50b0a022a422fccd4f0ac2347a285c33d0a16140628085f1153d142e0058aaa8a030cf42f8800b1571135e06982508913339419e8c94890f4da4059877e88d32bd42ae8b2488c72a845f18c3f007e32aa22ccfb11d563aa41fa8eb087e30cf464443bf9526157454c438d8aba2aca0e9c1d3067a0d0c4d441d9867a54320e9cb5d069226aa0bdc4ad0aae1e742bd812682b70cf4a954121963e1574577411b8a7a1cf205bc49b0bed01c619e8b7480b7158c57a40598abe299a026c55f166900de289851f1b3900361a38c4c801724bc22c800d0d76002c01b85ab0a1649acb0f83bb0c561a6c2f7951f0bbd00de006836f001a016402680370d760efa026c059006e0034026817a80b3135c01bc459006e002c006892f00b6587c11482270bbe1aec413862b00b1016e22c800b001a171c0ad861880b30bbc0a8869b066204842e1837725de06f201bc5ef125e003400580370e0e15d4038403788b2003435d800b00b24ac4ac0805b016e194401b811a810f170c043411b8d76074c0aa858680b71e742e1877c80b3002c22c85cd077607642e3400b801a1aec22c892f00b6002c2d592bf24d6547c1c683090d36046c02c438d8b561222005c00d06de0e3400686bb0016016c02683bf8dc21c8c16780c5049256a21c6c00d00b6002c0bdc6bb125e0dbc0bd872305f20c8e2fc868282f7031406a81fd0ec5002e006800b06de003402d804d0d761d84391404d8aea24bc38385730fd2036a005c05b006e003435d84590d8224bc2a1800b064608a402687510d12209c101836f066605ec35d927b0eca08f42c3404d88b2016c114800d125e01340ad8688809b016c22c8229001a1b0401b854300161aec497804d104e080c2e2805b0492003435d927b063e1c8a191c4590d8200dc2a185c70b5a0c8c02d800d08b224bc2e69619077e013c0d5867f051d))) (q (q (ReplayFast.packedGroup 6 0x2e5449e82c9257e14044b38ad718ba2b145bd80b5a9664dd440d87df077e02d44df4cb38b42124c5fb4b7b880e4d7477b96492426159c5bd493d972a4afc0349039185624f41b786bb28be1d94391893f07060b649a090d7001e0cbc44c85cb072a08f249ed2bf185601a45ca850119624d041618c890d8a094c40d88130fbe1bc4855836910ca04d4a8884190c7624f41758d74996340e40fc853d0f664d042358c6717ee3276820930098572e540348c9d06de19b449f802b0a3a4d046154c9da57e31740349039172a259c9a08c67191354341a3873c98d31634b0884790d01319e29e87b31dee477a62cc4ad0a661af40ac958289e312b496e878918b10cde2578ef71f36152427984f1005e0c2419b4c5da9165822164d369059212b42978c598166063c0994c4d86922d7a623c14f0509183eadc860f065930ae81c870706de1d94336824d0b0e2264b1641a782b2069c74a804f2bbd147628e95d08f631ec42e34b9fa9ae57ac34b85c686eb1a3c34b836f06ea1c8a1c9c1590a6e0e4a5cacb950b9907362a981cc972b1e3495f90692c32171c96f8023172906960fc853702b206923d3c9410f4d053e0a783829717144c6e946ef8dde366a3c8d375270a1e425c1d25103512b564338898915722ac295851715a92be65b185231eaa147c7ac49c18d7a35bc973408381062702179cb4716a22b9458d8af909020f241794b7b9f320e0c1b580db09361ecc9d1810496eb0e0c19681f903e615940b14b699a1a256c68a4359860a0d62034c0690cfd2d265c58513173d216e42d8b8290f73d8c6f58b668643192c44d419183220d1c19e887a832341441a0832080d301a40c88b6890f72dec2928b74832301a45a4887b0f6614f40fc87b70de6064426d4b4996920d045fdc34715192d260e9853d03f229542b28b4914b5022607d808909ca021429e8bfa984315d436d4b8397060cf45b64bfb8262136a5fbc38303c2163a1cfc1f3073d2fa634085a108a22f8e0fd80bc90f74e8c8ca964880d319fc034896705f2034ca8f887a979b337c2928cbc95e7323c2928c5080d301a495f8bcd15e601a428192bf179a2504978930107661eea5e6c50316462f2e9788567260255343d54b49867a1c12579caf32a421494ada4af3aa32316a56ecc4f0a4a32323d3cae90a261c62034c1d900d220621f0d4f1169101a65798501257e2c8c2b283e100d20e8498092ef0a7a101e05987ba87c31594ae188132156101c1f087a7198a0cf462f47a78c7222f462b833d1981101e6c4949d1b2901a6ae1881b0de21e9c40a87ed2ad201a456f843b15b901a603484810dda101c5a083c916292c8e382833d077d2bce2b792bf0ad2142c4fac71913ea2bcc5788ae90c7222f24fac55d00d22c8431c8b2293cb1b044fa89e4842b0854799960507051fe6acf85252ac510162028d430a2e282a0f7c1ef03ea2e8227ac94109e907463fc80de82d306ac0d381d102d12f1621493d3041e28ac23683dc958b02acae985d4866f204419b483b9f062b122f9c7e50ec6096402d85f310752e9e01d8900810f021c977445f88be0a8a5d2c6bb01aa0ddc391460b8c6a2cbc30585a097433e0432a4b95873a3e6c0dc80d70861030e061954e972705cca2885a0971f14cc97147218e424d9232ac6570caa036a5bfc3051e4d2dae1a08be896d31b0c1a0873d8e7a299a3a4c4ab0e912d765ae8cd30d5a33b25aec6af0d6237721f9d2ed07e529962ac8a64966b10a497f4b2b81ae06e243ac87516552cc635685d8964b2cc42ac8b24965f18d422948c98c964d4421f88c886ff1aec1bf4b1fa246071a58ec3b90b952c3e05482389437550c77645d987921762501d1532a6d095e50d8256885f10bc5014b0b848e092400249b38c6618b432b9100921b1aec3078330838f09440e3890c846742cc11986e088bf0a7488480d501b2195c22f49ad935a26ca583d4b900a24724053844f018e52c2581cf9b0f1b511c3c64b0187ca3d321e1c01d0785235e2ba866685f70bec56b488d8bae223246acf0111aa157446b4aff832e0cb24f3c05108ad0f0e01683c32c5d08be11789e7006924c6340946905091bf636089310df9239647285090a3e350a1bac6bb06ea468a169c2db05a618ba57ec6a30d42375257ac2470bbd1f862d18a208a0f1f8428345db8b4a176a577c479041d01360268b0a95a72b4c58545eb99ce17ac67241ed8c9607b2576ca7d0ab629fa575c291035a06d2573d3951ded2b5eae98400873357941cc930c95a7156c5944ad19af2158c6d1416f88f2163a04ec09d02de38aa1b1d04106c507de0fb856d017a2322513c033144d29ae8e690c90fcd298e8ac82ca94c3156c5864a55abaa514a3ded6110f7921ee12882868bb316942ec93050b79146e50e855f07f6380428d887a92c336fc4b08d02943b2874a4a8db48b6316c44f3c0ff13cd28ae06280c70cc1289e2d88a02943b3714a448dc089db001c2764a1b943628746d943d387a62c22165c28f05960a2a510c63305aa18b250ec3a3074e361a50dc3a5074e35c2241d09f0905285e2af899294234e543d54a0d8a8a393c2a54a03abb218b24ffc03113fd25764cc8561132125361748fa90069146e31e8dfa8a0b146c4a689710a0a2572002c29d000927fe2168f9a92a31f2c02d87e512a21d8a4fec9930ab6) (ReplayFast.packedGroup 6 0xf2409f85dd0c6e08d449841d598aa319463e8b8b19460e941e487cd0faa16943ec87a90bba211c2044177834a0be403486c1026e0ef42a382c103aa4e2c7b081770692285450f83a3140d075603486c1077a151c1608843069218441f48b9311223c4a0d2c069090e1594421834913f904ee0fc86bd0a6e06944b9843900960a040ea8751027500961b786bb28be195c12483750049275631e813e939f1ecc29e876709262b9c2c7407d83f214dc0d28973006201f409d49bf85f2121c1b785750eca1c1c1c181fb0b364e2403d8266923f0f4454844878a5e121a424cb7d29f502de05b867f0be207e429e87b308d6128452a856516451e5e1ae82df127d17c63cb85f10f430cf44c547978be226223a1c2f705e215ac06d461194fa158c53d451786860d2428b8c248be30d0c2eac3491519128607e84a0891300bc15143f185ee0bc443480da816f02dc03486c10e8617f42f88488816f0fc405b86510c22074c43485d50aea178a2eac1f90ba9184617c8869073e175636f8382816f02dc0e983f10baa14f433f45d58baa19e42288479137d17560fc83830b4221a416d87970f6d02de17c83f10cfe175449f87b310d202da2eac67f01560be41f8806913ca1484281848704ce21244e784af196607cc0fd80bd21660022290c63721590fc61f881d303f219fc29e87b309261edc43481df0f41074ea3981d3069627521f8c2f907e2105648f89fe87e30be4034852103f224fc1ae85d508021844281867f082a32cc96e812317ba0fc45604bdda23620a4090892d03860efa308c2f9127e0d748c2867f0a7a078441286111e022fca5e5c33d1581148617c806913ca2f2c5ec85030a42121c13384af06fa32ca290c6c10a421d0a5ecc35d10491486360852097970be44ffc6810b3a0e0a133c4d50f12099c269491f88021a04249870c84f712bc4ff4031806209ea258c559123d01ae258806a901f0ed44074b9f86de52ba221c0d9088504fe351813e9717319465183d112252d860fa8382882b12bc17c86810b32284426a421d95422e2c20a821d16c215745b244158e4200ec14a8c35082a30e25c5cbd90aba2f725b9c30106062dca1b1c4af06c60bca055cfa128a205cc76080ab25de0cda5b5c38117d12b1631e9370943b51745b549d981fa57424dfc68310d2178a4a5cf9f273523a647485092b8124a66bb8d991b223484a788d8a90072a5c2898a908f4f1a6c40184d48ed74c0497782ef0a911d9e9a082c88be71d9c63c451d82463e92234cd050a4a33e21cdcbb3068e31f21c9ca1d0a3e11621c4d24306cf0e6c31640dd8d2a03721a8c723129624a219ac9bf15410a7e8838351053e00bc19a406980d20d9c95f838908d21b0403492bf016a0d9c1b7945f0eca0e4c1c4851d0a062e541c188650be6435a28ec4fb1a76449cae3826f28dd0e26034836728be0dbc95f8389072601a405a85030d8214746158b948a3b13ec69d851d173d0e4e03492bf016a0d9c2b7945f06de1e9c3b583928f4f24fc45543898ed60f5a0c7c4ad0766063c428436780d20e2405a85030f4e0d9c5ca485187760ecc42847a7a57e02d41b383890a0601a42f988650f4d223614081a890cb327477b45f3895a0b44af285c98766134a1b3c38906ce02d428192bf00d22b1427888aa87272f2c0344389816a1b041c4886509f50e26a6a80b506ce140c1c482f905ee27648d24389a57e17cc05a80690a060d9c1c481f929ae0bf417a824d066646943db84930d8e4b7c0a88f9b0b1d0e261c981a5071217221b3c367016a140c034888d17162e562789550971702d4446836700d22dee16488aa95f307cc7cc488d86ce02d428192bf00d240e4658888d0f4e1bbe25786ee93bf277c28785251a8d277e5c58d54911b0b4462c94cd1ded0d9e1b394d512ce01a405a85030872219636082c10aca223221cc1f90b4211ac25080fd0286028c1424367a9aa01a495f80b50a062be40fc85a10f6e11ac2a9815102b22fdc1ce843906ce1bcc40f476b859e0be43b54297ab7610e20eac7b30206276205ac1d5257e01a405a829708d30dbc35d945f059e1c8a14bd2bf016a075416f85010d82277c0ea837b16f64afc0348297172a0b2416180b503aa173423484af10ca154cb0b4b7b852e0754034850107ae0d7441294b2816b075403482f9016a0dbc1eb40b583aa0be4644806903aa0a5c17c8b95257e0b2428085cd016a0be45bd838e97970dec1ebc5c70532003a14bc1d5257e01a45e5829707ad2f2e03492bf03aa2e5456282df0a021b044ef8069257e07545ca8ac505f23222562c7b32682040c94c846b28be1284b0482f918ce24f614c833287af0dbca2f82cf0ed60be4a3783d690cb41042ab43d7801e171a19bc5a10a5e569a179c40725dd09665b182590696216216cc259068e210a0eacb95257e01a4360893d05e60dbc35d876507060f5c0ea82d910d61c8c28e83370b0e13c427992e7065a0c1c12642d986de0e0c0ea945f0d760b242ce86830e460b64007802485e74afc49e850105e62b143c8881b0de254341b488652a2218ec337834913592b161798967191127d635e84ad09e603740bd42f3927a2e5495f806905920b0c56284690a024afc5628069172a24f416482c3080e2f2c97783a10b360e0c1ae882505e511a64fa846896f7154c3d84ac580d2)) (q (ReplayFast.packedGroup 6 0x1594257805f1dda103c2f5850317f24c041d0934e8bd74dd440a88130fda186c2f5446388c61594476446395421b449ba8815151e1e0445c84628b9f145c19e838d08521f1c2b28a8f06c223b4412451780760e34327851726ea205440990ab0b9e0f045f693d517dd0f063f687cf078230b4550871d183d173e9ba88150d3e2aec53b95990b9e088461145178a06159428b87011dee13f4a6485130f6627aa327c38d08521f1c2b287010c9e29da380c89509f9193e9ba8815155e173e3e78a8d0b9e4f1201dc03b0bfb1f64a5e8a8c81d7125437f91a50c6e140c856403b871a0be42fe864f0e020cf4550814b095e017c776840f25ca1a0c31b94c901d600ec10c828e9077200c2818add26020e8497c4803a8ee2a7a380c5fd0c9e0e3417c8a770ec212bc55d805f1dda103c97286830c6e42cc22487010075193e17c8365071917f632785fd0fb30d0419e8a5a8bfb0e3432785fd10f6157c3ec87d3103606449ba47d9871a06646658a1d16ed193e1c686d105f2193c21487d90fc30cf43e3814a8fb30e3436882f90c9e1f5621487610f8f3bdc0cc850329a1193e43486ff0ad6179432793be8f532a3c14a8a748f1f18dc29c4199895e10a40cc8f9b074200bc3f085ba8e932a3c5468a99153e2a5c18287488ef712545b592d08ea31254325934b0aea15cc12182f501b51cce24a80c188520302326c56b0dfe10a42b2864d0c9e151c30546ff892a15ac9b382430d020f7421085e28cff19fc55a46db94ca299a36bca7f0ab22a0233fc559156517f621482228bd71ccc61f438d8b6e0e322f2c1f317c5148e3d9847b0cee1e5c36b438d8a460e3419e8aac8a470e34549451d80ae48b409944c59dce25aa1c6c4c50a3a0cf456086c30ad20e32262c501151a1a9428e8aa7016e08642918aa10b4e4d943e687eb098a2a6ca938238898b15a42628a8e8a4714745538a8d06862624291834114b654342b781f90f6614f42b9857514aa0fc443884a08a3b14742eec5e5153e0cf455c451d8bba0cf433f834913160d1c3688419016e0864554851d0b4a2ae228ec2370a3a1c12087c10f2891177654f8a8d016e086498487cd0e662a3a1b3c69506cd14ae123911e8a47158c54a44c595324d7c53a44b1868e275a243cc5b068e2e6a0b9d5c7224e093205bc173016e32221cbcbbb068e32320b9c0b700d205cca8942e79eea0cf417341738a0205cc0908069072e05cc28180b72a1a121c6008d7f19fa08842d28237024612c4a6a92f11af5121e05b950d150205cc28180b704425354a8e8941107616942a792f0872f149411c4173824201a43e38121016e0e5c0b994d50ac210e427a88150d8a1a8c2bc878e872f05cc05b8397090e36046bf94a9102a10e4a6a4487872e05cc05b951d06d24e1454088150442278a1cbc173072e048417c80b7111e19b4a75439782e602dc1cb834913310e5e2b0839685cf002c2f54121816e01a4a8984870242149405b8134824313140b98487024202dc173833d1a3a330c28993411ae5131605b82530831121e24385fd001613f2243c0b72a2205cc0908253016e4dd440a841908731f3c27a8a7b0783070c46393c4872f0d244c842e78692284a0b9c0b72a190486a6a80b780d202dc0b9812105ce0e5c1b7945f127e0b3c17f810301f61ecc8d28239077a4c3c054439785ce04840b981f9016e01a41e087b308d60e5c21c8bf70fee163a21cc53d14223e921cbc53d072e1cfa1e0c12105b10b9e0908173016e01a4173836f0aea517c49f86db0cf20bf4015801d005200b404283c121ce2c3a173c12102e602dc03482d903f21ecc29e84930f6e05640aa8c67272a163a09dc1f902b214dc3db91a4824305cc05b800b00d210e409d836f0aea15a4a2f8765127e087431b82df05e2036c49987b309420b9c09183bf02422284338892d03861ffa09dc17300d210e405b813b090e1f2c03480b702e610e409d8487108613141ae861104422542262c17300d210e405b813b090e210c49f82df0c221f943b1805b04421312243c1f90f6614f423584a103520b9c0aa8a110b1d10e60b980b7001601a417c9039127e0d741b789cf00fa210c3e582c30c221f943b1822126121f3485586d682e705cc20443e987d20efa204c3e9131206961a58a5a82e705cc05b84090349009601280da88130dbc10e87650ad215d42b783bf0692009441c80da843b07ec3af41a5843a0d244d2821d069201a44cd821d0692069405b8987115608840059375102a1f3c1d1d30913390876553898900d202dc00581a5153a2a5cb1f881510361f3c3ef80b7152e05cc005821d18c2311454f839f8b4a54ea10ec91f153d0756421834902ef21644c94173816e002c03481770ad2517c0ab863702e6019410e8347069226dc2ae89b082e702dc0bb87070aea055c1b7829f28be15a42b780690d820be44df838302e6166c1cf82c111a905de05b806902ee0754a59806507460fa61a3834913090e8e005880326ea29d454f88150f9e247caca425996c61dec28485231ee50756243825882ef02dc005806905f206940bb81d506eb2a74140c349133507560ea8349134a22ac9ba899d102a16943e785bd0442272c1e889cc83ab1b040ea86ff0a2614ac4ed41d5858601a40ea9375077e2a5c54f8815103616943e787df0b76247c1d08c4525de) (q (ReplayFast.packedGroup 6 0x4722039c1430b6e0dfc5538a8b0442159400585b70ec60ba41588da50d46566403987331b8101ce005807285632c6c1588ae480e737140398dba86ff07e43d993410a7a11ac398821f0aea01d210fc1f917ee163c1998155111905ce1b787290e0e05cc16941438286087c2ee42d386de1d9486b858705a61d941bf8587060e2044199421f8286087c205437f8eca0dfc2c3421f8286087c281934100164c0497887f90742048c2f5834727be1f5c3b98a590442073c234850f170d10e618386bb22462e7a10fc1430816002c10f9375102a050c25786e9068e14dc52c421f8286087c205c6db068e54aa10fc143043e0bae52c834714e9087e25793410016087c39481430b6e08b405b82e928be18dc11c836f0d7612bc9a0800b05d6102c1168a9b28561214819903107c6066a205c53704421ffc819867105be066a175c5b7045a02dc551834704422ebc351865e843f087c40a8537154d09f60a0858882870bac13e94ff0a061b0469d81590282050c2bb857b01b50bae13e843929fe002c9ba88150f9e1a7c12982eb0a56052c2c98221081619262af8a7c8b275354acc85bd1202168c2148a2085d7002c129814b081653549ba8813215620543e7869f0abe2bec53e82eb044218dcacc85bd0b2624022c4c36f0e1e07d43af443984fa53fc13e800b009a1aec394945f06de1d9431b857f0e4a0e0c0fa865504de56e444c8c471f3608642078ba684fb4d0421c827d0b121b441298f410ab2143c58645898da2140c978812f095e1e2498086ef1dee0ccc123864884fb16dc9a0858904fa277a2c4d3410d0a277a21cc589087254ac0059375102a1f3c36b822126122cb42ac8b20887316249a084390dd3002c9ba88150f9e54340cc8aa100be1eac207883a8873002c9ba8815095e14dc3e786d104a6106421c81990dd240e46cd92d300be2a12374d37510361bc416f82f9150e4c9c33b8c11090a2ff22c4d3410b1221e413ed45f06de1d9486b858707060ccc0aa837f05f2091c13e826f109e0c2405b8131045d16262db93410d0a162455346858d760dbc3b2874b0afe02dc39282e90336311c12387948b132a2c257800b0a6e205410fc6c50d462c6a081c10301b6124c17f403d8b6e16246388c7d16e2244c1d386a3043e00f22c4c34716b62e645d58bb305630e9c2c440e984420ac407487590d0a51b21bcc5a306f11626351803c8a6f1f3c0e195172789015629b80550b1114ae183852a8dcf45c41ee45099692142479b465f8d8a566440a86db0f9e0664536464f852a416230dd49315411446288834b068e27820cdc3830336065c03d8715066117ae46f86e685171ba4145879b0df1020e041834b06922db22eec059068e052a213c0d501ae198a1d7c15503e105d61d7942d084e05d22cfd34b01ce078421f44fd82960d2450b899887e327f41a48926871b2bbc3164379a6ea206c378882527a60d7431b859f07050b4e3fb838283ef0784169837883470dcc1b8868a8077177401d40739eee4e1201dc1a300e60cf401d81f7154e0e343fc85792a550e361c688690a060d0c19e856f07e2276c28984fc87e315bc3d981f90aea15cc24b83f0834701cc19e86a5071a07dc0d186c5102a1f3c3f6952b095e06645508f9507424bbc776840f0f524ae20d1c073067a068c35286c5102a15a42b7874883ef01cc19e814b034601cc19e8569124d068e039833d00762a9a039c1f700e6068a231c4291ded01ce0398ab4834707dc33f81f70bd6118c30d8ab5157629dc5468221034615e4558461b871a15e40cc87d30a1659322f5c1f70ec1148e21485790a2f1eac2e941f7871a07dc28b81f90a7a1ecc235849708c615bc2ba886907e30fc413887b688c700ec56043f18aea19ac1f8893e83ef07dc43944518a7a1ecca648ef683ef00ec2b48bcb1861015624a92d108a207da01dc463067a00ec02a952a88c7015401d867e80e7149427e405580e60154281838d08c61a7c291833d154217ac0fc87b325a211ec6cf8aa28bd7148c19e83431311148e02a838d0a2e140c0fc92d100e6118c3d9847b0d3e2af4252863b157501ce02a8503071a21a43bd8523067a13f45518073153d148e1c680550a0621a43bd84fd157a01cc55c4517aa462a3202ac52300aa0cf4231803b0d3e1b441c68aa11f2a0e8439f85eb0a2e216c0e9853d1269145e02a833d0a462a842f58517154517ae45c81608a4701541a1833d06824dd440990ab10361bc41c6846310d2296c34f82691546148c4c440558c36118c1c685eb00aa074c0fc853d25a2555c42d45eb88c6186c28b9375102642ac40d86f10d3e17aa30dc4630b6e186c0e9822d0a7a50ac819461b871a118c4349375102642ac40d86f10d3e09a42f5cabd151a148ca9145cf924e0d1c4924517871a4dd440a82f9092a539c31b91310a720d74550893f13e5118e01d83c190e60cf4493426985f212543408be90c6e1794281955d226105869ba881b0de220543f6869f2b3218ec99381610cde09a432f405597022a8201dc03b071a16dc23183c1067a173c5508517095e017c776840f0bd6140c98094c915e601547c245cf871a10a43f04517867a052a1e0c03b0a2e1d841e085031dee4c0427e8bcd081e0e84292934f19b90f0601d9375102a0f0453b45178faa0e32231c03b0a2e0cf42e78aa108c6) (ReplayFast.packedGroup 6 0x3fe018824702d607e41589645007a094c188834f0ef21cdc3ba91510eee1eb411785b7000e164412983110ab6158c05782b701fe092412080d70cc2402c5a28b530c7a2d3a120c635261a400416b900508e21c943308ff5201611dc5a740ff9fe247b47f980ff07b2400416b9005289e116c8058e1f1c3a18fc12042b78b6e095c15b422f8b6e001c6e38db91b8634d431e822e86130ac42c7422f9b7231bc606822f1b450ade2b18ad11b1a318c67f84a928820ada15cc22122f90ade2d283031e8507fe2db800703fe389470e8c1d1a2616943538303046e130c7a14247807a00c411dc13d1f1d08be1108b308327064c44e41ff9446370a0d3c2190a9d066e1ea82b908a9064e3fe81e6806316dc1bf803082c305543c54031807a00c40b082f9207219b49a0841d25a60154a984161806204c401e816b04a60c441a7877522a21ddc3d681610326066c35d945f06de1d9413e826f065e2e9448c85868337107432c8225086e04c420e82530b6e0c4400395310a9a24641cc909305ae4254212842105de07fc1238333209a1c9411d82b720dd064e0b080310b6e066ca2f836f0eca09f41378333065a161c0c98ae683370c240b0c031025e04c401e8161034e16c4117862b0335069e20e81a72a61066e1238b9e806300c417c866d03350fbe21f83c32ba619ea1e1c43f01b652341ee419b85f240e49ad8c68806300f420e85b7006205ac1298311069e1ddc3d683c3086e17ec0cd935b000e196411283d9212616142a692ef05ae0e8493f8b4a878700c418486bb28be0dbc3b2827d04de0cbc44c84330666049c2ab8586861300f420e85b706110e9e0dc805480630e9c17c903902ae00c463443a782c20e9c0cdd35b06de1d940cd858721ae0554427419b8eca0dbc35d85fb25e215fc392819a874f05849ad8585074710a43cf90cb07b90c2632c849d000e089484c82758906381c4a98d6884d312bc1f781c2840b169c11084af1dda2b342078303052a16fca4141c3a7a6005c96b879f03b60fe20d3c3ef1789069635d81ec833335e41e48d8c82c3107401e9514806314ac2568533171e00c40d34055895e366a01ec03d00aa017e41c834910dd015602a85b7007a00740158231016e0f0c02f93410192026c2db8c670472144c444405f8b6e00740158231016e0f0c9a087b308f6032404d8c6728be0dbc31b85b7003a00ac11880b726ce222400586a30d8a205440d88130de21efc3378275154614dc46d405580aa00f42db801d005608c41e180b680ab00f49a0935d26e500f602f803d07e2017c0b0803d00aa1594102416180be00f41f880550aca015402f803d02c20d2453a800b0ad2520440a87ed10862a9c54781991542210c14a871d2b262a8c31b86fe833315a400586c10c9a20941ae8bc52c2a1a5493e92d682c315a44d289871312002c9ba88150f9e08840e193090991017e01e805516f6017c18483490349017e184834914ea00f402a802506120d2416483a30016520440a87ed00be0efc0cc8aa102c22a8c17c84950f1e1a020b0c71d02c106661df800b004a0b24a408813215609a4551949d153d017e00580250592520440a87ed0f9e017c10c9309153d017e00580b703322a8402f87ab081e51dc5f092b887470c241a48aa6861300f421e8309007a261c0059375102a1f3c4c4822107450c2601e8055004a0c221a6c4af2a1602dc24a83b713ce02e2012c56f28be0dbc3b28575043a235c0124309807a269202ac055007a13f202ac0552a5600f41a489990ab2265a159c9dd06962d9a10fcc8329f2321202ac03d0d82015435d836f0afe15e42e9802706620c240a1c549056503a607489c706962d52074c3470692269a02ac0550a0600f45ca4055807a002c02a80e926ea20543e781990286261c1a48a748287002c9ba8815095e14dc550805f1dda103c40140e9807a2a9c1a489a480ab00f400585b7016e08643a5950b0d3a08c401781330b2a4bba01ec055007a050c2e780e183f21ecc9a0853d08d61edc0aa80750b1d00f60a185b700aa08b405b8565028e00f4060c8ed068e142201ec14303f216dc02a822d016e051c17485690aca10dc2c8816b001600f49ba839f01d6205416f80c1068e038452c40c1a6ea206c3788aa30cee4c9c23d80c1154103860748221038603847f741478a7a118c228407385d21cca02ac14300e601542818141856207e48d2846b043e05640a08973120a051a087c503056207e42d0887d091e125c0a084ce80ab01cc0a182b10b6e0dfc005810f26ea205440d8aed124e1f3c37893c507421e3402a938d073e0b7c1a6439f80162f6449f434d8cee422c07442b186de1d942ba8725127d043e03985b702860dfc569405580aa0be424a95a7127e17dca7340738b6e050c1bf81f900e6140c8d285670ad61c9449f836b0c6a241405b810f103d01ce0a185690a9a16dc1bf825302d6002c18880730d3e4dd440a881b0fda1bc4158834d10861ddc07582e90f5a2a8c1bc8aa1114a3e521bcd37510361bc441280c106ba11ec4bf893e8563002c9ba88150f9e07e434f85650b6e0dfc158861101d629e41cf83a71cfe2a1c54283790b750e7e9ba881b0fbe301c605839f18110ac60059375102a1f3c34f85b706fe08840e193c52b3216f498483a1098e168c3f28b050852440c9b78a210042))))) (q (q (q (ReplayFast.packedGroup 6 0x40038c9919361494a7c8c94800f001c09e8001037607069a084bc8377121400081bb03920d240e08a3e8393000459e4007827a000424280071baa376c6ec81c18a4a53e2003c665000e1214a208b3f094a18f459b41bb948a0d2470b41b38b564f4a0cfc4af26021e241d9862b0f4d066e14a905c820f041cad585c4830f18f4388412d895e16ac3ce827b072a18aa095d5e9064a008401793cc821b0934270812c81db2bfc1c14063800212f2020d0ef2942546a01ec659044a4134131825d1d86432432c822520dd000609e803d115200f409e8aa500c601040c3813d000200f42db82390aea1d94a2f836f03f215bc11695af127e01d461082cf1e0e1a343d9812b1d0203d481880ed07d6066c8174063807a04f40318aa481e304ac8104063830e010409e8001007a043409d82052b5e16dc11681f901e2018a086c041030e000409d8001030e00f409e80410b6e03c408641558fee40e2086c22f03fe087453840f183f214f43d987b708d60554633858f028e4e52031c0ed04461f8c03183d5205d03b612b83bd2055018e0318fef0cca164421b83650446539405584950bc60dec31490310382076c8139019106a03b422e82bf09150106020803d000204f4538860115c5010609e803d154a03c40c3813d000200f45998f8f02e656bc2db822d02d6010426e81590a663e5c0dd8fcd054e04340e4871f0e5615640d9404196a656bca989515151229c45668561095e073429b88a711462c645a588290b4e12ec14a95910e42468411b82e105c601040508645033d07360e192d70d2e1a3c0e6421d96a609545a24215a7a610a434a868f042a18c2078c03d027a3e3c01e813d154a03c401e813d000256bc5388a89159a2d2c25d82e5169d03c601e813d0002061c2db95af045a087435d836f26820b4c25780f104ea2b9c1ff9030843b087409195312a2a4d6c1d1421d9ea654c4a8a934104d1061e09e803d030e2a92102c5b7057906365e0855f1751061e0c3813d000200f45384187827a00f41a289a2830732441a28a3a82fb157c636417b8c922a020b8c00307ca0aac7ad40b381660aea0b1c02f060e2432000c03d000204f445440f1a5ae154c0ed81270661029617c960125c901e6a2f836f0eca0d42025c7650b0d00c62a48ae680030004025813d007a0f4c01e803100f21594018803d00f20f9c2db856b0ace02941b5863501b607ec43f40a5843a159c06d872504920e0c5ba802f003e029c118859d0dd6115a03cc5b71f1e445c2a294ff096a15e43e28901009a214c7cd840f2a09012e00080f1001200c401e817105920f3c012804b05f20bec57c83c301b2163a025c5b7079e00941128007169e2d4c166804b06ba0dac1b686d50c6a20a4415882d02f61fb43ee86f10ce20b7cad482350bb6386c60c871d1a1d012e01285b7000e2d4c1668b4f044a1964129831109da012c57c807903b63fa2025c5b7079e009432c84ed000e2d4c1668b4f044a094c18881bd1fd201e4052801f02c601ec025407985be582c338906710020d4c3a287dd1a1e33ec03c8d0682f707ec19b41718b6e00c41b18567004a05c417c86ff05f62be41e195e704922dd4017801f0462280a0b8c5b7007a00c42b284af06c60094112800716a60b340b8835d06d60db436a8635105214e45508537183505c62b3821d02e22be440695a882e3159c3a140f1800200c401e80f1027a54c4552857902e2174a078c13d007a03c4a9841719696081454440f1800200c401e89a300c21af401e8aa5169612bc2db858b0e962a245668221040a0a549788f4d09e605c47c84061895e09042a487890f3e02048a98060800300c401e8001004a03c47c794ff222e15e42a240f18062009401e813d2a62148ca8a4001806200f42db8001047604f403640ab818e108c24783dc80db0f9c1c283d30aca04dc2a382c10c9a001c7b74001807a00c4123817b0002002629d9116800300c401e82c9001202ac2db806d000102ae17c84950d0217941c180670bee12bc21492d71dda55c493e80f1025100061648007014602941bd800115ea2262052c06703f6454c37295a880cf0e0c7cc836b0c6a0cdc373400185ee0e04053915300ce000487b84d8800300040c68187030640240be8f4a814712bc96b8bc508c6166c93e868f2c2a085418d406d85920edc03682f9092a110434080a50bca3e6405e406d803e012c34886950d322c2caf6404b876e1e2405c80510b32115a004c3cf095e16dc133804b00120be42cc8682801316dc1e78009009f08c4262802f02664bba025c3cf2a16007c2db84af04ce3e6c00482f9009e4bbc025828510ce02ac2f2862507060c9c036404f85f2542c0be804f050a02ac2f280a3025102ae12482f90cf610042ce8f990d8d01b634d862f063e17941c140098b6e0f3c25782670a06159c0558b4f000e0a2c58588670b461d0c147800900da2ffc13f8c0482f700f4018813d048e0a6c35e84ad2a62545421484f11f363bb40bd84f305d2007cb0a838706fa04a4482921f08a50a6ea9895150852145a123c13d134503fe11080fe848349f40ef805481ff179c2ec4073874a0a6c1e84031806200f40399645115101ce09e8031007a25c42ac896326ba4dda018c2472c8a00c401e82b100fa03fc17c893f20720dac3a78b090b6e0adc1e9807307dd) (ReplayFast.packedGroup 6 0x2f120c2c00b1bc21b1440d87df040a01a411482270306158449441838b560e342168035161600140a8882082fb091c41f834902f905d600380b5027e002c2928de10d8a204c3df90ab102a1db409e8561030606140ba8daa831b56ac227417582ea06345508cab12b6327a0c2c1851b1506361da890902ea524410c822908de048c0e78b691a2106166bb95cb1af9060e2b08549030606ec6d5418398c20d2450c413f801614946f086c510261efc855881b0fbe000470a8e0d1bae53c488d95cb079215840c28e1106ba37b46c28235001e04fa0aec6bd05f2259c972868308da0574a5684b70b5a080c27380a482bb08a435e88270c5611940ae95e7066102d605a813d1665055e95881b8822f081408b40b5843e060c2bc818d016a04f40c180071952328410f857d04a631ec1ed850d07921c1c5f2817306de15fc0ab8549053e310482c40b58306087c2bc818d068a001c09e8b4f043e060c2be818d07b61c1c129813d02e60dbc2bf8157016a04e42a48a2d149627ec14f821b14a1060e09e81ff1549037625a86bd030627d427994ad01ba0e54321422f8d5208ba0ffc13d031a0d140ff8f8f027a4d044d141ff827a07fc7c7423787e607a49698054845f53f44be94f083ff04f40c683450392087c4d1825303d201540dc855325621ec20f4c36d054a0ccc9a183d6831b04f42ac81e903fe2edc117818c83ff04f40f4800701e22d3a0f4c13d14e204f4003952f169e08dc09e80010d7a2cf40ff951f2a2a54b42bb81e925c908de09e8237039304f40e4422f800e04f45ea87070d7615f425784110af204f45ac8b89000e2f540008bc906422f4c14a8bcf17620f6c28683c920b205cc2a4421b8792193a0ffd51f257e16ac232926b0452190c3498a2683d30294af38663129a0924adc418fa07231a2096d0b30c4e08fcaa9411785f24b9405286832ba211b409687b501fa0c9c14640f18e0e0be41b78322807b16acb104013876a045a003c13d0002001c1298013068e00f41598c8b17be102c0c781e919261aec2ee80f1191107a617283470c0e094c9ba932710362a8437886772aee120431b81b3090d063e28187f90a32060e0c79300807b001c00983470696094c000840b007a1aec2ee8c8913122a74078c041121100f61a381ff154d005e48480688027001c303813d0002004c0c18df71f1e094c332813d2a625454484803d0d760102009c0070c0e04f400084850abe03c40f48d830026303463782e5043619dc3ff875728860a444b085ab002d07a609e80070c0e121410f84af000203c454482e50cee1ffc3b68aa50436545456683b50e8e1362078c2530cca08b460b81e905ca40c41f180f0843f04f4a9740b597ca0d144e94041895e087a01ec253076a2424271926b236a00f2003c13d0002001c0208bc117722d9c1a489b9016a016209fc00b104a070c00b835d15a902d636d80b526822eb205ac4af0cca05545b38bc10d46144ca52881b0fbe2eec0f380b5177a2f0c2d5926b0d760e5411e879c816b144c35194a5102a1db431e813f008e1cf2020c0b50d7a08e40038665038208bc1b7876504fa15e42c180790e4a13f427a84650706214402093d6845f001c7a041efa68213c4281800b076a4f5c02085770af61c945ec8382838300046458349038228ca05ac239000e199409e823b045e517c1b78765016a15fc392838301da34ec54084fd10a62b1c0f783ed120103b607680b4845f001c11c813d045e34ec0f194a5102642ac026949d10a508be332823b0472002c003813d0b0a091c117800b2a2210645788d730c7a144c85642478a9204e40dd849d212e01844d6423b8472001c0008c8b069228cc11d84bd0d0a21d211dc239000e00046e580011bf21a8c28994a5102642aca4e8df28473001c09e80011bee08e411d85792a6108ee7058f8f1bfe18f4a98951527ae12b435386bd025a3bb45a5840f0b524de211cc007027a00046fb9531046f54541028f8e845f12bc1da84d929220ba417741758b560ed448494910452177c237817505dd078e35186a11b9903b635d945f06de1d942bf812d0e4a0814432826f01da01e205ac36f0eca012c86b81df2c2e3e62003c13d000e29c429281e300b21af436d84ad043a087c05a83b50b99087ea85953e843b00049a0806483c7000409e800714e2087420585dd0e7a0ba40f18a68843b001c09e8a7103fe29ca10ac1bb076a1524a488909045211bc10182ee832717b40c94205876a5244174876a83b716c401a8827077202ea003c485027a001c0ed945f0c6e1564102800b0a4a19bc4008817270a529459086a30af22c4a102d52f2a2a3e3c2bc82e903c712bc1da84390ed5076e0038485027a15642b081db2abe2a942928aa70cca4dd4a7c821f1036204c62f86f1215619bc970861a83b715842af813d03b60d240ff820503c636ec52687fb1b1d078e292800b223a206c0f186f111390816292800b090a0b0c362881b0de219bc37681e38016121440d86f10cee0b7c337881d0f9207fc292856110f208140f18596840b18dc1c1836b040a01a46ca91011135081631b8215169907fe292800b090a4dd440d86f10cee0b7c2929375103a1f244128f050b2d076e5a98b45090a1a9c0c341bb80d60f344268eb8800f04f40008007097a21d454e8b3d0d0a0a02003c485027a)) (q (ReplayFast.packedGroup 6 0x1f9a095c1c90082001c0748009092a03c43a0812b07ba04b489a8471075e178a095c00700120724074804101e21d040fc92d10a06046c09e82fd04862b5cad3893f0c6e2cd4095804917622f5c5e78ba9105e2e5a078c49508a611c4078812d127a178a096caf9127e0dac1e140f185fa1cb456b4041800e00240e480e901da04f41f38007039204f4074800901e2041c0aa812d0ace07fc06d8659044a0dac49f8613008104b607683d281e3041c0628a2b2b4e07fc11294ab008103b60aa81f90f6614f4235858f028e067c29387b7065224fa074c009027a268c53883451549039e06d849313750376af38382817b569c373405d8a5e0172013c3d50e360632004c007004e0022057c493100d009e3b385350aca0f4a004c00700120be457c80f125ca1a0c249849b017a036caf38249127e56a2004c009000e04f412985910622009c1f383d30ad20ba41ec81ff044a196403c816b03f20d3c3bc873715c62d1458c80af0792400a03cc547070a0b0409b8078804f04f405a802501ba0f3c01382f3044a0e3c0d68b4b168a2b345528a8906061fa2013c13d01ba0f3c2578b4f016a00942d58567072a1d0c57c802709b213541d0850315c62d1458c8b5315ee17b431e93712b7e1e9440040278266009c017803081bb02d4012813d076a0984009949124f2089432c82a300832b8c5a58b45159a2c640208a8880db1674a8d4009800e0004004964516790026003800100124e2c09b8025027a01b42a382c100f100260008009167902eea6d828e81570ac42d580ab178a2c2c1998308816b07e429e87b3037605042b384af033e1d0c250868f170624fa03cc2250cb23dc2030c5ed158901061e4819a80270ed4a4880250b5602ec0028031045203540138646800f004c0038041016a01e403085b30abe4d042e0407986963132030c4b1135d01060038013000202d4005800d00f21a8c2d9850f00821b1440a87ed01ba05cca2f806101d2144431b83350b52187414a8ac281bb00040038013016a003409e840b025a177202acb99068e3152020c0b5000e004c03c86a30016143c362881b0de20104a2f863705d62b84abb8a5e808315842ac813d000e004c05a8041000200342ee880500aa346a03ccb8d068e3122020c00b01cd00360068b908027004c0038ad88027004c07880070026010406e86bb06de09f403c85ab08ca270418381db0269010609e80070026010406e401381ba03b40ae813d01ba004c076c0ed016a001c09f8c550692283c2af93411a6d04fe07680b50016001c09e813f18a2313c31e90ad0a5214649a089d6827f03b405a8007069216e49a0898e81db037405a8007027a03b209cc6c510361bc428340ed81da157c69b8561042a3492076c5590abe158407681391a72349c1028d188273002c28790ad08b218f46a581ff1a4103b62fc86fb040a34ba073c2c302721b1440990ab01ce0a8462a40e781ce0d24628949d189d039e505949d14110376003800115b502d6003813d15c5010607685b880632c2c4108004800f02d4020803101ce001c9a085dc800f02d4020803102be001c06e813d01ce05cc09f415f8a2611d43fc413f872e177400087b903c6002c36288130f7e04fc1a38c752b9604b463f413f80021ee40f1800b0d8a204c3df8bad2b9604b45da40e785660d1c1a489b881bb2efc1a38c8e806304f406e803101e20574009c0f1002500c602080b50382010400080dd05f202d46458349146619b46fc800b1b9637cc2899375102642ac3df95cb1bca00c425e40dd808202d4003813d000237d464783491472037413e815e81bb37f4609800b1c1203749a08d09091a4e1440a88130fda42ac09f8e0307f64d8a06ece091bfa1a840058dcf0a264e1440d88130fbe1efca7895cb1c0637a40ff80690452089c0c140618d76192c0738321259a0ddc79984710aa2161a020c17d01ba018435d80b502ea05cc2af8b63081632240208ac925aa15e40ee4175800e037405a817d01060da4402817482fb037403080b5000e0004032817302ad037606e8061000e04f4078817d0af22c920bec0f102bf03b440540dd80c202d4003800101ba0be4336837481bb000459d4063858e2f42030c0b500c601840af85dd016a0374205415f800208742af8ba3068e31aa09fc5ab161619a4ae3406380c601840ae800716a2001c0318061016a04fc1b481ef101504fe0038b24822f10a47cd406380c6018405a9341014b00041ba4061816a01842ee813d014a018405a8117025b04b403492b12a1604fc0f483a6827f152409992f0825b12bc75c81cd046e152208bc0b500c2102a052c0b500c2000453483471539018609f813d00c2004ea8f82f925ca1a0c236801302be198cae995e704923cec0a795a88027259c11482f90d06472408b961f25ca547c0968013014a16ac217406180c602d4005852505861b1440990ab027e05f4018c13d05f201840c7803080c30be405a813d0002063c2a4846300c22904522895b147d05f6000887482eb157c304834718d9055e5e38347192d04fe00380b502ea020c09f858502ae01560aa805482af086c2d595d708524bda02ac80500aa055c0344175800e02d409f800b0a4a04f40ba817d030a150c419821b0a2a07fc24e9097212211fc1e48d76843720cc2af851b1b4222f46de41ff8b56) (q (ReplayFast.packedGroup 6 0x1400088f711820d1c4bc86b721521074027896480531a8ca634013800a004c0148f810082014c0164041819a032ca2f836f0cba0be449f402d800a00a47c08013027a033406580c90136198c63392e526da22a44438025925e00949a6847b0a5900a60098005005a00a400e802b000225dc11888d91256439c02083c912aa014e9a0807c808324bc04a809920b63c64154902e8027001406680cb00263e0402981590082517c1b785790cba585417c86830b8a431416894fe808301043a994fe80a700140098f81027a025c49780cd0196032404d809501323ea4a2f836f009619749ae82f90a0a0e0c0d8819700f6155a027c55f128d0106064935d18b1004e00280011125003e002800f027a004c020834b068e2102020c861068a23fa018c0bf019a128c065865d01924e1c00e8099005600c446288c31196234445f88bb115a1904242906280630bfc1158048802722cc41e8349119d003e09e80310026003c2b282c907e20f4a007c005005200740998031001e04f400280cd1f02032c33192e51f0203340658663008213ec2a5936108fa3dc2020c93711e100c6002800f1f02033406580c9017e517c1b7865d05f21a0c1c1859d03f9004e00280cb019a003c7c0866325ca04f4009805f00f1004e06680c90e11003e000800511ee0014000885706923a3a006c0532971002e2ee8f8e801314f441185df0b91001e29e81ba800b004c00380050276003c00580050012001c00982d90f66126c07382f50111002e003800d0012003c0098031000a002c08d849501e203043a0804f01d60e7c02080bc809f001c009800f00620024002811b01820b0c005805500c6173c1cd86c50dfe0f2440986370311010693883ae801f004c0028155000e07e4004800f0ad201d43d985ce801f001c009800d000a002407680c1001e0b62012c2c300b5003e0048005000e004c00680ed0082003c2e7400d800a001c0098009001a0094018c5750eca1c9a012c22d016e000408d800b0f3203ac2e7400d8002001400481570026001c006822d016e009401b800115fa529440990ab006215a42e740318f32527459b4025828e0382002c013000e001429583ab00f900160038013000a0be4341849b01cd001600380130562002401280b503f2013c03480670a06350447480050cb257f41c98d31052a4c3482e85d71199001611385ab00620014585815106d60bc40a794490355019e15882c3016a002c02dc6c5102642ac3b187e5293a016a027c00700260ac40048025058602d40fc800b0156013c281810f11ca34c42d0806588f6367a027c0070026009405582b100120106161800b0d8a20543f68041169a2d1c5678b5102922a2a020c2c300161b1440d86f10fbe0e7c16f804115c22d0c1f08b16808319c4993863d16810096003801305620024005800106fe00dc01282f9127e0d7407384010c6e44c459f40258002001c009837f0f960024000800700262cec000837f0562002c01b82c30d8a20543f6875d05d22a0c5658b3f166e05241bc8b388027001c00980250ade517c1b780fa8027001c0328565000e01940048013009e010405b92b12966002c0369375102a07543f684af069a14447cd91bb081e536419a852113550196004801307d201060278007008215ac2b385e306c9013e0048013000e013c0338565016e4ac4032806d8a061da412c40658002019405b92b1010652cc005937503aa205440d84af2a161fb43ef86f11f3618548dd806d040e226c2b390c71efa2dd2033c01300120fa4027c0070082159402080010012004c032800b101e09643608547010652cc28881ff0c7a0f12020c007000200240098065008201742e74041800200240098065101e173a009c0070012004c17c8af9008204843418a6b093602ba020c00725b6004e00380410aca001c004801300ce0104027800b0d820b042b38791102a206c3f687df0de201dc036805a80ef16ac97b820e80cf001c00480130082013c090800b0aca0b0c03388650a061e4440a881b0fda1f7c378807700db01b41a48a75152e2a7c55081e7029230ca036c987133a267c0a4843b13ed019e11385ab0ace2c2c0028743018a56a2027c12100021f2ca85804e8083002400983bf069222ba009c0070026159400380090d82004c02080670ad6159c39281ff0cb201b41c1836b0c6a21fa036c72503f60df406d824916ea122416e4067800e00240098041001616440dd83b50146140c97782c30f2201b43d5881b081e1f7c033807780ee17cc0528349193e3144a788aa0814b292450594f1149d019e1618503076a019c07c8349014a28ba07ccc7702722a82052c3492aae28a2033c5030f22206c3ef88150fda13040338ca70692283c52981e71499019e3c888132156206c37888150eda019c6b1867110be44c2033c06727aa2a82033c4af0692011c4ea9557148d004e003800900260b241f84013800e010400483f1076a004c13094b907e649c48ce806680830294004400f8852575a004c0070392002402086bb0aea15bc2b4945f06de03ec0fc893f00ea0b3c3d9810d001e03e419740fb8d76058ca37860e81d303ec272407b86fa01ea020c009000e03a409d8041000e03a409680e7001204ac17a8089027a0f9a044c7b30a7a02240b0810281cf2be449f836b01cd04b6020800705fa) (ReplayFast.packedGroup 6 0x2fc1c1410b8cf20e0a083d5a723be178206ec10300be02942b6856f137a037433e4103816a220a074c6370cf502d624a80b50ad215d49b3805f04bd02d602f87e2814b07e401940998d4e1ab46f1406380c61b8a02fcf8100be125405280990702029608182f9020616ac02f80a522f603d42e583b9014d0296081829900be02947c085ab092a578c08380db03be07842ba857108820ed408180e90b4202d419685470d7e0a5c0f8410785fa040e1b2805e81331794340405fa57e4bfc0818f810d06126c2d5810b0132017a081c10306f6017a081c5ab257e4cb4319406780ce226a07fd125007d00c60188ce880c705ac031407b82d601ea07dc295060a1abc2d486390292543c08f40d785f20e0c341867d06e60b6c07e868a80f71584009c0bb0066004c03d833b0686324203dc00113de28ea009c0bb00664ed4009833b147a01ec1b089f880f700cc00980bb06764ed451e8339137228d406b80fb146e16a44e8807b13f103ee05d8013067600cc36486b5144a28d43678a050792140c3478691067226e49da8a3d017228e4a3c85ed105620b43e086f1063a2b1451881c3142502e6364868f0066000417c877f0d06474407e80b9093d035e31b863d25ca28e2009c0330d921b3c35a8545006602ec4ee8001067e2d9c009877f0d921ad463a81450d1e32343678c4b02ca007c1e48fc30bce322cb1080f125b1004e01989dd01761b2435a8c75028a1b3c2818c8d276a324c6478c3b11fa20ac01f87c1058a01dc0098c7f079217b41208fc2817700cc00080d7017603fc07d8ce081ff000443140fb800202ec0198c2919721b2435a8ccd0d3a1a3c3488cdb276a338c361867f17d6039c0e18cd919ba190407f40f9800200eca8140f180660004abc85c502ce075c901812921de080205dc0d7006600fc078856100022ab405d809681e31584019803f01ae000404b93b5224a2ac45568ab70cfe2b042578aab0d922ae434785e7038608bc55d40d78002262a05dd2752c4100ce0008033131600cc05d89a30d92267406b899b0b4a263c2f38535132a0f2434e8fad132600044a28e19261a0c4c7e140d781ae00cc05d89a3131e1b244ce8535132a0f2434793b5134a3eb408389fd01e226845e2863d0bda196484940f1844610a43f140d7806602ec4d18fad02ed02ee00080330f422624019c0330a6a025a031c00103a657ec00081d300c5027e94d80ba806700cc04bc09706760d0c55240978002175455f403380023eb4364868f026e03c45558ab915622abc54683c9024a0d140198a5d1ed217b42f38abd156e0be43bf85c524061a0a019c0012b56007c38d83db07b24cbc06c80d70066059c128809f012e05e438983f51c7503c603b833b152e0cec07883c9153d03c60a28fad0d9e04dc000930d1c323cac2cd81811f1103b6000885a81d70fcc1da853d026201ac008d4b9014e530c008405180a20442026c295009902e636486cf0efe1a44506915322b202e2073c6c90d9e1a3c35a96210a89038637980bc81a32c641e48ae2819b0cf454e40cb8066008c11840c399ea33bc31c8cf2818316a4320807b852a0c1403d40498092071406080c31d8609ac81a40c384f209b474140c1a0de3a7c1399022817f11e436f95e6817b1a0c86485c6816b19ec02293b5049502ce09b8133022a134a057c42906c202d431b86310522444c8d58e6080b3000401d8848809b169ca3d8687023d00fe026880b007e18dc0a580b325ca0162026c03f015e013431e8852807f000401f84bd015e01343b080bd120205ec56386ab06c21ce205ec001015e0134a7f876129aa2b1c05ac6ab06c21b5441487811cc22bac8cf403f80021d84057804d0d5653fca6a817b158e0d8405a86d510521e04730919f007e0a440d681b5120102d6a6a94ff029602bc02680010ec218dc0d989010c76202c972833900b102ce00083390ec102be0a580010ec20cf49da8f8e8157080c413820c814b108c90792cc814712bc08b409d832a192c121409b888e42e40c5849d1dce0ef4226939925f902662358770812f0fdc04b8e4d0ba2397a04bc40307fa3ef204ac09d02e22c02044c0210e75021684989c52131020e2a6858480fb17dc0f0849b0b1901de0008a9100fa01dc571407d867a2aaa03bc0771522263c000833b155501e603c8c4880f70d8408f4079800232d419e833b1a8a280403bc6cf25e615042dc407180e2000403b4071868e00040384077997e2e5c19c8c5280c72e144e18b6e80bf017c04d86830cf611cc9c785c50eaa15ac2f1405f80be018a036c20b0231019e996867c80c7533c732953c80bf16ac04d805f00c6042c302406388ce1ed202fc46724d61d542b5957880b7000401d405584120a7499680d12bf9014e1048230809f140c1e34041a49a110c8804031844230ba016c4e121c90096061957a803f0f6c1ec80c70759004e05983d8801f57f4442400b959201a2002c02f003e08c2000c00f0026001406680cb019202fc9c380010276571c1b7816c80030014007802d002600740158001027a08ac005936700d222a2005c013004a04f40054025800a0334064935d0096163a000c005001e00b47c08013019a032c064809b0cba517c000964518ce22a4060802480030014007802d1f02032c066865d28be004c05f801d00020214018402d8026)))) (q (q (ReplayFast.packedGroup 6 0x2441a08093154a024419f809300e62622049c3470125024604f800f0122025c985898881230004048409f800202443608093001e040c4c440938126025e039800106720d144c540938672000455f4091957e00045fd408f8a1a0f1a046d2d900a1022e0008cd680cf192c033407b868e0cf45bc4079867a3352039d2f3261600fa032cc030175018689792b100c901469da805100ab29c40008aa506722afa028c0010bf9011e17e8b60808b15a401f4029801e268a00fc0730002023c0008051003e0114014807b0452007c046809125b201548e485011e1100a600f80010052005c030833d008d018601489110ab6242a028c029003e000401d807900a22444047800f108a156c2ae85591216241c003891480a30004047801f06860cf40288061000200ec03c8989012608a41138077003e022ca52851f0a4a23ac00480128127007c28080170d8a239c28f88ea80c3007c3508896805321b400f80010076024c02880290ad2007c0468091001e0cf442289171206518c46987850eb60abc01f8219002d00a600f800f067a211448e890328c61e1437888971242245c00f94a900ee00a4030851f121e241c3fd890a8127000400f8093011a024401d808f05f2028c48b92d925ca547c04b82d51e12417c224809e8147007c01d80510d4a0cf447a88e700be025c00985250d89023e00f808f06820cf4458408f811e22da04bc501003d023e00f8001068e2382039c001003e00ec039891680f723ec19e891c80a320540008781011e024402888e106b2238a03cc917003e01ce19e88f480a31e04a31801f067a240a023c8eb0ab623ba00fc01f114e1b3c2a08045801e20da00fc045003e1564445401f92de007c367404580a2229c43b80d70d9e011400fc03f0a7e007a022c0450002011c3678561007e14fc039800f109501ce25786cf0a6210a405192d7036e1ef2023c6cf01260244039886d28c61e143f880471292187c4a74047a8c61e142b0878710621fc43c1876f0126024429884af00f2260449d90430c42011c4bd40798126024430f891b062a255a039c0930122004c4ba896928c64d5430f404580e601144c1892300f2000448e4079811e0244182836106b61e1c41891a112b24d2447d833b10b901ce049809100e6004c4ba80b512d2518c3c287f10c46225a039c0730fe621b2039c0730ac22202039c0e7022e00fa028d3b5114d007e42a800f81660cec04b805100f200043bf86c90d661ad40b580b9003e0594550807b028a01cc6518be718aa310c1e482951f4e441c007407b98ee31f45ed80c1186d01ce03980b306762a7a039c0b3028a0cec0b5809700a201e405c8aa102221b2434e94fd10561f0427483c915210146064859101660cec04b816b0d9e014436493b50d1e1ad4073807301e201dcab280ff01d6047c03d8c5e81d7328c07585ed07922a8428a908c81ff158462b4073819202cc19d856118c10146059833b154602cc19d8a9d0192025c2c880ff01660cec04b800102d6386498680c90b221b3c2a28077090a04b40a28a9f151e01cc1e485a503260c145498fc115420f2c1308a9900a207ac90190cd025104b6059833b152d03ae651819318f901e603c80b30676296a059c16b017501e60b5833f017501ae2c086570e1d01962188f9a802301ac1f983b502624c04008403780b600dc03c8503016603ac5868b110aba019457440eb94c22bea059c03700f2140c28985550e322b6c032c0eb016500de01b8adf0a262c5201bc05b00f215a428180372602019409683b510c904b656d85131bb5019628180790ad200dc98084af25e21404032812d025e4694732856b0372155a096c40500be1bf2032c69f0a060194455403780f2140c28086c110fa0b0401b869f00be2394032c065234901e603c8013067a000485040798a4a01e2095c261160d02ce1da83f3079a015c059412580be00fa059c0b309b504861e68068823f12143548186813b4d4404e4007926e001a039c5e700e5046e2f6889c81331a8404c40298c0600a208cc9370375045e49b8804822b142c5ae41118a061b3c04b410f8d2a0e22086c001065501c60388b5e80f3143c03c40d7898200fa033c067257d02fe2d2863d105220ac41687cf0fba1bc427f93fb07be19ba009c0d719221b3c05f801281af043c5ef810d2a1a1404550800118520d0c4ee86c100b6322c1a0887b191a23cc0888c8f25ca0be4a9680d3100a4b64a8f824f0e6a146412880d721a2435418c411181f602d2086d50d00b6322ca95810d0029043e08a810f24d6044408ac05b1915044601f952b095e5434649850115420fcc75c87ab0a06103c9ba88150fda5364646410faa1a04361da803e820f000443d40b5800202d2081c0bf0d9d02d66568c3b016a0cf468540b598761b3c05f80b4819305ac00940bf8a7e00fa05ac9f900020cec656403180622fc2025c0c9009621a203ed2d500d101469b784af25de014496b405f817e15a405f80b501ba159c2b5962d0aca029402f86cd0d0619f403e838280bf029405f85650002017c2cc849b020629540194103a4b21df202fc0bf0ace017c8df40dd895e4b7a05fc0bf0cfa1a0c24d81030bee02941c140bf85f2043406e80bf02060294083867b03be16643db8032821b037405f805f084e05ba05fc1031842105461080a500be) (ReplayFast.packedGroup 6 0x8401d8078803300645934023ab1201da010c019004237c402f953080430074045801d00be0cf433f401d80323214643803b1902017ca954019803a1b3c2a08018803b040c00cc00f132d005e2f686031689004611480a2801b001401f85690d660f4a005c68f0db24f4a002c001000a006401a8023001a15bc00883c107e61fec0058089203d00460088019006a00140108023003a031c00b9105007d00760088035001a21a40028023004216041ee8473002d004601a800d10d2007400895450b01004600880fd05ee031432d828c802300640108035004600b4008829701fa040407b82f7001a08cc14281c7224613e427590b5287e13dc4b6402d804200642d781c701fa0bdc146401da5b212640ca400d8046006401a8005000200b400685ad003a170c01f8b0707e50076005803e801b0004434800d004600d40028575003a0dc41bd8635083e1d04127401d8032017c000802d004615d400680350b5a1a5443480050042007439190e30e4a03141ee893f0b323ae4023402d8032171c01a8019004600340108011007e0a5c4348037046600141d485010d8208a401685470ae615d400b860b0e4a03141b880a7036100b643481f9015600b40d0807f219224fc2b9870c805b01b4652401180fa0fcc08c82272b761334ade400d800200640028035004600341e0800b80fa242400583b5025500360118019006a0084958800d07e6015c09980c9099a0042006d12f0046006401a8021000a00b411583b90019008e0008019004616ac03e80050781011e00789fc804700640118227008e01cc27740478032008c0028021008e00b401a856f0b56082444d863700ce089c2f789b30c2e1b04039810701da01c40c885c5090a19d4223844b20c21d3478d4047803216acb108034804700d400c85ab2c4200642d58021000a015401180190b56011a02ac0190b5601544d984b90d26171202ac0350b6200647c085ab00421b0434d830b00da4ac4add89b525d601542b7806b12be152c0fa807f0125015600c8035004216ac34d830b2b764bac95880479366171400c80050042117c44d86df006a108c7c086c1088e00fc2ba8ba10e4a07ec49f887e806b00140008b2280474ac4016809f2b79008602c8035008e1aec348800510d20154010802309be1e3202dc53d0526134a02ac6bb10d2016402a8019006a01a402386b90d2200142ba878d0f6614f400484d304e2089c37981a880b31aec2f84055814a011a01ac019008e1aec35c868f000a21a402a81f303f607e41c081bd02ce17141da83b10772099409b91532c4600d402c8409044e0914142405983f607cc0588b2e80ab011c35d88690dba01441c182f705e215cc2ba80da808f1aec002804582b619fa00ec4790dc100660008012802f252c21a40058d8215a400b85790afe0014022935d003a192c36c80190cce011c2e985b50285007600b945f002700ec0668ab6800b005c02c857f0afa15e400b8569002602dc00e872500aa536c065800500b6018432a945f0076544a030c07f03ea04141c180750dba183408782b50341016e00b8013016e001477180cb116a011200ec013016e005c015801d0461004e2b4801326ba00fa009c05b0af201540308037002e0004173880900261b12030c57d0afe1c94214806103ea19ac32a80ce80c30e0c1b886df042d004e00b881b0de204340008569156e2ce419e8013192a046c56d405581f2005e2b48017007d006e0078064802f15a4360801700360154090401baa16005c9ae84af0ad2018497893011d720ecc2e1801b01123bb4203822b0afe10ac36c86dd0e4a226c1c1886b2201018603180178ad2009408b849d002e12bc03d886500c201bc977819d1dda5334054807680c312bc89792b100c22cac45a407ba4d609ec028801726ba089c03782ef25e101be00b85c326ba089c2bf806f000226cc1aa809708561c9414690d3070501be26883b50ad20e3c09380870d760762031c5690d8201562bc8548809301cc0078984805f19f42f486e0804b019c03d83b50766009434785c7009200bc45a8ee32562012e36c92e48093171c02f90c913b202f2017c0250d76017c35980550d761dfa012c07b076a0eec031802500024494434819505fa19f4341863701fa1dfca9f804900d229c2012c06700f60ed41dd80ad0766017c0258025116a15f40d685531dc606dc2f187bb016a08cc432802f023a19f4ae886830b46170c31b865305da03f4034833104a20a24339806f130a1b2c5e98b6f16b22e245b9935680df02545aa833b16ad009603d805f076a0094046404ba6ba012a031c3b3076a017c34a86992a8e12b406e84b30722132c2e3804b104e01bc5cf80e102d2018a05ac3b5076622d43ce811d1dc501ee033807b25de12bc77694ad0f764c042bc805f022e588493a854880f702d403d8001095a21a40ca82fd0172173434190e501fa0352064c0572a7d02e6a00807b81720dbc03d80c90b9a194438685c50d2a03f42d784d901ab1dfc80f40c9817201ec328805f00960dcc3d740b9816a017c385807b0216023205ac68f0b8901ee972805080ab015403981070ab201ec5b240b381aa03641b886532525028e58e8068813f44bc95884be812f089c88486df1135024e0898152803f007c9d0401988f21b7c00c40919b26301414a8cfe80e7)) (q (ReplayFast.packedGroup 6 0x4c9fd87df0fba20b440094790ce20d7416f893f000201d4032833b00f5004e0058007013a15a4006805f00d6029400f863d002612bc986801100ee027c03c8567002a168c1ca935d2a3e002400d401580ee005c02282e52126431c83540118016001c006805f00d601dc00b80a5003e18f43538481094900360058013013a001c0088ae6801702940038077001600342b4856f003201a402a803b007a01ac35684ab0606005400b82b90009002e0098077014a001c005805d0a5e1cfc00283a10bce4f7c3e6808500d2015402387eb0046227c035877b0069002e0038021092a01dc052800b000a026402380a701d2096c4be86d2804301dc052800b000a179c0358021008d002e00580128047179c010401f800e008c04e401380e601b4003809500264b6c0354013804a025404b801f006a01540578012803f009431d8027000a01a40128055003e0132013c007012a017c00a806a804b001c04b80238ad2011a00ac0070016025c2b4866503fe024c3328007012e15a432c8077002e02942b28027014e424a005c1170035001e005808d011600fc1da8015006a12bc975800700aa1eac052840f227e007e1b08013800200da005c055000a00f4003808b007e02340008037015e00d42d3804b00d1001e023803f011a12bc9ae808b000e00f4035800100e6003c036806500d20154174802f0026001411084af0afa4d7405285a50b7e1fbc0a4803500161d2c58f857f0e4a0a1a009d2eb121204bc413400780024ed40068007006a004c077808a8027001c01a864b00a2004c0f6868f11ba18b400694e7016617fc0a64013800e00d49a8864b00a2003417c801329ce02cc1218491042e23242cf81a321721a4401f82a52ab1001e01e8077000e015c017801f10d201440158061014a16a40068067004a001417c80a500460e8400d85e711f201041e58019095e4bbc0d380308047009400280a50bce1abc006806705f23d0c2dd84a70fae1dcc19d80650046048c0e78219050a01fc0ca808f0081008e9ad84d5009e0102003c02f003e0094002805105f2094c05286650442001c03b85e72b121f5c3b9830f0246008c02c86af292e129c26a84d926b6140c1d083c700f9008e0438023006d001e00f8025000d008e00282210b52012c00c805b0fa2008a02dc221052a0c0c3ac87830fde4b0c8a38b7f2c06564c38b80e3035e0d7c8c3404b84420c0c25785bf0f061fbc5bf82770e2d00c626984d9033a0a12017c30306020162015c02b00960142015c05100b60014052801f00ee179c069825104260844a628115214a237401a802b0b4a08d4891802f094e18dc95785db0fb61f3c3f693092b2600c418080a280b7547c26b401f801a00fa008c53d000d00362b4800d003e03cc008805f000e14f404b401f8022017c002800d006a02a42b480190cca01d403c856f00e202440008063060612ac110806f0b4e01ec35887f5292e18643ac8783082e0ab496196031e5a038c0e5801e801b192c0548569002200340558075034a01ec0f6856906ce0044347862d00b60cec03240aba6a21d42006d3510ea200342b481ec815315a42ae8018800b001459e4091800a0242018c0050061029e00280d0814b00145a240a3800a57c204fc0050331027600283ce812f00141e94095800a0f9a049c00504490236002953081170014a8a4087800a228a042c005115101f60028d0680f700146634079800a301203ac00518c501c60028d7880df001449c406d800a29c2035c005169d01a60028a8880cf001460a4063800a33fa030c00517e901660028cae80af00145f84055800a2b32023c00516a501160028b9c80830014607403d800a2a9201dc005163100de0028abe806b00145a5402d8bce01da002c001000900a6977801880271ae42bc809d03d900468678541001e14ec2b489fc800f03e401440058d82004c002801b00be001c08b81d8800f004c0928005806e00fc01a8501000e0014ae1881321560044550833d19e633c4a4e8cea802300140088013076a00d428088192b86204c855956902724f540164037800e00d42808005006e003c01d898915462a9ca3e8797264d00ee19e88192aae2b0201bcaa1067a2aea01ac0130022001c2fe8503006e046401f803b0aca21ca016c7c319dd004600885fd002601a4113822910d200d40ec4011807e001c00985fd00d208a402280110d2a16b44348689007a00b450d878c807b001c00985fd00d201dc2808005008a004432c85c30b5a0a0c49f835d230a128487591a5010a140c412803d018500b60fc81a102a64c441ce878c8023004c2e2817f25be41a45814007802617f47c085ab005a001c0348011000a16ac935817f0081011600781768023089c0088035801200ca003c02d0bfa004c2d580111f021b0401a807d000e0ed402e822708de001435f8412806b001401a8ac1007b0cf455340358026001401685ab0a02003c03b80350a06144c28f803b13d233248d28571037e07dc49f403b80ee147c3974035807600d4856403b8d3e1b1440990ab067a4b8443940358c6e06cc493402d802600fc01e81d8804302fca4e401d8bda01da00cc00100320f04022807700420074613870506920d1c4f6800716f1007600e860300420cf41df8005165201746398c390a260d8441240218076568200ec01d0032) (q (ReplayFast.packedGroup 4 0x13441d084c10a06004c3d18781003238f40018e391c6638fc021801b08c20c5c1ab923f03ca456a00cc30d1c9604247144015802a39b41868e36802b00047e3849d086e01cc00a80031e8e3d147a480df03a2006c1c584610dea08843c98a43147e006420d401580e60c347f68efb1fd6037c37a8793002a0b5a006c00d05ad007600386cf0a7e012400e80070d9e14fc0078986803b000400792d9003a001c367853f002226241da8007276a26844cd8221133a262c22289a48013001c9da8008803b001c367853f1f5a2572008c0070d9e14fc09e80110d924ed4348868f003a007c1c185c509b244cc28e808914c5007e0038011276a1b3c29f8fad002e0bdc00f9159010600a200fc00700221b243478691027a1b3c29f84d90b8a022428e82ca803b001c9da86cf0a7e3eb400b808080230044003401b939208844f84019803a03ea00bd125000d00264c6899d130e26944c580c1133d0016003800500120c4400892f324061dfa008d2f3009100160028fc70d9e1b2429886b32c21002697980ba800b3eb405280050066017c008801d14de0eec497951f00110016052802d00090056235941e8027103403b40118bea01da006c54d0379002e0399430800f001c005809d0aca002c00f80a5000e003402f806b0c7a01dc00b8011013e) (ReplayFast.packedGroup 3 0x700024c2c0194001807e001c0018011284e03d436780c50a7e487c000824f0091000e00386cf002214fc7d6801d2406000400780490efe26a424e809b076e000c02992290011000e00386cf0a7e003c0088fad003a012490180010efe263400b8fc702ce127421b89a90136250c4c4807314ae001423d84d1002a004c01c800b0dea1bdc3c9870300060c348f893cb1dfe3be40068efc8007001c367801109a2007423d853f2406001400b8a571f5a0124000877f1352026c24e84371f8e059c007898d1312250c00a80130072002c37b870301ca02840014013800e1b3c29f800f13120c0c61e80010022)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34316 : (runProg 6 (evenMask 217) (s34316,get4 s34316 0) p34316).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2687 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2688 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4066 := (m.poolC true [13, 28] [2] 1 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 20, 30] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h14 h28 h46 h64 h94 h96 h100 h111 h115 h116
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u30 := (R u94 Z1500 94)
  have u32 := (R u96 Z1606 96)
  have u110 := (R u46 Z2348 46)
  have u47 := (R u111 Z2401 111)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u125 := (R u126 (R u94 Z3199 94) 126)
  have u128 := (R u126 (R u94 Z3203 94) 126)
  have u122 := (R u126 (R u94 Z3206 94) 126)
  have u118 := (R u126 (R u94 Z3208 94) 126)
  have u93 := (R u126 (R u96 (R u94 Z1530 94) 96) 126)
  have u90 := (R u126 (R u96 (R u94 Z1539 94) 96) 126)
  have u86 := (R u126 (R u96 (R u94 Z1541 94) 96) 126)
  have u78 := (R u126 (R u96 (R u94 Z1542 94) 96) 126)
  have good : Claims4 f s34316 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3828,(R Z7472 u116 116),(R u1 Z3 1)⟩,⟨(R u1 Z814 1),(R Z4840 u100 100),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1836,(R Z5261 u86 86),Z1836,Z1836⟩,⟨Z2682,(R Z5846 u115 115),Z2682,Z2682⟩⟩,⟨⟨Z188,(R (R Z4079 u14 14) u78 78),(R Z7796 u116 116),Z188⟩,⟨Z1002,(R (R (R Z4930 u14 14) u78 78) u86 86),Z1002,Z1002⟩,⟨Z2042,(R Z5391 u90 90),Z2042,Z2042⟩,⟨(R (R Z2928 u118 118) u128 128),(R Z6804 u116 116),(R (R Z2928 u118 118) u128 128),(R (R Z2928 u118 118) u128 128)⟩⟩,⟨⟨(R u71 Z369 71),(R Z4310 u90 90),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u57 Z1239 57),(R (R Z5015 u14 14) u78 78),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2239,(R Z5542 u93 93),Z2239,Z2239⟩,⟨Z3372,Z6955,Z3372,Z3372⟩⟩,⟨⟨(R u28 Z558 28),Z4719,(R u28 Z558 28),(R u28 Z558 28)⟩,⟨(R u96 (R u94 Z1646 94) 96),Z5098,(R u96 (R u94 Z1646 94) 96),(R u96 (R u94 Z1646 94) 96)⟩,⟨(R u111 Z2444 111),Z5735,(R u111 Z2444 111),(R u111 Z2444 111)⟩,⟨Z3591,Z7182,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3868,(R Z7520 u116 116),(R u65 Z22 65)⟩,⟨Z882,Z4865,Z882,Z882⟩,⟨Z1899,(R (R Z5315 u90 90) u100 100),Z1899,Z1899⟩,⟨(R (R Z2744 u54 54) u61 61),Z5869,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R Z269 u14 14),(R (R Z4112 u14 14) u78 78),(R Z269 u14 14),(R Z269 u14 14)⟩,⟨(R (R Z1073 u86 86) u93 93),(R (R (R Z4948 u14 14) u78 78) u90 90),(R (R Z1073 u86 86) u93 93),(R (R Z1073 u86 86) u93 93)⟩,⟨(R Z2079 u100 100),(R (R Z5410 u90 90) u115 115),(R Z2079 u100 100),(R Z2079 u100 100)⟩,⟨(R u57 Z3020 57),Z6849,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z436,Z4367,Z436,Z436⟩,⟨Z1379,(R (R (R Z5031 u14 14) u78 78) u115 115),Z1379,Z1379⟩,⟨Z2257,(R Z5660 u100 100),Z2257,Z2257⟩,⟨Z3425,Z7038,Z3425,Z3425⟩⟩,⟨⟨(R Z593 u92 92),(R (R Z4748 u14 14) u78 78),(R Z593 u92 92),(R Z593 u92 92)⟩,⟨Z1712,Z5150,Z1712,Z1712⟩,⟨(R (R Z2506 u110 110) u128 128),Z5758,(R (R Z2506 u110 110) u128 128),(R (R Z2506 u110 110) u128 128)⟩,⟨Z3651,Z7226,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z3988 u90 90),Z7598,(R u1 Z40 1)⟩,⟨Z942,Z4890,Z942,Z942⟩,⟨(R u46 Z1933 46),(R (R Z5338 u90 90) u93 93),(R u46 Z1933 46),(R u46 Z1933 46)⟩,⟨Z2836,Z6743,Z2836,Z2836⟩⟩,⟨⟨(R u71 Z319 71),Z4168,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u7 Z1145 7),(R (R Z4965 u14 14) u78 78),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2136,Z5455,Z2136,Z2136⟩,⟨Z3071,Z6880,Z3071,Z3071⟩⟩,⟨⟨Z499,Z4560,Z499,Z499⟩,⟨(R u28 Z1403 28),(R (R (R Z5047 u14 14) u78 78) u115 115),(R u28 Z1403 28),(R u28 Z1403 28)⟩,⟨Z2287,(R Z5676 u100 100),Z2287,Z2287⟩,⟨Z3498,(R Z7066 u116 116),Z3498,Z3498⟩⟩,⟨⟨Z705,Z4765,Z705,Z705⟩,⟨(R Z1761 u100 100),Z5176,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R (R Z2586 u54 54) u58 58),Z5785,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,⟨Z3719,Z7273,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4044,(R Z7680 u116 116),(R u7 (R u1 Z100 1) 7)⟩,⟨Z977,(R (R Z4910 u14 14) u78 78),Z977,Z977⟩,⟨(R u7 Z1990 7),(R Z5370 u90 90),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R Z2876 u115 115),Z6765,(R Z2876 u115 115),(R Z2876 u115 115)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4255 u90 90),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1183,(R (R (R Z4999 u14 14) u78 78) u100 100),Z1183,Z1183⟩,⟨Z2204,Z5492,Z2204,Z2204⟩,⟨(R (R Z3259 u125 125) u128 128),Z6900,(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨Z540,Z4624,Z540,Z540⟩,⟨Z1566,(R Z5077 u90 90),Z1566,Z1566⟩,⟨(R u62 (R u46 Z2362 46) 62),(R (R Z5700 u100 100) u115 115),(R u62 (R u46 Z2362 46) 62),(R u62 (R u46 Z2362 46) 62)⟩,⟨Z3546,Z7148,Z3546,Z3546⟩⟩,⟨⟨(R u111 (R u71 Z751 71) 111),(R (R Z4794 u90 90) u115 115),(R u111 (R u71 Z751 71) 111),(R u111 (R u71 Z751 71) 111)⟩,⟨Z1820,(R (R (R Z5203 u86 86) u90 90) u115 115),Z1820,Z1820⟩,⟨Z2639,Z5815,Z2639,Z2639⟩,⟨Z3791,(R Z7381 u116 116),Z3791,Z3791⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3835,(R Z7484 u116 116),(R u1 Z7 1)⟩,⟨(R u65 Z843 65),(R (R Z4844 u100 100) u115 115),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1842,(R (R Z5272 u86 86) u115 115),Z1842,Z1842⟩,⟨Z2686,Z5851,Z2686,Z2686⟩⟩,⟨⟨(R Z192 u100 100),(R (R Z4088 u14 14) u78 78),(R Z7817 u116 116),(R Z192 u100 100)⟩,⟨(R Z1019 u116 116),(R (R (R Z4935 u14 14) u78 78) u86 86),(R Z1019 u116 116),(R Z1019 u116 116)⟩,⟨Z2053,(R Z5396 u90 90),Z2053,Z2053⟩,⟨(R u57 Z2945 57),Z6813,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u1 Z389 1),Z4330,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u121 Z1277 121),(R (R Z5019 u14 14) u78 78),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2245,(R Z5569 u93 93),Z2245,Z2245⟩,⟨Z3378,(R Z6980 u116 116),Z3378,Z3378⟩⟩,⟨⟨Z564,(R (R (R Z4735 u14 14) u78 78) u90 90),Z564,Z564⟩,⟨(R u1 Z1666 1),(R Z5113 u93 93),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u111 Z2450 111),(R Z5743 u115 115),(R u111 Z2450 111),(R u111 Z2450 111)⟩,⟨Z3606,Z7195,Z3606,Z3606⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3882,Z7542,(R u65 Z28 65)⟩,⟨Z906,Z4872,Z906,Z906⟩,⟨Z1905,(R Z5320 u90 90),Z1905,Z1905⟩,⟨Z2761,Z6717,Z2761,Z2761⟩⟩,⟨⟨(R Z295 u78 78),(R (R Z4116 u14 14) u78 78),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1082,(R (R (R Z4952 u14 14) u78 78) u93 93),Z1082,Z1082⟩,⟨(R u57 Z2086 57),(R Z5415 u90 90),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z3030 57),Z6856,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z464,(R Z4480 u100 100),Z464,Z464⟩,⟨Z1386,(R (R Z5035 u14 14) u78 78),Z1386,Z1386⟩,⟨Z2261,(R Z5664 u100 100),Z2261,Z2261⟩,⟨Z3441,Z7045,Z3441,Z3441⟩⟩,⟨⟨(R Z597 u92 92),(R Z4752 u90 90),(R Z597 u92 92),(R Z597 u92 92)⟩,⟨Z1729,Z5155,Z1729,Z1729⟩,⟨(R u57 Z2518 57),(R Z5763 u115 115),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3658,Z7234,Z3658,Z3658⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4004 u100 100),(R Z7616 u116 116),(R u65 Z62 65)⟩,⟨Z948,(R Z4895 u115 115),Z948,Z948⟩,⟨Z1954,(R (R Z5354 u90 90) u100 100),Z1954,Z1954⟩,⟨Z2850,Z6749,Z2850,Z2850⟩⟩,⟨⟨(R u71 Z324 71),Z4179,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u71 Z1158 71),(R (R (R Z4972 u14 14) u78 78) u93 93),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R Z2160 u58 58),Z5464,(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨(R (R (R (R Z3119 u92 92) u116 116) u122 122) u128 128),Z6886,(R (R (R (R Z3119 u92 92) u116 116) u122 122) u128 128),(R (R (R (R Z3119 u92 92) u116 116) u122 122) u128 128)⟩⟩,⟨⟨Z515,Z4575,Z515,Z515⟩,⟨(R u28 Z1410 28),(R (R Z5051 u14 14) u78 78),(R u28 Z1410 28),(R u28 Z1410 28)⟩,⟨(R Z2293 u100 100),(R (R Z5682 u100 100) u115 115),(R Z2293 u100 100),(R Z2293 u100 100)⟩,⟨Z3505,Z7076,Z3505,Z3505⟩⟩,⟨⟨(R u7 Z716 7),(R Z4769 u86 86),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1773,Z5181,Z1773,Z1773⟩,⟨(R (R Z2610 u116 116) u122 122),(R Z5791 u115 115),(R (R Z2610 u116 116) u122 122),(R (R Z2610 u116 116) u122 122)⟩,⟨Z3762,(R Z7285 u116 116),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R (R Z4056 u14 14) u78 78) u86 86),Z7708,(R u71 (R u65 Z126 65) 71)⟩,⟨(R u28 Z981 28),(R (R Z4915 u14 14) u78 78),(R u28 Z981 28),(R u28 Z981 28)⟩,⟨(R u71 Z2010 71),(R Z5375 u90 90),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z2885,Z6775,Z2885,Z2885⟩⟩,⟨⟨(R u7 Z341 7),(R Z4274 u90 90),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R Z1204 u32 32),(R (R Z5003 u14 14) u78 78),(R Z1204 u32 32),(R Z1204 u32 32)⟩,⟨(R Z2214 u47 47),Z5497,(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨Z3322,Z6905,Z3322,Z3322⟩⟩,⟨⟨Z545,Z4659,Z545,Z545⟩,⟨(R Z1578 u32 32),(R Z5082 u90 90),(R Z1578 u32 32),(R Z1578 u32 32)⟩,⟨(R u111 Z2430 111),(R Z5705 u100 100),(R u111 Z2430 111),(R u111 Z2430 111)⟩,⟨Z3551,(R Z7156 u116 116),Z3551,Z3551⟩⟩,⟨⟨(R (R Z782 u14 14) u32 32),Z4803,(R (R Z782 u14 14) u32 32),(R (R Z782 u14 14) u32 32)⟩,⟨Z1824,(R Z5212 u86 86),Z1824,Z1824⟩,⟨Z2670,Z5820,Z2670,Z2670⟩,⟨Z3800,(R Z7397 u116 116),Z3800,Z3800⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3854,(R Z7499 u116 116),(R u1 Z14 1)⟩,⟨(R u65 Z851 65),Z4849,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1873,(R Z5294 u86 86),Z1873,Z1873⟩,⟨Z2690,Z5857,Z2690,Z2690⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4099 u14 14) u78 78),(R Z7828 u116 116),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1023,(R (R (R (R Z4940 u14 14) u78 78) u90 90) u100 100),Z1023,Z1023⟩,⟨Z2059,(R Z5401 u90 90),Z2059,Z2059⟩,⟨(R u121 Z2956 121),Z6822,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u65 Z418 65),Z4339,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1341,(R (R Z5023 u14 14) u78 78),Z1341,Z1341⟩,⟨Z2249,(R Z5581 u93 93),Z2249,Z2249⟩,⟨Z3386,Z7011,Z3386,Z3386⟩⟩,⟨⟨Z574,(R (R Z4740 u14 14) u78 78),Z574,Z574⟩,⟨(R u65 Z1694 65),(R Z5132 u100 100),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2454,Z5747,Z2454,Z2454⟩,⟨Z3613,Z7203,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3886,(R Z7559 u116 116),(R u65 Z32 65)⟩,⟨(R (R Z915 u86 86) u90 90),Z4876,(R (R Z915 u86 86) u90 90),(R (R Z915 u86 86) u90 90)⟩,⟨Z1920,(R Z5326 u90 90),Z1920,Z1920⟩,⟨(R (R Z2769 u118 118) u125 125),(R Z6729 u116 116),(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4127 u90 90),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R (R Z1102 u30 30) u54 54),(R (R Z4957 u14 14) u78 78),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u121 Z2117 121),(R Z5443 u100 100),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z3034 57),Z6864,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z481,(R Z4506 u100 100),Z481,Z481⟩,⟨(R Z1390 u92 92),(R (R Z5039 u14 14) u78 78),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2271,(R Z5668 u100 100),Z2271,Z2271⟩,⟨Z3447,Z7049,Z3447,Z3447⟩⟩,⟨⟨(R Z620 u14 14),Z4757,(R Z620 u14 14),(R Z620 u14 14)⟩,⟨Z1744,Z5163,Z1744,Z1744⟩,⟨(R u121 Z2550 121),Z5772,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3670,Z7244,Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4016,Z7639,(R u65 Z66 65)⟩,⟨(R Z969 u115 115),Z4899,(R Z969 u115 115),(R Z969 u115 115)⟩,⟨(R Z1973 u118 118),(R (R Z5360 u90 90) u100 100),(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨Z2859,Z6753,Z2859,Z2859⟩⟩,⟨⟨(R u71 Z328 71),Z4188,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u71 Z1167 71),(R (R (R Z4991 u14 14) u78 78) u100 100),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2177,(R Z5476 u115 115),Z2177,Z2177⟩,⟨Z3211,Z6890,Z3211,Z3211⟩⟩,⟨⟨Z522,Z4594,Z522,Z522⟩,⟨(R (R u28 Z1420 28) u32 32),(R (R Z5055 u14 14) u78 78),(R (R u28 Z1420 28) u32 32),(R (R u28 Z1420 28) u32 32)⟩,⟨(R u111 Z2332 111),(R Z5690 u100 100),(R u111 Z2332 111),(R u111 Z2332 111)⟩,⟨Z3521,Z7091,Z3521,Z3521⟩⟩,⟨⟨(R u71 Z736 71),(R Z4777 u86 86),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1790,(R Z5186 u115 115),Z1790,Z1790⟩,⟨Z2620,Z5800,Z2620,Z2620⟩,⟨Z3778,Z7326,Z3778,Z3778⟩⟩⟩,⟨⟨⟨Z161,(R (R Z4062 u14 14) u78 78),Z7769,Z161⟩,⟨(R u28 Z985 28),(R (R Z4919 u14 14) u78 78),(R u28 Z985 28),(R u28 Z985 28)⟩,⟨(R u111 (R u71 Z2018 71) 111),(R Z5381 u90 90),(R u111 (R u71 Z2018 71) 111),(R u111 (R u71 Z2018 71) 111)⟩,⟨(R (R Z2900 u54 54) u64 64),Z6788,(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4286 u90 90),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u96 Z1213 96),(R (R (R Z5007 u14 14) u78 78) u115 115),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨(R u111 Z2221 111),Z5503,(R u111 Z2221 111),(R u111 Z2221 111)⟩,⟨Z3335,Z6912,Z3335,Z3335⟩⟩,⟨⟨(R u28 Z549 28),Z4668,(R u28 Z549 28),(R u28 Z549 28)⟩,⟨(R u96 Z1588 96),(R Z5087 u90 90),(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨(R u111 Z2434 111),Z5715,(R u111 Z2434 111),(R u111 Z2434 111)⟩,⟨Z3568,Z7169,Z3568,Z3568⟩⟩,⟨⟨Z791,Z4807,Z791,Z791⟩,⟨Z1828,(R Z5220 u86 86),Z1828,Z1828⟩,⟨Z2674,Z5835,Z2674,Z2674⟩,⟨Z3806,(R Z7421 u116 116),Z3806,Z3806⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3861,(R Z7510 u116 116),(R u1 Z18 1)⟩,⟨Z864,Z4856,Z864,Z864⟩,⟨Z1893,(R (R Z5305 u86 86) u115 115),Z1893,Z1893⟩,⟨Z2735,(R Z5863 u115 115),Z2735,Z2735⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R (R Z4104 u14 14) u78 78) u115 115),(R Z7848 u116 116),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1046,(R (R (R Z4944 u14 14) u78 78) u90 90),Z1046,Z1046⟩,⟨Z2072,(R Z5406 u90 90),Z2072,Z2072⟩,⟨(R u121 Z2963 121),Z6832,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4350 u115 115),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u28 Z1349 28),(R (R Z5027 u14 14) u78 78),(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨Z2253,(R Z5654 u100 100),Z2253,Z2253⟩,⟨Z3413,(R Z7020 u116 116),Z3413,Z3413⟩⟩,⟨⟨Z581,(R (R Z4744 u14 14) u78 78),Z581,Z581⟩,⟨(R u65 Z1701 65),(R Z5137 u100 100),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u111 Z2485 111),Z5751,(R u111 Z2485 111),(R u111 Z2485 111)⟩,⟨Z3644,Z7220,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z3976 u14 14) u78 78),Z7571,(R u1 Z36 1)⟩,⟨Z935,Z4886,Z935,Z935⟩,⟨Z1925,(R (R Z5332 u90 90) u93 93),Z1925,Z1925⟩,⟨Z2826,Z6734,Z2826,Z2826⟩⟩,⟨⟨(R u7 Z315 7),(R Z4136 u93 93),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u7 Z1137 7),(R (R (R Z4961 u14 14) u78 78) u115 115),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u121 Z2125 121),(R Z5447 u100 100),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z3056 121),Z6870,(R u121 Z3056 121),(R u121 Z3056 121)⟩⟩,⟨⟨(R Z490 u90 90),Z4545,(R Z490 u90 90),(R Z490 u90 90)⟩,⟨(R u28 Z1396 28),(R (R Z5043 u14 14) u78 78),(R u28 Z1396 28),(R u28 Z1396 28)⟩,⟨Z2278,(R Z5672 u100 100),Z2278,Z2278⟩,⟨Z3472,Z7056,Z3472,Z3472⟩⟩,⟨⟨(R (R Z646 u78 78) u93 93),Z4761,(R (R Z646 u78 78) u93 93),(R (R Z646 u78 78) u93 93)⟩,⟨Z1757,Z5172,Z1757,Z1757⟩,⟨Z2576,(R Z5781 u115 115),Z2576,Z2576⟩,⟨Z3694,Z7264,Z3694,Z3694⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4030 u115 115),Z7669,(R u65 Z70 65)⟩,⟨Z973,(R (R (R Z4904 u14 14) u78 78) u86 86),Z973,Z973⟩,⟨Z1977,(R Z5365 u90 90),Z1977,Z1977⟩,⟨(R Z2872 u115 115),Z6759,(R Z2872 u115 115),(R Z2872 u115 115)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4232 u86 86),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u71 Z1174 71),(R (R (R Z4995 u14 14) u78 78) u100 100),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R (R Z2187 u110 110) u122 122),Z5488,(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,⟨(R u111 Z3254 111),Z6895,(R u111 Z3254 111),(R u111 Z3254 111)⟩⟩,⟨⟨Z529,Z4611,Z529,Z529⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5071 u86 86),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u62 (R u46 Z2351 46) 62),(R Z5695 u100 100),(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,⟨Z3530,Z7106,Z3530,Z3530⟩⟩,⟨⟨(R u71 Z745 71),(R Z4789 u90 90),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R (R Z1815 u100 100) u115 115),(R (R Z5197 u86 86) u90 90),(R (R Z1815 u100 100) u115 115),(R (R Z1815 u100 100) u115 115)⟩,⟨Z2634,Z5805,Z2634,Z2634⟩,⟨Z3784,Z7370,Z3784,Z3784⟩⟩⟩,⟨⟨⟨Z165,(R (R (R Z4068 u14 14) u78 78) u93 93),(R Z7780 u116 116),Z165⟩,⟨Z989,(R (R (R (R Z4925 u14 14) u78 78) u86 86) u100 100),Z989,Z989⟩,⟨(R u111 (R u71 Z2023 71) 111),(R Z5387 u90 90),(R u111 (R u71 Z2023 71) 111),(R u111 (R u71 Z2023 71) 111)⟩,⟨Z2914,Z6794,Z2914,Z2914⟩⟩,⟨⟨(R u71 Z365 71),(R (R Z4294 u90 90) u115 115),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u96 Z1226 96),(R (R Z5011 u14 14) u78 78),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨(R u111 Z2228 111),(R (R Z5523 u93 93) u100 100),(R u111 Z2228 111),(R u111 Z2228 111)⟩,⟨Z3353,Z6918,Z3353,Z3353⟩⟩,⟨⟨(R u28 Z554 28),Z4688,(R u28 Z554 28),(R u28 Z554 28)⟩,⟨(R Z1605 u93 93),Z5094,(R Z1605 u93 93),(R Z1605 u93 93)⟩,⟨(R u111 Z2439 111),Z5723,(R u111 Z2439 111),(R u111 Z2439 111)⟩,⟨Z3583,Z7176,Z3583,Z3583⟩⟩,⟨⟨(R u96 Z803 96),(R Z4819 u93 93),(R u96 Z803 96),(R u96 Z803 96)⟩,⟨Z1832,(R (R Z5249 u86 86) u100 100),Z1832,Z1832⟩,⟨Z2678,Z5842,Z2678,Z2678⟩,⟨Z3824,Z7461,Z3824,Z3824⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3829,Z7473,(R u1 Z4 1)⟩,⟨(R u1 Z817 1),(R Z4841 u100 100),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1837,(R Z5265 u86 86),Z1837,Z1837⟩,⟨Z2683,Z5847,Z2683,Z2683⟩⟩,⟨⟨(R Z189 u100 100),(R (R Z4080 u14 14) u78 78),Z7798,(R Z189 u100 100)⟩,⟨Z1008,(R (R (R Z4931 u14 14) u78 78) u86 86),Z1008,Z1008⟩,⟨Z2044,(R (R Z5392 u90 90) u115 115),Z2044,Z2044⟩,⟨(R (R (R Z2930 u116 116) u118 118) u128 128),Z6805,(R (R (R Z2930 u116 116) u118 118) u128 128),(R (R (R Z2930 u116 116) u118 118) u128 128)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4315 u93 93),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u57 Z1242 57),(R (R (R Z5016 u14 14) u78 78) u115 115),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2242,(R Z5549 u93 93),Z2242,Z2242⟩,⟨Z3373,(R Z6957 u116 116),Z3373,Z3373⟩⟩,⟨⟨(R u28 Z560 28),Z4727,(R u28 Z560 28),(R u28 Z560 28)⟩,⟨(R (R u96 (R Z1657 u92 92) 96) u128 128),Z5099,(R (R u96 (R Z1657 u92 92) 96) u128 128),(R (R u96 (R Z1657 u92 92) 96) u128 128)⟩,⟨(R u111 Z2446 111),Z5736,(R u111 Z2446 111),(R u111 Z2446 111)⟩,⟨Z3593,Z7184,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3875,Z7521,(R u65 Z23 65)⟩,⟨Z887,Z4866,Z887,Z887⟩,⟨Z1900,(R Z5317 u90 90),Z1900,Z1900⟩,⟨(R Z2745 u61 61),Z5871,(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨Z270,(R (R Z4113 u14 14) u78 78),Z270,Z270⟩,⟨(R (R Z1074 u86 86) u93 93),(R (R (R Z4949 u14 14) u78 78) u90 90),(R (R Z1074 u86 86) u93 93),(R (R Z1074 u86 86) u93 93)⟩,⟨(R Z2081 u100 100),(R (R Z5411 u90 90) u115 115),(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨(R u57 Z3021 57),Z6851,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z440,(R Z4411 u93 93),Z440,Z440⟩,⟨Z1381,(R (R Z5032 u14 14) u78 78),Z1381,Z1381⟩,⟨Z2258,(R Z5661 u100 100),Z2258,Z2258⟩,⟨Z3427,Z7040,Z3427,Z3427⟩⟩,⟨⟨Z594,(R (R Z4749 u14 14) u78 78),Z594,Z594⟩,⟨Z1723,Z5151,Z1723,Z1723⟩,⟨Z2507,Z5759,Z2507,Z2507⟩,⟨Z3653,Z7227,Z3653,Z3653⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3990,Z7599,(R u1 Z41 1)⟩,⟨Z943,Z4891,Z943,Z943⟩,⟨Z1937,(R (R Z5339 u90 90) u93 93),Z1937,Z1937⟩,⟨Z2838,Z6744,Z2838,Z2838⟩⟩,⟨⟨(R u71 Z320 71),(R Z4172 u115 115),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u7 Z1146 7),(R (R (R (R Z4967 u14 14) u78 78) u93 93) u100 100),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u46 Z2143 46),Z5457,(R u46 Z2143 46),(R u46 Z2143 46)⟩,⟨(R u28 Z3091 28),(R Z6883 u116 116),(R u28 Z3091 28),(R u28 Z3091 28)⟩⟩,⟨⟨Z500,Z4562,Z500,Z500⟩,⟨(R u28 Z1404 28),(R (R (R Z5048 u14 14) u78 78) u115 115),(R u28 Z1404 28),(R u28 Z1404 28)⟩,⟨(R Z2289 u100 100),(R Z5677 u100 100),(R Z2289 u100 100),(R Z2289 u100 100)⟩,⟨Z3500,Z7067,Z3500,Z3500⟩⟩,⟨⟨(R u7 Z707 7),Z4766,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z1762 u100 100),Z5177,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2596,Z5786,Z2596,Z2596⟩,⟨Z3722,(R Z7276 u116 116),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4046,Z7681,(R u7 (R u1 Z101 1) 7)⟩,⟨(R u28 Z978 28),(R (R Z4911 u14 14) u78 78),(R u28 Z978 28),(R u28 Z978 28)⟩,⟨(R u7 Z1993 7),(R Z5371 u90 90),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R Z2877 u115 115),Z6768,(R Z2877 u115 115),(R Z2877 u115 115)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4259 u90 90) u93 93),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1194,(R (R (R Z5000 u14 14) u78 78) u100 100),Z1194,Z1194⟩,⟨(R Z2210 u47 47),Z5493,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨Z3317,Z6901,Z3317,Z3317⟩⟩,⟨⟨Z541,Z4644,Z541,Z541⟩,⟨Z1569,(R Z5078 u90 90),Z1569,Z1569⟩,⟨(R u62 (R u46 Z2365 46) 62),(R (R Z5701 u100 100) u115 115),(R u62 (R u46 Z2365 46) 62),(R u62 (R u46 Z2365 46) 62)⟩,⟨Z3547,Z7152,Z3547,Z3547⟩⟩,⟨⟨Z758,(R Z4796 u90 90),Z758,Z758⟩,⟨Z1821,(R (R Z5205 u86 86) u90 90),Z1821,Z1821⟩,⟨Z2667,Z5816,Z2667,Z2667⟩,⟨Z3793,Z7387,Z3793,Z3793⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3837,(R Z7488 u116 116),(R u1 Z9 1)⟩,⟨(R u65 Z845 65),(R Z4846 u100 100),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1843,(R Z5274 u86 86),Z1843,Z1843⟩,⟨Z2687,Z5852,Z2687,Z2687⟩⟩,⟨⟨Z194,(R (R Z4091 u14 14) u78 78),Z7823,Z194⟩,⟨(R (R Z1020 u92 92) u116 116),(R (R (R Z4936 u14 14) u78 78) u86 86),(R (R Z1020 u92 92) u116 116),(R (R Z1020 u92 92) u116 116)⟩,⟨Z2054,(R Z5397 u90 90),Z2054,Z2054⟩,⟨(R u57 Z2946 57),Z6814,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u1 Z392 1),Z4331,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R Z1282 u90 90) u93 93),(R (R Z5020 u14 14) u78 78),(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨Z2246,(R Z5570 u93 93),Z2246,Z2246⟩,⟨Z3382,Z6988,Z3382,Z3382⟩⟩,⟨⟨(R u28 Z565 28),(R (R Z4736 u14 14) u78 78),(R u28 Z565 28),(R u28 Z565 28)⟩,⟨(R u1 Z1672 1),(R Z5128 u100 100),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u111 Z2451 111),(R Z5744 u115 115),(R u111 Z2451 111),(R u111 Z2451 111)⟩,⟨Z3609,Z7198,Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3883,(R Z7544 u116 116),(R u65 Z29 65)⟩,⟨(R (R Z911 u86 86) u90 90),Z4873,(R (R Z911 u86 86) u90 90),(R (R Z911 u86 86) u90 90)⟩,⟨Z1911,(R Z5321 u90 90),Z1911,Z1911⟩,⟨Z2764,Z6719,Z2764,Z2764⟩⟩,⟨⟨(R (R Z297 u78 78) u86 86),(R (R Z4120 u14 14) u78 78),(R (R Z297 u78 78) u86 86),(R (R Z297 u78 78) u86 86)⟩,⟨Z1088,(R (R (R Z4954 u14 14) u78 78) u100 100),Z1088,Z1088⟩,⟨(R u57 Z2095 57),(R Z5416 u90 90),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z3031 57),Z6858,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R Z465 u14 14),(R Z4492 u100 100),(R Z465 u14 14),(R Z465 u14 14)⟩,⟨Z1387,(R (R Z5036 u14 14) u78 78),Z1387,Z1387⟩,⟨Z2262,(R Z5665 u100 100),Z2262,Z2262⟩,⟨Z3443,Z7046,Z3443,Z3443⟩⟩,⟨⟨(R Z598 u92 92),Z4753,(R Z598 u92 92),(R Z598 u92 92)⟩,⟨Z1735,Z5156,Z1735,Z1735⟩,⟨(R u121 Z2538 121),Z5765,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3661,(R Z7236 u116 116),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4007,(R Z7628 u116 116),(R u65 Z63 65)⟩,⟨Z964,(R Z4896 u115 115),Z964,Z964⟩,⟨Z1957,(R (R Z5356 u90 90) u100 100),Z1957,Z1957⟩,⟨Z2853,Z6750,Z2853,Z2853⟩⟩,⟨⟨(R u71 Z325 71),Z4180,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u71 Z1161 71),(R (R (R Z4973 u14 14) u78 78) u93 93),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2164,(R Z5468 u115 115),Z2164,Z2164⟩,⟨(R (R (R Z3120 u92 92) u122 122) u128 128),Z6887,(R (R (R Z3120 u92 92) u122 122) u128 128),(R (R (R Z3120 u92 92) u122 122) u128 128)⟩⟩,⟨⟨Z517,Z4582,Z517,Z517⟩,⟨(R u28 Z1414 28),(R (R Z5052 u14 14) u78 78),(R u28 Z1414 28),(R u28 Z1414 28)⟩,⟨(R Z2294 u100 100),(R Z5684 u100 100),(R Z2294 u100 100),(R Z2294 u100 100)⟩,⟨Z3506,(R Z7080 u116 116),Z3506,Z3506⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z4772 u86 86) u100 100),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1787,Z5182,Z1787,Z1787⟩,⟨(R (R Z2611 u118 118) u122 122),Z5796,(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩,⟨Z3763,(R Z7288 u116 116),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R (R Z4058 u14 14) u78 78) u90 90),(R Z7716 u116 116),(R u71 (R u65 Z127 65) 71)⟩,⟨Z982,(R (R (R Z4916 u14 14) u78 78) u115 115),Z982,Z982⟩,⟨(R u111 (R u71 Z2012 71) 111),(R Z5376 u90 90),(R u111 (R u71 Z2012 71) 111),(R u111 (R u71 Z2012 71) 111)⟩,⟨Z2888,(R Z6777 u116 116),Z2888,Z2888⟩⟩,⟨⟨(R u7 Z342 7),(R Z4275 u90 90),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1205,(R (R Z5004 u14 14) u78 78),Z1205,Z1205⟩,⟨(R u111 Z2216 111),(R Z5499 u115 115),(R u111 Z2216 111),(R u111 Z2216 111)⟩,⟨Z3326,Z6906,Z3326,Z3326⟩⟩,⟨⟨Z546,Z4662,Z546,Z546⟩,⟨(R u96 Z1584 96),(R (R Z5083 u90 90) u115 115),(R u96 Z1584 96),(R u96 Z1584 96)⟩,⟨(R u111 Z2431 111),(R Z5706 u100 100),(R u111 Z2431 111),(R u111 Z2431 111)⟩,⟨Z3563,Z7158,Z3563,Z3563⟩⟩,⟨⟨(R Z783 u32 32),Z4804,(R Z783 u32 32),(R Z783 u32 32)⟩,⟨Z1825,(R Z5215 u86 86),Z1825,Z1825⟩,⟨Z2671,Z5821,Z2671,Z2671⟩,⟨Z3801,Z7404,Z3801,Z3801⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3858,Z7505,(R u1 Z15 1)⟩,⟨(R u65 Z853 65),Z4852,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1876,(R Z5295 u86 86),Z1876,Z1876⟩,⟨Z2691,Z5860,Z2691,Z2691⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4100 u14 14) u78 78),(R Z7832 u116 116),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1024,(R (R (R Z4941 u14 14) u78 78) u90 90),Z1024,Z1024⟩,⟨Z2064,(R Z5402 u90 90),Z2064,Z2064⟩,⟨(R u121 Z2957 121),Z6824,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u65 Z421 65),Z4342,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u28 Z1344 28),(R (R (R Z5024 u14 14) u78 78) u115 115),(R u28 Z1344 28),(R u28 Z1344 28)⟩,⟨Z2250,(R Z5584 u93 93),Z2250,Z2250⟩,⟨Z3388,Z7012,Z3388,Z3388⟩⟩,⟨⟨Z576,(R (R Z4741 u14 14) u78 78),Z576,Z576⟩,⟨(R u65 Z1695 65),(R (R Z5133 u100 100) u115 115),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u46 Z2469 46),Z5748,(R u46 Z2469 46),(R u46 Z2469 46)⟩,⟨Z3620,Z7204,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z3927 u100 100),(R Z7562 u116 116),(R u65 Z33 65)⟩,⟨(R (R Z916 u86 86) u90 90),Z4883,(R (R Z916 u86 86) u90 90),(R (R Z916 u86 86) u90 90)⟩,⟨Z1921,(R (R (R Z5328 u90 90) u93 93) u100 100),Z1921,Z1921⟩,⟨(R (R Z2770 u118 118) u125 125),Z6731,(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4128 u90 90),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1129,(R (R Z4958 u14 14) u78 78),Z1129,Z1129⟩,⟨(R u121 Z2119 121),(R Z5444 u100 100),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z3045 121),Z6865,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R (R Z487 u78 78) u90 90),Z4516,(R (R Z487 u78 78) u90 90),(R (R Z487 u78 78) u90 90)⟩,⟨(R Z1391 u92 92),(R (R Z5040 u14 14) u78 78),(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨Z2272,(R Z5669 u100 100),Z2272,Z2272⟩,⟨Z3469,Z7052,Z3469,Z3469⟩⟩,⟨⟨(R Z621 u14 14),Z4758,(R Z621 u14 14),(R Z621 u14 14)⟩,⟨Z1746,Z5164,Z1746,Z1746⟩,⟨(R u121 Z2551 121),Z5777,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3689,Z7258,Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4022,(R Z7641 u116 116),(R u65 Z67 65)⟩,⟨Z970,Z4900,Z970,Z970⟩,⟨(R (R Z1974 u110 110) u118 118),(R (R Z5361 u90 90) u100 100),(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨Z2860,Z6756,Z2860,Z2860⟩⟩,⟨⟨(R u71 Z329 71),(R Z4195 u86 86),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u71 Z1169 71),(R (R (R Z4992 u14 14) u78 78) u100 100),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R (R Z2183 u110 110) u122 122),Z5479,(R (R Z2183 u110 110) u122 122),(R (R Z2183 u110 110) u122 122)⟩,⟨(R (R (R Z3232 u47 47) u61 61) u64 64),Z6892,(R (R (R Z3232 u47 47) u61 61) u64 64),(R (R (R Z3232 u47 47) u61 61) u64 64)⟩⟩,⟨⟨Z523,Z4596,Z523,Z523⟩,⟨Z1461,(R (R Z5056 u14 14) u78 78),Z1461,Z1461⟩,⟨(R u111 Z2334 111),(R Z5691 u100 100),(R u111 Z2334 111),(R u111 Z2334 111)⟩,⟨Z3522,(R Z7093 u116 116),Z3522,Z3522⟩⟩,⟨⟨(R u71 Z739 71),(R Z4782 u86 86),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1791,Z5188,Z1791,Z1791⟩,⟨Z2623,Z5801,Z2623,Z2623⟩,⟨Z3780,Z7328,Z3780,Z3780⟩⟩⟩,⟨⟨⟨Z162,(R (R Z4064 u14 14) u78 78),Z7771,Z162⟩,⟨Z986,(R (R Z4920 u14 14) u78 78),Z986,Z986⟩,⟨(R u71 Z2019 71),(R Z5382 u90 90),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R Z2902 u54 54) u64 64),Z6789,(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4288 u90 90),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1215,(R (R Z5008 u14 14) u78 78),Z1215,Z1215⟩,⟨(R u111 Z2222 111),Z5505,(R u111 Z2222 111),(R u111 Z2222 111)⟩,⟨Z3341,Z6913,Z3341,Z3341⟩⟩,⟨⟨Z551,Z4670,Z551,Z551⟩,⟨(R u96 Z1589 96),(R Z5088 u93 93),(R u96 Z1589 96),(R u96 Z1589 96)⟩,⟨(R u111 Z2435 111),Z5718,(R u111 Z2435 111),(R u111 Z2435 111)⟩,⟨Z3570,(R Z7172 u116 116),Z3570,Z3570⟩⟩,⟨⟨(R u96 Z794 96),Z4809,(R u96 Z794 96),(R u96 Z794 96)⟩,⟨Z1829,(R Z5221 u86 86),Z1829,Z1829⟩,⟨Z2675,(R Z5838 u115 115),Z2675,Z2675⟩,⟨Z3809,(R Z7432 u116 116),Z3809,Z3809⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3862,Z7515,(R u65 Z19 65)⟩,⟨Z875,Z4859,Z875,Z875⟩,⟨Z1894,(R Z5308 u86 86),Z1894,Z1894⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z5864 u115 115),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4106 u14 14) u78 78),(R Z7851 u116 116),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1049,(R (R (R Z4945 u14 14) u78 78) u90 90),Z1049,Z1049⟩,⟨Z2076,(R Z5407 u90 90),Z2076,Z2076⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z6833,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R u65 Z428 65),Z4355,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1355,(R (R Z5028 u14 14) u78 78),Z1355,Z1355⟩,⟨Z2254,(R Z5655 u100 100),Z2254,Z2254⟩,⟨Z3415,(R Z7029 u116 116),Z3415,Z3415⟩⟩,⟨⟨Z585,(R (R Z4745 u14 14) u78 78),Z585,Z585⟩,⟨(R u65 Z1703 65),Z5141,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u111 Z2487 111),Z5754,(R u111 Z2487 111),(R u111 Z2487 111)⟩,⟨Z3645,Z7221,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3978,Z7581,(R u1 Z37 1)⟩,⟨Z938,Z4887,Z938,Z938⟩,⟨(R u46 Z1926 46),(R (R Z5333 u90 90) u93 93),(R u46 Z1926 46),(R u46 Z1926 46)⟩,⟨Z2827,Z6740,Z2827,Z2827⟩⟩,⟨⟨(R u7 Z316 7),(R Z4144 u100 100),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u7 Z1139 7),(R (R Z4962 u14 14) u78 78),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u121 Z2126 121),(R Z5448 u100 100),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z3057 121),Z6874,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R (R Z491 u78 78) u90 90),Z4551,(R (R Z491 u78 78) u90 90),(R (R Z491 u78 78) u90 90)⟩,⟨(R u28 Z1397 28),(R (R Z5044 u14 14) u78 78),(R u28 Z1397 28),(R u28 Z1397 28)⟩,⟨Z2280,(R Z5673 u100 100),Z2280,Z2280⟩,⟨Z3473,Z7057,Z3473,Z3473⟩⟩,⟨⟨(R Z647 u78 78),Z4762,(R Z647 u78 78),(R Z647 u78 78)⟩,⟨Z1758,(R Z5173 u115 115),Z1758,Z1758⟩,⟨(R (R Z2581 u54 54) u58 58),(R Z5782 u115 115),(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,⟨Z3696,Z7265,Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4038,(R Z7671 u116 116),(R u65 Z71 65)⟩,⟨Z974,(R (R (R Z4905 u14 14) u78 78) u90 90),Z974,Z974⟩,⟨(R u7 Z1981 7),(R Z5366 u90 90),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R Z2873 u115 115),Z6760,(R Z2873 u115 115),(R Z2873 u115 115)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4244 u86 86),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u71 Z1175 71),(R (R (R Z4996 u14 14) u78 78) u100 100),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R (R Z2188 u110 110) u122 122),(R Z5489 u115 115),(R (R Z2188 u110 110) u122 122),(R (R Z2188 u110 110) u122 122)⟩,⟨Z3255,Z6896,Z3255,Z3255⟩⟩,⟨⟨Z531,Z4614,Z531,Z531⟩,⟨(R Z1473 u61 61),(R Z5072 u86 86),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨(R u62 (R u46 Z2354 46) 62),(R Z5696 u100 100),(R u62 (R u46 Z2354 46) 62),(R u62 (R u46 Z2354 46) 62)⟩,⟨Z3531,Z7107,Z3531,Z3531⟩⟩,⟨⟨(R u111 (R u71 Z746 71) 111),(R Z4790 u90 90),(R u111 (R u71 Z746 71) 111),(R u111 (R u71 Z746 71) 111)⟩,⟨(R (R Z1816 u100 100) u115 115),(R (R Z5199 u86 86) u90 90),(R (R Z1816 u100 100) u115 115),(R (R Z1816 u100 100) u115 115)⟩,⟨Z2635,Z5806,Z2635,Z2635⟩,⟨Z3786,Z7372,Z3786,Z3786⟩⟩⟩,⟨⟨⟨Z166,(R (R (R Z4074 u14 14) u78 78) u100 100),(R Z7789 u116 116),Z166⟩,⟨(R u28 Z990 28),(R (R (R Z4926 u14 14) u78 78) u86 86),(R u28 Z990 28),(R u28 Z990 28)⟩,⟨Z2030,(R Z5388 u90 90),Z2030,Z2030⟩,⟨(R (R (R Z2925 u116 116) u118 118) u128 128),Z6795,(R (R (R Z2925 u116 116) u118 118) u128 128),(R (R (R Z2925 u116 116) u118 118) u128 128)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4303 u90 90),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1227,(R (R Z5012 u14 14) u78 78),Z1227,Z1227⟩,⟨(R u111 Z2232 111),(R (R Z5530 u93 93) u100 100),(R u111 Z2232 111),(R u111 Z2232 111)⟩,⟨Z3355,Z6932,Z3355,Z3355⟩⟩,⟨⟨Z555,Z4691,Z555,Z555⟩,⟨(R u96 (R u94 Z1634 94) 96),Z5095,(R u96 (R u94 Z1634 94) 96),(R u96 (R u94 Z1634 94) 96)⟩,⟨(R u111 Z2440 111),Z5725,(R u111 Z2440 111),(R u111 Z2440 111)⟩,⟨Z3585,Z7177,Z3585,Z3585⟩⟩,⟨⟨(R u96 Z804 96),(R Z4824 u93 93),(R u96 Z804 96),(R u96 Z804 96)⟩,⟨Z1833,(R (R (R Z5253 u86 86) u100 100) u115 115),Z1833,Z1833⟩,⟨Z2679,(R Z5843 u115 115),Z2679,Z2679⟩,⟨Z3825,Z7463,Z3825,Z3825⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3830,(R Z7477 u116 116),(R u1 Z5 1)⟩,⟨(R u1 Z823 1),(R Z4842 u100 100),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1838,(R Z5266 u86 86),Z1838,Z1838⟩,⟨Z2684,Z5849,Z2684,Z2684⟩⟩,⟨⟨(R Z190 u100 100),(R (R Z4082 u14 14) u78 78),(R Z7801 u116 116),(R Z190 u100 100)⟩,⟨(R Z1017 u92 92),(R (R (R Z4933 u14 14) u78 78) u86 86),(R Z1017 u92 92),(R Z1017 u92 92)⟩,⟨Z2047,(R Z5394 u90 90),Z2047,Z2047⟩,⟨(R u57 Z2939 57),Z6807,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z386,(R Z4322 u100 100),Z386,Z386⟩,⟨(R u57 Z1248 57),(R (R Z5017 u14 14) u78 78),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2243,(R Z5552 u93 93),Z2243,Z2243⟩,⟨Z3375,Z6967,Z3375,Z3375⟩⟩,⟨⟨(R u28 Z562 28),(R (R Z4733 u14 14) u78 78),(R u28 Z562 28),(R u28 Z562 28)⟩,⟨Z1659,Z5100,Z1659,Z1659⟩,⟨(R u111 Z2448 111),Z5740,(R u111 Z2448 111),(R u111 Z2448 111)⟩,⟨Z3594,(R Z7186 u116 116),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3880,Z7532,(R u65 Z25 65)⟩,⟨Z888,Z4869,Z888,Z888⟩,⟨Z1902,(R Z5318 u90 90),Z1902,Z1902⟩,⟨Z2757,Z5872,Z2757,Z2757⟩⟩,⟨⟨Z286,(R (R Z4114 u14 14) u78 78),Z286,Z286⟩,⟨Z1077,(R (R (R Z4950 u14 14) u78 78) u90 90),Z1077,Z1077⟩,⟨(R Z2082 u100 100),(R Z5413 u90 90),(R Z2082 u100 100),(R Z2082 u100 100)⟩,⟨(R u57 Z3022 57),Z6852,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z456,(R Z4414 u93 93),Z456,Z456⟩,⟨Z1384,(R (R Z5033 u14 14) u78 78),Z1384,Z1384⟩,⟨Z2259,(R Z5662 u100 100),Z2259,Z2259⟩,⟨Z3428,Z7041,Z3428,Z3428⟩⟩,⟨⟨(R Z595 u92 92),(R (R Z4750 u14 14) u78 78),(R Z595 u92 92),(R Z595 u92 92)⟩,⟨Z1724,(R Z5152 u115 115),Z1724,Z1724⟩,⟨(R u57 Z2509 57),Z5760,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3654,Z7229,Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3991,Z7604,(R u1 Z43 1)⟩,⟨Z944,Z4893,Z944,Z944⟩,⟨(R u46 Z1942 46),(R (R Z5352 u90 90) u100 100),(R u46 Z1942 46),(R u46 Z1942 46)⟩,⟨Z2839,(R Z6746 u116 116),Z2839,Z2839⟩⟩,⟨⟨(R u71 Z321 71),Z4176,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u7 Z1148 7),(R (R (R Z4968 u14 14) u78 78) u93 93),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u46 Z2149 46),(R Z5459 u115 115),(R u46 Z2149 46),(R u46 Z2149 46)⟩,⟨(R (R Z3092 u58 58) u64 64),Z6884,(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩,⟨⟨Z503,Z4564,Z503,Z503⟩,⟨(R u28 Z1408 28),(R (R (R Z5049 u14 14) u78 78) u115 115),(R u28 Z1408 28),(R u28 Z1408 28)⟩,⟨(R Z2290 u100 100),(R Z5678 u100 100),(R Z2290 u100 100),(R Z2290 u100 100)⟩,⟨Z3501,Z7068,Z3501,Z3501⟩⟩,⟨⟨(R u7 Z710 7),Z4767,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1764 u100 100),(R Z5178 u115 115),(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨(R (R (R Z2607 u116 116) u118 118) u122 122),Z5787,(R (R (R Z2607 u116 116) u118 118) u122 122),(R (R (R Z2607 u116 116) u118 118) u122 122)⟩,⟨Z3727,Z7279,Z3727,Z3727⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R (R Z4054 u14 14) u78 78) u86 86),(R Z7683 u116 116),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u28 Z979 28),(R (R Z4913 u14 14) u78 78),(R u28 Z979 28),(R u28 Z979 28)⟩,⟨(R u7 Z1996 7),(R Z5372 u90 90),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2878,Z6772,Z2878,Z2878⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4266 u90 90) u100 100),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1195,(R (R (R Z5001 u14 14) u78 78) u100 100),Z1195,Z1195⟩,⟨(R Z2212 u47 47),(R Z5494 u115 115),(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨Z3318,Z6903,Z3318,Z3318⟩⟩,⟨⟨Z543,Z4652,Z543,Z543⟩,⟨(R Z1574 u32 32),(R Z5080 u90 90),(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨(R u111 Z2428 111),(R Z5702 u100 100),(R u111 Z2428 111),(R u111 Z2428 111)⟩,⟨Z3548,Z7153,Z3548,Z3548⟩⟩,⟨⟨(R (R Z779 u14 14) u32 32),(R Z4798 u90 90),(R (R Z779 u14 14) u32 32),(R (R Z779 u14 14) u32 32)⟩,⟨Z1822,(R (R Z5206 u86 86) u90 90),Z1822,Z1822⟩,⟨Z2668,Z5817,Z2668,Z2668⟩,⟨Z3795,(R Z7390 u116 116),Z3795,Z3795⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3839,Z7490,(R u1 Z12 1)⟩,⟨(R u65 Z847 65),(R Z4847 u100 100),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1844,(R Z5275 u86 86),Z1844,Z1844⟩,⟨Z2688,(R Z5854 u115 115),Z2688,Z2688⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4092 u14 14) u78 78),(R Z7825 u116 116),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R Z1021 u92 92) u116 116),(R (R (R Z4937 u14 14) u78 78) u90 90),(R (R Z1021 u92 92) u116 116),(R (R Z1021 u92 92) u116 116)⟩,⟨Z2055,(R (R Z5398 u90 90) u115 115),Z2055,Z2055⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z6816 u116 116),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u1 Z398 1),Z4334,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u28 Z1302 28),(R (R Z5021 u14 14) u78 78),(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨Z2247,(R (R Z5578 u93 93) u115 115),Z2247,Z2247⟩,⟨Z3384,(R Z6990 u116 116),Z3384,Z3384⟩⟩,⟨⟨(R u28 Z566 28),(R (R (R Z4737 u14 14) u78 78) u93 93),(R u28 Z566 28),(R u28 Z566 28)⟩,⟨(R u65 Z1689 65),(R Z5129 u100 100),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u111 Z2452 111),(R Z5745 u115 115),(R u111 Z2452 111),(R u111 Z2452 111)⟩,⟨Z3610,(R Z7200 u116 116),Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3884,Z7547,(R u65 Z30 65)⟩,⟨(R (R Z912 u86 86) u90 90),Z4874,(R (R Z912 u86 86) u90 90),(R (R Z912 u86 86) u90 90)⟩,⟨Z1914,(R Z5324 u90 90),Z1914,Z1914⟩,⟨(R (R Z2766 u118 118) u125 125),Z6720,(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩⟩,⟨⟨(R (R Z298 u78 78) u86 86),(R Z4124 u86 86),(R (R Z298 u78 78) u86 86),(R (R Z298 u78 78) u86 86)⟩,⟨(R (R Z1098 u30 30) u54 54),(R (R Z4955 u14 14) u78 78),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u121 Z2112 121),(R Z5424 u93 93),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u57 Z3032 57),(R Z6861 u116 116),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R Z466 u14 14),(R (R Z4494 u100 100) u115 115),(R Z466 u14 14),(R Z466 u14 14)⟩,⟨(R Z1388 u92 92),(R (R (R Z5037 u14 14) u78 78) u115 115),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2265,(R Z5666 u100 100),Z2265,Z2265⟩,⟨Z3445,Z7047,Z3445,Z3445⟩⟩,⟨⟨Z599,(R Z4754 u93 93),Z599,Z599⟩,⟨Z1736,Z5158,Z1736,Z1736⟩,⟨(R u121 Z2541 121),Z5766,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3663,Z7241,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4010,(R Z7632 u116 116),(R u65 Z64 65)⟩,⟨(R Z966 u115 115),(R Z4897 u115 115),(R Z966 u115 115),(R Z966 u115 115)⟩,⟨Z1963,(R (R Z5357 u90 90) u100 100),Z1963,Z1963⟩,⟨Z2854,Z6751,Z2854,Z2854⟩⟩,⟨⟨(R u71 Z326 71),Z4182,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u71 Z1163 71),(R (R (R Z4977 u14 14) u78 78) u93 93),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2166,Z5474,Z2166,Z2166⟩,⟨(R (R (R Z3121 u92 92) u116 116) u122 122),Z6888,(R (R (R Z3121 u92 92) u116 116) u122 122),(R (R (R Z3121 u92 92) u116 116) u122 122)⟩⟩,⟨⟨Z518,Z4584,Z518,Z518⟩,⟨(R (R u28 Z1415 28) u32 32),(R (R Z5053 u14 14) u78 78),(R (R u28 Z1415 28) u32 32),(R (R u28 Z1415 28) u32 32)⟩,⟨Z2295,(R Z5686 u100 100),Z2295,Z2295⟩,⟨Z3517,Z7083,Z3517,Z3517⟩⟩,⟨⟨(R u7 Z722 7),(R Z4773 u86 86),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1788,(R Z5184 u115 115),Z1788,Z1788⟩,⟨(R (R (R Z2612 u116 116) u118 118) u122 122),(R Z5797 u115 115),(R (R (R Z2612 u116 116) u118 118) u122 122),(R (R (R Z2612 u116 116) u118 118) u122 122)⟩,⟨Z3775,(R Z7318 u116 116),Z3775,Z3775⟩⟩⟩,⟨⟨⟨Z141,(R (R (R Z4059 u14 14) u78 78) u90 90),(R Z7728 u116 116),Z141⟩,⟨Z983,(R (R Z4917 u14 14) u78 78),Z983,Z983⟩,⟨(R u71 Z2013 71),(R Z5379 u90 90),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z2897,Z6779,Z2897,Z2897⟩⟩,⟨⟨(R u7 Z343 7),(R Z4278 u90 90),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R Z1207 u32 32),(R (R Z5005 u14 14) u78 78),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2219,(R Z5501 u115 115),Z2219,Z2219⟩,⟨Z3328,Z6908,Z3328,Z3328⟩⟩,⟨⟨Z547,Z4666,Z547,Z547⟩,⟨(R u96 Z1585 96),(R Z5085 u90 90),(R u96 Z1585 96),(R u96 Z1585 96)⟩,⟨(R u111 Z2432 111),Z5709,(R u111 Z2432 111),(R u111 Z2432 111)⟩,⟨Z3564,Z7159,Z3564,Z3564⟩⟩,⟨⟨(R (R Z784 u14 14) u32 32),Z4805,(R (R Z784 u14 14) u32 32),(R (R Z784 u14 14) u32 32)⟩,⟨Z1826,(R Z5218 u86 86),Z1826,Z1826⟩,⟨Z2672,Z5825,Z2672,Z2672⟩,⟨Z3803,Z7405,Z3803,Z3803⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3859,Z7506,(R u1 Z16 1)⟩,⟨(R u65 Z854 65),Z4853,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1879,(R Z5296 u86 86),Z1879,Z1879⟩,⟨Z2692,Z5861,Z2692,Z2692⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R (R Z4102 u14 14) u78 78) u115 115),(R Z7842 u116 116),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1032,(R (R (R Z4942 u14 14) u78 78) u90 90),Z1032,Z1032⟩,⟨Z2070,(R (R Z5403 u90 90) u115 115),Z2070,Z2070⟩,⟨(R u121 Z2961 121),Z6825,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u65 Z422 65),Z4343,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u28 Z1346 28),(R (R Z5025 u14 14) u78 78),(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨Z2251,(R Z5585 u93 93),Z2251,Z2251⟩,⟨Z3390,(R Z7014 u116 116),Z3390,Z3390⟩⟩,⟨⟨Z577,(R (R Z4742 u14 14) u78 78),Z577,Z577⟩,⟨(R u65 Z1698 65),(R Z5135 u100 100),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2472,Z5749,Z2472,Z2472⟩,⟨Z3633,Z7206,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z3974 u14 14) u78 78),(R Z7566 u116 116),(R u65 Z34 65)⟩,⟨Z917,(R Z4884 u115 115),Z917,Z917⟩,⟨Z1923,(R (R Z5329 u90 90) u93 93),Z1923,Z1923⟩,⟨(R Z2771 u125 125),Z6732,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u7 Z309 7),Z4130,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u7 Z1132 7),(R (R Z4959 u14 14) u78 78),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u121 Z2121 121),(R Z5445 u100 100),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z3047 121),(R Z6867 u116 116),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R Z488 u78 78),Z4524,(R Z488 u78 78),(R Z488 u78 78)⟩,⟨(R Z1392 u92 92),(R (R Z5041 u14 14) u78 78),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2274,(R Z5670 u100 100),Z2274,Z2274⟩,⟨Z3470,Z7054,Z3470,Z3470⟩⟩,⟨⟨Z625,Z4759,Z625,Z625⟩,⟨Z1755,Z5165,Z1755,Z1755⟩,⟨(R Z2556 u115 115),(R Z5779 u115 115),(R Z2556 u115 115),(R Z2556 u115 115)⟩,⟨Z3690,Z7259,Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4023,Z7653,(R u65 Z68 65)⟩,⟨Z971,Z4902,Z971,Z971⟩,⟨(R (R Z1975 u110 110) u118 118),(R (R Z5362 u90 90) u100 100),(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,⟨Z2865,Z6757,Z2865,Z2865⟩⟩,⟨⟨(R u71 Z330 71),(R Z4212 u86 86),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u71 Z1171 71),(R (R (R Z4993 u14 14) u78 78) u100 100),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R (R Z2185 u110 110) u122 122),Z5482,(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,⟨(R (R Z3233 u61 61) u64 64),Z6893,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨Z525,Z4600,Z525,Z525⟩,⟨(R (R Z1469 u30 30) u61 61),(R (R Z5057 u86 86) u90 90),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u111 Z2336 111),(R Z5692 u100 100),(R u111 Z2336 111),(R u111 Z2336 111)⟩,⟨Z3524,Z7103,Z3524,Z3524⟩⟩,⟨⟨(R u111 (R u71 Z740 71) 111),(R Z4784 u90 90),(R u111 (R u71 Z740 71) 111),(R u111 (R u71 Z740 71) 111)⟩,⟨(R Z1813 u100 100),Z5190,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2629,(R Z5802 u115 115),Z2629,Z2629⟩,⟨Z3782,Z7331,Z3782,Z3782⟩⟩⟩,⟨⟨⟨Z163,(R (R (R Z4066 u14 14) u78 78) u93 93),(R Z7774 u116 116),Z163⟩,⟨(R u28 Z987 28),(R (R (R (R Z4921 u14 14) u78 78) u86 86) u90 90),(R u28 Z987 28),(R u28 Z987 28)⟩,⟨(R u111 (R u71 Z2021 71) 111),(R Z5383 u90 90),(R u111 (R u71 Z2021 71) 111),(R u111 (R u71 Z2021 71) 111)⟩,⟨(R Z2903 u64 64),(R Z6791 u116 116),(R Z2903 u64 64),(R Z2903 u64 64)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4291 u90 90),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u96 Z1217 96),(R (R Z5009 u14 14) u78 78),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨Z2224,Z5507,Z2224,Z2224⟩,⟨Z3351,(R Z6915 u116 116),Z3351,Z3351⟩⟩,⟨⟨(R u28 Z552 28),Z4671,(R u28 Z552 28),(R u28 Z552 28)⟩,⟨Z1597,(R Z5090 u100 100),Z1597,Z1597⟩,⟨(R u111 Z2437 111),(R Z5720 u115 115),(R u111 Z2437 111),(R u111 Z2437 111)⟩,⟨Z3581,Z7174,Z3581,Z3581⟩⟩,⟨⟨(R u96 Z801 96),Z4812,(R u96 Z801 96),(R u96 Z801 96)⟩,⟨Z1830,(R (R Z5233 u86 86) u93 93),Z1830,Z1830⟩,⟨Z2676,Z5840,Z2676,Z2676⟩,⟨Z3818,(R Z7442 u116 116),Z3818,Z3818⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3863,Z7516,(R u65 Z20 65)⟩,⟨Z877,Z4861,Z877,Z877⟩,⟨Z1897,(R Z5310 u86 86),Z1897,Z1897⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z5866 u115 115),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨Z247,(R (R Z4107 u14 14) u78 78),Z247,Z247⟩,⟨(R (R Z1070 u86 86) u93 93),(R (R (R Z4946 u14 14) u78 78) u90 90),(R (R Z1070 u86 86) u93 93),(R (R Z1070 u86 86) u93 93)⟩,⟨(R Z2077 u100 100),(R (R Z5408 u90 90) u115 115),(R Z2077 u100 100),(R Z2077 u100 100)⟩,⟨Z3018,(R Z6837 u116 116),Z3018,Z3018⟩⟩,⟨⟨(R u65 Z430 65),Z4359,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1358,(R (R Z5029 u14 14) u78 78),Z1358,Z1358⟩,⟨Z2255,(R Z5656 u100 100),Z2255,Z2255⟩,⟨Z3422,(R Z7032 u116 116),Z3422,Z3422⟩⟩,⟨⟨Z587,(R (R (R Z4746 u14 14) u78 78) u115 115),Z587,Z587⟩,⟨(R u65 Z1704 65),Z5146,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u111 Z2489 111),Z5755,(R u111 Z2489 111),(R u111 Z2489 111)⟩,⟨Z3647,Z7223,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3980,Z7584,(R u1 Z38 1)⟩,⟨Z940,Z4888,Z940,Z940⟩,⟨Z1928,(R (R (R Z5335 u90 90) u93 93) u115 115),Z1928,Z1928⟩,⟨Z2830,Z6741,Z2830,Z2830⟩⟩,⟨⟨(R u7 Z317 7),Z4162,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u7 Z1141 7),(R (R Z4963 u14 14) u78 78),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u121 Z2128 121),(R Z5451 u100 100),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z3060 121),(R Z6876 u116 116),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R (R Z492 u78 78) u90 90),Z4554,(R (R Z492 u78 78) u90 90),(R (R Z492 u78 78) u90 90)⟩,⟨(R u28 Z1398 28),(R (R Z5045 u14 14) u78 78),(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨Z2281,(R Z5674 u100 100),Z2281,Z2281⟩,⟨Z3475,Z7061,Z3475,Z3475⟩⟩,⟨⟨(R (R Z649 u78 78) u93 93),(R Z4763 u115 115),(R (R Z649 u78 78) u93 93),(R (R Z649 u78 78) u93 93)⟩,⟨(R Z1759 u100 100),Z5174,(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R (R Z2582 u54 54) u58 58),Z5783,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,⟨Z3708,Z7267,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4039,Z7672,(R u7 (R u1 Z89 1) 7)⟩,⟨(R u28 Z975 28),(R (R Z4906 u14 14) u78 78),(R u28 Z975 28),(R u28 Z975 28)⟩,⟨(R u7 Z1984 7),(R Z5367 u90 90),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R Z2874 u115 115),(R Z6762 u116 116),(R Z2874 u115 115),(R Z2874 u115 115)⟩⟩,⟨⟨Z334,(R Z4246 u86 86),Z334,Z334⟩,⟨Z1177,(R (R (R (R Z4997 u14 14) u78 78) u100 100) u115 115),Z1177,Z1177⟩,⟨Z2189,Z5490,Z2189,Z2189⟩,⟨(R u111 Z3256 111),Z6897,(R u111 Z3256 111),(R u111 Z3256 111)⟩⟩,⟨⟨Z535,Z4616,Z535,Z535⟩,⟨Z1553,(R Z5073 u90 90),Z1553,Z1553⟩,⟨(R u62 (R u46 Z2356 46) 62),(R (R Z5698 u100 100) u115 115),(R u62 (R u46 Z2356 46) 62),(R u62 (R u46 Z2356 46) 62)⟩,⟨Z3534,Z7111,Z3534,Z3534⟩⟩,⟨⟨(R u71 Z748 71),(R Z4792 u90 90),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1817 u115 115),(R (R Z5200 u86 86) u90 90),(R Z1817 u115 115),(R Z1817 u115 115)⟩,⟨Z2637,(R Z5809 u115 115),Z2637,Z2637⟩,⟨Z3787,(R Z7375 u116 116),Z3787,Z3787⟩⟩⟩,⟨⟨⟨Z181,(R (R (R Z4076 u14 14) u78 78) u100 100),(R Z7792 u116 116),Z181⟩,⟨Z997,(R (R (R Z4927 u14 14) u78 78) u86 86),Z997,Z997⟩,⟨Z2035,(R Z5389 u90 90),Z2035,Z2035⟩,⟨(R (R (R Z2926 u116 116) u118 118) u128 128),Z6799,(R (R (R Z2926 u116 116) u118 118) u128 128),(R (R (R Z2926 u116 116) u118 118) u128 128)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4306 u90 90),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u96 Z1228 96),(R (R Z5013 u14 14) u78 78),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨(R u111 Z2233 111),(R Z5535 u93 93),(R u111 Z2233 111),(R u111 Z2233 111)⟩,⟨Z3357,Z6952,Z3357,Z3357⟩⟩,⟨⟨(R u28 Z556 28),(R Z4702 u115 115),(R u28 Z556 28),(R u28 Z556 28)⟩,⟨(R u96 (R u94 Z1635 94) 96),Z5096,(R u96 (R u94 Z1635 94) 96),(R u96 (R u94 Z1635 94) 96)⟩,⟨(R u111 Z2441 111),Z5729,(R u111 Z2441 111),(R u111 Z2441 111)⟩,⟨Z3586,Z7179,Z3586,Z3586⟩⟩,⟨⟨(R Z806 u78 78),(R Z4838 u100 100),(R Z806 u78 78),(R Z806 u78 78)⟩,⟨Z1834,(R (R Z5254 u86 86) u100 100),Z1834,Z1834⟩,⟨Z2680,(R Z5844 u115 115),Z2680,Z2680⟩,⟨Z3826,(R Z7466 u116 116),Z3826,Z3826⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3833,(R Z7481 u116 116),(R u1 Z6 1)⟩,⟨(R u65 Z840 65),(R Z4843 u100 100),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1839,(R Z5268 u86 86),Z1839,Z1839⟩,⟨Z2685,Z5850,Z2685,Z2685⟩⟩,⟨⟨(R Z191 u100 100),(R (R Z4084 u14 14) u78 78),(R Z7810 u116 116),(R Z191 u100 100)⟩,⟨(R (R Z1018 u92 92) u116 116),(R (R (R Z4934 u14 14) u78 78) u86 86),(R (R Z1018 u92 92) u116 116),(R (R Z1018 u92 92) u116 116)⟩,⟨Z2052,(R Z5395 u90 90),Z2052,Z2052⟩,⟨(R u57 Z2941 57),Z6811,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z387,Z4327,Z387,Z387⟩,⟨(R u121 Z1276 121),(R (R Z5018 u14 14) u78 78),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2244,(R Z5557 u93 93),Z2244,Z2244⟩,⟨Z3376,Z6978,Z3376,Z3376⟩⟩,⟨⟨(R u28 Z563 28),(R (R (R Z4734 u14 14) u78 78) u86 86),(R u28 Z563 28),(R u28 Z563 28)⟩,⟨(R u1 Z1663 1),(R Z5108 u93 93),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u111 Z2449 111),Z5741,(R u111 Z2449 111),(R u111 Z2449 111)⟩,⟨Z3596,Z7187,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3881,(R Z7537 u116 116),(R u65 Z26 65)⟩,⟨Z894,Z4870,Z894,Z894⟩,⟨Z1903,(R Z5319 u90 90),Z1903,Z1903⟩,⟨Z2758,Z6713,Z2758,Z2758⟩⟩,⟨⟨(R (R Z294 u78 78) u86 86),(R (R Z4115 u14 14) u78 78),(R (R Z294 u78 78) u86 86),(R (R Z294 u78 78) u86 86)⟩,⟨Z1079,(R (R (R Z4951 u14 14) u78 78) u90 90),Z1079,Z1079⟩,⟨Z2083,(R Z5414 u90 90),Z2083,Z2083⟩,⟨(R u57 Z3029 57),(R Z6854 u116 116),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R Z462 u14 14),(R Z4476 u100 100),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1385,(R (R Z5034 u14 14) u78 78),Z1385,Z1385⟩,⟨Z2260,(R Z5663 u100 100),Z2260,Z2260⟩,⟨Z3430,Z7042,Z3430,Z3430⟩⟩,⟨⟨(R Z596 u92 92),(R Z4751 u86 86),(R Z596 u92 92),(R Z596 u92 92)⟩,⟨Z1726,Z5154,Z1726,Z1726⟩,⟨(R u57 Z2512 57),Z5761,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3656,Z7231,Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4002 u100 100),Z7613,(R u1 Z45 1)⟩,⟨Z945,(R Z4894 u115 115),Z945,Z945⟩,⟨Z1951,(R (R Z5353 u90 90) u100 100),Z1951,Z1951⟩,⟨Z2848,Z6748,Z2848,Z2848⟩⟩,⟨⟨(R u71 Z322 71),Z4177,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u7 Z1149 7),(R (R (R Z4969 u14 14) u78 78) u93 93),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u46 Z2154 46),Z5462,(R u46 Z2154 46),(R u46 Z2154 46)⟩,⟨(R (R (R Z3118 u116 116) u122 122) u128 128),Z6885,(R (R (R Z3118 u116 116) u122 122) u128 128),(R (R (R Z3118 u116 116) u122 122) u128 128)⟩⟩,⟨⟨Z514,Z4568,Z514,Z514⟩,⟨(R u28 Z1409 28),(R (R (R Z5050 u14 14) u78 78) u115 115),(R u28 Z1409 28),(R u28 Z1409 28)⟩,⟨(R Z2292 u100 100),(R Z5679 u100 100),(R Z2292 u100 100),(R Z2292 u100 100)⟩,⟨Z3503,Z7075,Z3503,Z3503⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z4768 u86 86) u90 90),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1765,Z5180,Z1765,Z1765⟩,⟨(R (R (R Z2608 u116 116) u118 118) u122 122),Z5788,(R (R (R Z2608 u116 116) u118 118) u122 122),(R (R (R Z2608 u116 116) u118 118) u122 122)⟩,⟨Z3756,(R Z7281 u116 116),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R (R Z4055 u14 14) u78 78) u86 86),(R Z7687 u116 116),(R u71 (R u65 Z125 65) 71)⟩,⟨Z980,(R (R Z4914 u14 14) u78 78),Z980,Z980⟩,⟨(R u71 Z2007 71),(R Z5373 u90 90),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z2884,Z6774,Z2884,Z2884⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4267 u90 90) u100 100),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1203 u32 32),(R (R Z5002 u14 14) u78 78),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2213,Z5496,Z2213,Z2213⟩,⟨Z3321,Z6904,Z3321,Z3321⟩⟩,⟨⟨Z544,(R Z4654 u115 115),Z544,Z544⟩,⟨(R Z1577 u32 32),(R Z5081 u90 90),(R Z1577 u32 32),(R Z1577 u32 32)⟩,⟨(R u111 Z2429 111),(R Z5704 u100 100),(R u111 Z2429 111),(R u111 Z2429 111)⟩,⟨Z3550,Z7154,Z3550,Z3550⟩⟩,⟨⟨(R (R Z781 u14 14) u32 32),(R Z4801 u100 100),(R (R Z781 u14 14) u32 32),(R (R Z781 u14 14) u32 32)⟩,⟨Z1823,(R (R Z5207 u86 86) u90 90),Z1823,Z1823⟩,⟨Z2669,(R Z5818 u115 115),Z2669,Z2669⟩,⟨Z3799,(R Z7393 u116 116),Z3799,Z3799⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3840,Z7494,(R u1 Z13 1)⟩,⟨(R u65 Z849 65),(R Z4848 u100 100),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1871,(R Z5283 u86 86),Z1871,Z1871⟩,⟨Z2689,(R Z5855 u115 115),Z2689,Z2689⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4096 u14 14) u78 78),Z7826,(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R Z1022 u92 92) u116 116),(R (R (R (R Z4938 u14 14) u78 78) u90 90) u93 93),(R (R Z1022 u92 92) u116 116),(R (R Z1022 u92 92) u116 116)⟩,⟨Z2058,(R Z5400 u90 90),Z2058,Z2058⟩,⟨(R u121 Z2955 121),Z6818,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u65 Z415 65),Z4335,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R Z1313 u30 30) u58 58),(R (R Z5022 u14 14) u78 78),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨Z2248,(R (R Z5579 u93 93) u115 115),Z2248,Z2248⟩,⟨Z3385,Z7009,Z3385,Z3385⟩⟩,⟨⟨Z573,(R (R (R Z4739 u14 14) u78 78) u100 100),Z573,Z573⟩,⟨(R u65 Z1692 65),(R Z5131 u100 100),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u111 Z2453 111),(R Z5746 u115 115),(R u111 Z2453 111),(R u111 Z2453 111)⟩,⟨Z3611,Z7202,Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3885,(R Z7550 u116 116),(R u65 Z31 65)⟩,⟨(R Z913 u86 86),Z4875,(R Z913 u86 86),(R Z913 u86 86)⟩,⟨Z1919,(R Z5325 u90 90),Z1919,Z1919⟩,⟨(R (R Z2767 u118 118) u125 125),Z6724,(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4126 u90 90),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R (R Z1101 u30 30) u54 54),(R (R Z4956 u14 14) u78 78),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u121 Z2115 121),(R Z5429 u93 93),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u57 Z3033 57),Z6863,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z470,(R (R Z4496 u100 100) u115 115),Z470,Z470⟩,⟨(R Z1389 u92 92),(R (R Z5038 u14 14) u78 78),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2269,(R (R Z5667 u100 100) u115 115),Z2269,Z2269⟩,⟨Z3446,Z7048,Z3446,Z3446⟩⟩,⟨⟨Z615,(R Z4756 u100 100),Z615,Z615⟩,⟨Z1743,Z5162,Z1743,Z1743⟩,⟨(R u121 Z2542 121),Z5771,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3665,Z7242,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4014,Z7636,(R u65 Z65 65)⟩,⟨(R Z968 u115 115),Z4898,(R Z968 u115 115),(R Z968 u115 115)⟩,⟨(R (R Z1971 u110 110) u118 118),(R (R (R Z5358 u90 90) u100 100) u115 115),(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,⟨Z2855,Z6752,Z2855,Z2855⟩⟩,⟨⟨(R u71 Z327 71),Z4184,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u71 Z1165 71),(R (R (R Z4978 u14 14) u78 78) u93 93),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2171,Z5475,Z2171,Z2171⟩,⟨(R (R (R (R Z3123 u92 92) u116 116) u122 122) u128 128),Z6889,(R (R (R (R Z3123 u92 92) u116 116) u122 122) u128 128),(R (R (R (R Z3123 u92 92) u116 116) u122 122) u128 128)⟩⟩,⟨⟨Z519,Z4587,Z519,Z519⟩,⟨(R (R u28 Z1419 28) u32 32),(R (R Z5054 u14 14) u78 78),(R (R u28 Z1419 28) u32 32),(R (R u28 Z1419 28) u32 32)⟩,⟨(R u46 Z2304 46),(R (R Z5688 u100 100) u115 115),(R u46 Z2304 46),(R u46 Z2304 46)⟩,⟨Z3519,Z7084,Z3519,Z3519⟩⟩,⟨⟨(R u71 Z733 71),(R Z4775 u86 86),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1789,(R Z5185 u115 115),Z1789,Z1789⟩,⟨Z2619,Z5799,Z2619,Z2619⟩,⟨Z3776,Z7325,Z3776,Z3776⟩⟩⟩,⟨⟨⟨Z156,(R (R (R Z4060 u14 14) u78 78) u90 90),(R Z7732 u116 116),Z156⟩,⟨(R u28 Z984 28),(R (R Z4918 u14 14) u78 78),(R u28 Z984 28),(R u28 Z984 28)⟩,⟨(R u71 Z2016 71),(R Z5380 u90 90),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R Z2899 u54 54) u64 64),Z6786,(R (R Z2899 u54 54) u64 64),(R (R Z2899 u54 54) u64 64)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4283 u90 90),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R Z1208 u32 32),(R (R Z5006 u14 14) u78 78),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R u111 Z2220 111),(R Z5502 u115 115),(R u111 Z2220 111),(R u111 Z2220 111)⟩,⟨Z3333,Z6911,Z3333,Z3333⟩⟩,⟨⟨Z548,Z4667,Z548,Z548⟩,⟨(R u96 Z1586 96),(R Z5086 u90 90),(R u96 Z1586 96),(R u96 Z1586 96)⟩,⟨(R u111 Z2433 111),Z5710,(R u111 Z2433 111),(R u111 Z2433 111)⟩,⟨Z3566,(R Z7168 u116 116),Z3566,Z3566⟩⟩,⟨⟨(R u96 Z790 96),Z4806,(R u96 Z790 96),(R u96 Z790 96)⟩,⟨Z1827,(R Z5219 u86 86),Z1827,Z1827⟩,⟨Z2673,(R Z5831 u115 115),Z2673,Z2673⟩,⟨Z3805,(R Z7409 u116 116),Z3805,Z3805⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3860,Z7508,(R u1 Z17 1)⟩,⟨(R u65 Z856 65),Z4855,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1885,(R Z5301 u86 86),Z1885,Z1885⟩,⟨Z2719,Z5862,Z2719,Z2719⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R (R Z4103 u14 14) u78 78) u115 115),(R Z7844 u116 116),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1044,(R (R (R Z4943 u14 14) u78 78) u90 90),Z1044,Z1044⟩,⟨Z2071,(R Z5405 u90 90),Z2071,Z2071⟩,⟨(R u121 Z2962 121),(R Z6827 u116 116),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u65 Z424 65),Z4347,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u28 Z1347 28),(R (R Z5026 u14 14) u78 78),(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨Z2252,(R Z5653 u100 100),Z2252,Z2252⟩,⟨Z3412,Z7017,Z3412,Z3412⟩⟩,⟨⟨Z579,(R (R Z4743 u14 14) u78 78),Z579,Z579⟩,⟨(R u65 Z1700 65),(R Z5136 u100 100),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R Z2479 u47 47) u64 64),Z5750,(R (R Z2479 u47 47) u64 64),(R (R Z2479 u47 47) u64 64)⟩,⟨Z3642,(R Z7213 u116 116),Z3642,Z3642⟩⟩⟩,⟨⟨⟨Z35,(R (R Z3975 u14 14) u78 78),Z7569,Z35⟩,⟨Z924,Z4885,Z924,Z924⟩,⟨Z1924,(R (R Z5331 u90 90) u93 93),Z1924,Z1924⟩,⟨Z2825,Z6733,Z2825,Z2825⟩⟩,⟨⟨(R u7 Z314 7),Z4131,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u7 Z1135 7),(R (R Z4960 u14 14) u78 78),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u121 Z2123 121),(R Z5446 u100 100),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z3048 121),Z6869,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R (R Z489 u78 78) u90 90),Z4528,(R (R Z489 u78 78) u90 90),(R (R Z489 u78 78) u90 90)⟩,⟨Z1393,(R (R (R Z5042 u14 14) u78 78) u115 115),Z1393,Z1393⟩,⟨Z2275,(R Z5671 u100 100),Z2275,Z2275⟩,⟨Z3471,Z7055,Z3471,Z3471⟩⟩,⟨⟨Z638,Z4760,Z638,Z638⟩,⟨Z1756,Z5170,Z1756,Z1756⟩,⟨Z2560,(R Z5780 u115 115),Z2560,Z2560⟩,⟨Z3691,(R Z7263 u116 116),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4028,Z7668,(R u65 Z69 65)⟩,⟨(R u28 Z972 28),Z4903,(R u28 Z972 28),(R u28 Z972 28)⟩,⟨(R (R Z1976 u110 110) u118 118),(R Z5364 u90 90),(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,⟨Z2866,Z6758,Z2866,Z2866⟩⟩,⟨⟨(R u71 Z331 71),(R Z4224 u86 86),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u71 Z1172 71),(R (R (R Z4994 u14 14) u78 78) u100 100),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z2186 u122 122),Z5485,(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨(R (R (R Z3234 u47 47) u61 61) u64 64),Z6894,(R (R (R Z3234 u47 47) u61 61) u64 64),(R (R (R Z3234 u47 47) u61 61) u64 64)⟩⟩,⟨⟨Z526,Z4607,Z526,Z526⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5058 u86 86),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R (R Z2346 u110 110) u125 125),(R (R Z5693 u100 100) u115 115),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3528,(R Z7105 u116 116),Z3528,Z3528⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z4787 u90 90) u100 100),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R (R Z1814 u100 100) u115 115),Z5192,(R (R Z1814 u100 100) u115 115),(R (R Z1814 u100 100) u115 115)⟩,⟨Z2632,Z5804,Z2632,Z2632⟩,⟨Z3783,(R Z7341 u116 116),Z3783,Z3783⟩⟩⟩,⟨⟨⟨Z164,(R (R (R Z4067 u14 14) u78 78) u93 93),Z7777,Z164⟩,⟨(R u28 Z988 28),(R (R (R Z4922 u14 14) u78 78) u86 86),(R u28 Z988 28),(R u28 Z988 28)⟩,⟨(R u71 Z2022 71),(R (R Z5385 u90 90) u115 115),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R (R Z2904 u54 54) u64 64),Z6793,(R (R Z2904 u54 54) u64 64),(R (R Z2904 u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4292 u90 90),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u96 Z1225 96),(R (R Z5010 u14 14) u78 78),(R u96 Z1225 96),(R u96 Z1225 96)⟩,⟨(R u111 Z2226 111),(R (R Z5522 u93 93) u100 100),(R u111 Z2226 111),(R u111 Z2226 111)⟩,⟨Z3352,Z6916,Z3352,Z3352⟩⟩,⟨⟨Z553,(R Z4676 u115 115),Z553,Z553⟩,⟨Z1598,Z5092,Z1598,Z1598⟩,⟨(R u111 Z2438 111),Z5722,(R u111 Z2438 111),(R u111 Z2438 111)⟩,⟨Z3582,Z7175,Z3582,Z3582⟩⟩,⟨⟨Z802,(R Z4815 u93 93),Z802,Z802⟩,⟨Z1831,(R (R Z5248 u86 86) u100 100),Z1831,Z1831⟩,⟨Z2677,Z5841,Z2677,Z2677⟩,⟨Z3823,Z7454,Z3823,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3866,Z7518,(R u65 Z21 65)⟩,⟨Z879,Z4862,Z879,Z879⟩,⟨Z1898,(R (R Z5313 u90 90) u93 93),Z1898,Z1898⟩,⟨(R (R Z2743 u54 54) u61 61),(R Z5868 u115 115),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R Z268 u14 14),(R (R Z4108 u14 14) u78 78),(R Z268 u14 14),(R Z268 u14 14)⟩,⟨(R Z1072 u86 86),(R (R (R (R Z4947 u14 14) u78 78) u90 90) u115 115),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R Z2078 u100 100),(R (R Z5409 u90 90) u115 115),(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨(R u57 Z3019 57),Z6838,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u65 Z431 65),Z4362,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1378,(R (R Z5030 u14 14) u78 78),Z1378,Z1378⟩,⟨Z2256,(R (R Z5658 u100 100) u115 115),Z2256,Z2256⟩,⟨Z3424,Z7037,Z3424,Z3424⟩⟩,⟨⟨Z590,(R (R Z4747 u14 14) u78 78),Z590,Z590⟩,⟨Z1706,Z5148,Z1706,Z1706⟩,⟨Z2498,Z5757,Z2498,Z2498⟩,⟨Z3649,(R Z7225 u116 116),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z3986 u90 90),(R Z7586 u116 116),(R u1 Z39 1)⟩,⟨Z941,(R Z4889 u115 115),Z941,Z941⟩,⟨Z1931,(R (R Z5337 u90 90) u93 93),Z1931,Z1931⟩,⟨Z2834,Z6742,Z2834,Z2834⟩⟩,⟨⟨(R u71 Z318 71),Z4164,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u7 Z1143 7),(R (R Z4964 u14 14) u78 78),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2131,(R Z5452 u100 100),Z2131,Z2131⟩,⟨(R Z3069 u115 115),(R Z6879 u116 116),(R Z3069 u115 115),(R Z3069 u115 115)⟩⟩,⟨⟨Z493,Z4556,Z493,Z493⟩,⟨(R u28 Z1402 28),(R (R Z5046 u14 14) u78 78),(R u28 Z1402 28),(R u28 Z1402 28)⟩,⟨Z2284,(R (R Z5675 u100 100) u115 115),Z2284,Z2284⟩,⟨Z3489,Z7063,Z3489,Z3489⟩⟩,⟨⟨(R Z651 u93 93),Z4764,(R Z651 u93 93),(R Z651 u93 93)⟩,⟨(R Z1760 u100 100),Z5175,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R (R Z2585 u54 54) u58 58),Z5784,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3716,(R Z7270 u116 116),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4042,(R Z7676 u116 116),(R u7 (R u1 Z99 1) 7)⟩,⟨Z976,(R (R (R Z4909 u14 14) u78 78) u100 100),Z976,Z976⟩,⟨(R u7 Z1987 7),(R (R Z5368 u90 90) u115 115),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2875,Z6763,Z2875,Z2875⟩⟩,⟨⟨(R u7 Z335 7),(R Z4254 u90 90),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1182,(R (R (R Z4998 u14 14) u78 78) u100 100),Z1182,Z1182⟩,⟨Z2198,Z5491,Z2198,Z2198⟩,⟨(R u111 Z3257 111),(R Z6899 u116 116),(R u111 Z3257 111),(R u111 Z3257 111)⟩⟩,⟨⟨Z538,Z4622,Z538,Z538⟩,⟨Z1564,(R (R Z5076 u90 90) u100 100),Z1564,Z1564⟩,⟨(R u62 (R u46 Z2360 46) 62),(R (R Z5699 u100 100) u115 115),(R u62 (R u46 Z2360 46) 62),(R u62 (R u46 Z2360 46) 62)⟩,⟨Z3545,Z7138,Z3545,Z3545⟩⟩,⟨⟨(R u111 (R u71 Z749 71) 111),(R Z4793 u90 90),(R u111 (R u71 Z749 71) 111),(R u111 (R u71 Z749 71) 111)⟩,⟨Z1819,(R (R Z5201 u86 86) u90 90),Z1819,Z1819⟩,⟨Z2638,(R Z5810 u115 115),Z2638,Z2638⟩,⟨Z3789,Z7378,Z3789,Z3789⟩⟩⟩,⟨⟨⟨Z184,(R (R Z4078 u14 14) u78 78),Z7793,Z184⟩,⟨Z999,(R (R (R Z4929 u14 14) u78 78) u86 86),Z999,Z999⟩,⟨Z2041,(R Z5390 u90 90),Z2041,Z2041⟩,⟨(R (R Z2927 u116 116) u118 118),Z6800,(R (R Z2927 u116 116) u118 118),(R (R Z2927 u116 116) u118 118)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4308 u90 90),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R Z1231 u86 86),(R (R Z5014 u14 14) u78 78),(R Z1231 u86 86),(R Z1231 u86 86)⟩,⟨(R u111 Z2234 111),(R Z5540 u93 93),(R u111 Z2234 111),(R u111 Z2234 111)⟩,⟨Z3359,Z6953,Z3359,Z3359⟩⟩,⟨⟨Z557,Z4714,Z557,Z557⟩,⟨(R u96 Z1640 96),(R Z5097 u115 115),(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨(R u111 Z2443 111),(R Z5733 u115 115),(R u111 Z2443 111),(R u111 Z2443 111)⟩,⟨Z3589,Z7181,Z3589,Z3589⟩⟩,⟨⟨Z811,(R Z4839 u100 100),Z811,Z811⟩,⟨Z1835,(R (R Z5256 u86 86) u100 100),Z1835,Z1835⟩,⟨Z2681,(R Z5845 u115 115),Z2681,Z2681⟩,⟨Z3827,Z7469,Z3827,Z3827⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34316 ok34316)
