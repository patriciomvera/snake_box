import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H4_R1_H3_R1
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
private def s41679 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3350935) (lf 7305604288900155785236) (lf 90117)) (node (lf 12013838499) (lf 981902375839809622) (lf 12013838499) (lf 12013838499)) (node (lf 14027366537) (lf 1035951066443415580) (lf 14027366537) (lf 14027366537)) (node (lf 15504007363) (lf 8265105227498765598796) (lf 15504007363) (lf 15504007363))) (node (node (lf 10268844169) (lf 3359091) (lf 8781505945485701529622) (lf 10268844169)) (node (lf 7046832169) (lf 1053925882802176024) (lf 7046832169) (lf 7046832169)) (node (lf 12396716473473078771728) (lf 8265123222106065813544) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 130857656139946) (lf 9372062999808240975958) (lf 130857656139946) (lf 130857656139946))) (node (node (lf 1204243) (lf 123151744991239) (lf 8191246172719034187814) (lf 1204243)) (node (lf 11216124826914795094032) (lf 9150503878454858579992) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 135804250415303) (lf 131948912001076) (lf 135804250415303) (lf 135804250415303)) (node (lf 2023543) (lf 675614717875765256) (lf 2023543) (lf 2023543))) (node (node (lf 5972959257) (lf 136348502523956) (lf 5972959257) (lf 5972959257)) (node (lf 17114325175) (lf 100059182432284) (lf 17114325175) (lf 17114325175)) (node (lf 794715) (lf 8412634131997808754742) (lf 794715) (lf 794715)) (node (lf 3244303) (lf 6272559594774731063308) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1204359) (lf 3244369) (lf 6272631656766815633428) (lf 1204359)) (node (lf 125905424130181) (lf 1026940571136852058) (lf 125905424130181) (lf 125905424130181)) (node (lf 129206509478091) (lf 92362466754600) (lf 129206509478091) (lf 129206509478091)) (node (lf 1892455) (lf 9150621000632472748108) (lf 1892455) (lf 1892455))) (node (node (lf 42334217805837) (lf 3441023) (lf 7969732114849716273178) (lf 42334217805837)) (node (lf 58827831894059) (lf 9150341748868272947224) (lf 58827831894059) (lf 58827831894059)) (node (lf 132506252353681) (lf 112155286732844) (lf 132506252353681) (lf 132506252353681)) (node (lf 132507192090855) (lf 9371972933313251541088) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 46731190542357) (lf 819747500218302504) (lf 8781559999676346351658) (lf 46731190542357)) (node (lf 3557072917) (lf 8855401009271242670104) (lf 3557072917) (lf 3557072917)) (node (lf 53332287348821) (lf 1026937269984591924) (lf 53332287348821) (lf 53332287348821)) (node (lf 17114783959) (lf 7010501413119470108680) (lf 17114783959) (lf 17114783959))) (node (node (lf 972865490711117960) (lf 1035927979182309430) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 14161584323) (lf 981884780365135900) (lf 14161584323) (lf 14161584323)) (node (lf 69825364451415) (lf 8634040096878999814198) (lf 69825364451415) (lf 69825364451415)) (node (lf 3178785) (lf 6272586616372495335436) (lf 3178785) (lf 3178785)))) (node (node (node (lf 2483134469) (lf 3342687) (lf 7674755343157132083220) (lf 2483134469)) (node (lf 100616656707747) (lf 1080987065200279648) (lf 100616656707747) (lf 100616656707747)) (node (lf 114912724082885) (lf 1080956277062271016) (lf 114912724082885) (lf 114912724082885)) (node (lf 1108016365720846502) (lf 9150566961834990714964) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 1187979) (lf 918817896196046872) (lf 7674638256163890004000) (lf 1187979)) (node (lf 1351104630041640972) (lf 981868287690702872) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 1744981) (lf 981896874993221676) (lf 1744981) (lf 1744981)) (node (lf 9372026984762366017742) (lf 9150666050922397696102) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 47830836387863) (lf 100059182366727) (lf 8781560015069509140550) (lf 47830836387863)) (node (lf 1107989974220161190) (lf 8855464059666025971736) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 119311441764505) (lf 1053962166686400564) (lf 119311441764505) (lf 119311441764505)) (node (lf 69826438225983) (lf 7305676339897124077576) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 18143888187405) (lf 126453166161978) (lf 18143888187405) (lf 18143888187405)) (node (lf 14295867589) (lf 954875276826345500) (lf 14295867589) (lf 14295867589)) (node (lf 1008928926708973774) (lf 9371981917422762115126) (lf 1008928926708973774) (lf 1008928926708973774)) (node (lf 3244331) (lf 738667311682322444) (lf 3244331) (lf 3244331)))) (node (node (node (lf 319495) (lf 3359083) (lf 7305649325995941199894) (lf 319495)) (node (lf 2751782949) (lf 1144042957541720170) (lf 2751782949) (lf 2751782949)) (node (lf 7449862223) (lf 7822338313941447966760) (lf 7449862223) (lf 7449862223)) (node (lf 13282160193960349040680) (lf 9371999948313946046548) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 3288473609) (lf 1116976279800709144) (lf 792723701350400036) (lf 3288473609)) (node (lf 16040468655) (lf 8633895965198249279512) (lf 16040468655) (lf 16040468655)) (node (lf 52232775721043) (lf 954863182198259764) (lf 52232775721043) (lf 52232775721043)) (node (lf 16175186128) (lf 5682263782215928414216) (lf 16175186128) (lf 16175186128))) (node (node (lf 1253401) (lf 116557292929076) (lf 999913473465630800) (lf 1253401)) (node (lf 1405189058061565992) (lf 954855485616750620) (lf 1405189058061565992) (lf 1405189058061565992)) (node (lf 16711884953) (lf 1080990361923141684) (lf 16711884953) (lf 16711884953)) (node (lf 3318163) (lf 8781541966586139164680) (lf 3318163) (lf 3318163))) (node (node (lf 87046200935750735069642768) (lf 963886877818667092) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 98531217821735768159698950) (lf 1080980466318344220) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 123710025179297) (lf 1008923970718318650) (lf 123710025179297) (lf 123710025179297)) (node (lf 3424565) (lf 8191327223218675843084) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 155659) (lf 3211591) (lf 693635713455046676) (lf 155659)) (node (lf 15235080355) (lf 1035945571099918422) (lf 15235080355) (lf 15235080355)) (node (lf 972891882010476680) (lf 1144037459110920220) (lf 972891882010476680) (lf 972891882010476680)) (node (lf 1876069) (lf 8855419052257054507084) (lf 1876069) (lf 1876069))) (node (node (lf 1138699) (lf 3252619) (lf 8781623039076013375510) (lf 1138699)) (node (lf 92919941079177) (lf 756688303235072024) (lf 92919941079177) (lf 92919941079177)) (node (lf 132505178595533) (lf 8486511172588747358248) (lf 132505178595533) (lf 132505178595533)) (node (lf 1957999) (lf 8855446081551400173658) (lf 1957999) (lf 1957999))) (node (node (lf 10134659219) (lf 126452897726492) (lf 936839988938145830) (lf 10134659219)) (node (lf 11879653521) (lf 8265096191712208519192) (lf 11879653521) (lf 11879653521)) (node (lf 118211661586583) (lf 963882476215304244) (lf 118211661586583) (lf 118211661586583)) (node (lf 8121147447) (lf 6493947543058389352456) (lf 8121147447) (lf 8121147447))) (node (node (lf 119307280507029) (lf 100064886734902) (lf 119307280507029) (lf 119307280507029)) (node (lf 1564849) (lf 117653515960348) (lf 1564849) (lf 1564849)) (node (lf 794709) (lf 9150503894947532996662) (lf 794709) (lf 794709)) (node (lf 3195157) (lf 7305577262904345001996) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1335435) (lf 3391829) (lf 747678908983590932) (lf 1335435)) (node (lf 1026913085091496068) (lf 1080983766665396314) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 129207314768067) (lf 1035920280117411880) (lf 129207314768067) (lf 129207314768067)) (node (lf 56631493189671) (lf 8043744303011894837332) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 79174300680324) (lf 123154362793995) (lf 7010528444612839030810) (lf 79174300680324)) (node (lf 90068884532267569981440010) (lf 918817891967926296) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 6107603027) (lf 126450682724396) (lf 6107603027) (lf 6107603027)) (node (lf 140203907735783) (lf 9371981940512506298464) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 83418980732527781374738436) (lf 963862688562855976) (lf 999892582744703018) (lf 83418980732527781374738436)) (node (lf 4228309015) (lf 8412697165899917639704) (lf 4228309015) (lf 4228309015)) (node (lf 53332287348761) (lf 1117009263874179124) (lf 53332287348761) (lf 53332287348761)) (node (lf 16577650871) (lf 738665112659066888) (lf 16577650871) (lf 16577650871))) (node (node (lf 85231410240267290920763402) (lf 1080963973643681803) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 15235342531) (lf 1053942375476805660) (lf 15235342531) (lf 15235342531)) (node (lf 105785658228184424664121374) (lf 8634058111277509328950) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3293473) (lf 7453178237092054122508) (lf 3293473) (lf 3293473)))) (node (node (node (lf 11074084997) (lf 3391845) (lf 972858890352525332) (lf 11074084997)) (node (lf 127005875314855) (lf 1144037459715145824) (lf 127005875314855) (lf 127005875314855)) (node (lf 112713499443340) (lf 7822239234749645635624) (lf 112713499443340) (lf 112713499443340)) (node (lf 9076870067985174806694) (lf 8634085149367948017748) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1433739) (lf 981868290979348504) (lf 891800694129475616) (lf 1433739)) (node (lf 3288719399) (lf 1053925882802372632) (lf 3288719399) (lf 3288719399)) (node (lf 5704818709) (lf 981901273039798316) (lf 5704818709) (lf 5704818709)) (node (lf 9372026984762097385646) (lf 9372063014101892137072) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 84023517546404981246148614) (lf 116557561364524) (lf 8191327255104513048646) (lf 84023517546404981246148614)) (node (lf 9076653868811560468630) (lf 8855473066865280729112) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 16711885015) (lf 1026943867054456884) (lf 16711885015) (lf 16711885015)) (node (lf 140204310388959) (lf 8781415865796572561416) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 4228128799) (lf 136348770959418) (lf 4228128799) (lf 4228128799)) (node (lf 14295801989) (lf 1026932871938015260) (lf 14295801989) (lf 14295801989)) (node (lf 1144036915530088654) (lf 9150666024534118629430) (lf 1144036915530088654) (lf 1144036915530088654)) (node (lf 3375405) (lf 7453250294686092181516) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1368199) (lf 3539307) (lf 7674593214670058078230) (lf 1368199)) (node (lf 26940786663433) (lf 756688302966538264) (lf 26940786663433) (lf 26940786663433)) (node (lf 16040730831) (lf 8855355982071061905448) (lf 16040730831) (lf 16040730831)) (node (lf 1925227) (lf 8412697199984778100822) (lf 1925227) (lf 1925227))) (node (node (lf 5436219409) (lf 9060122652) (lf 1071946878650482724) (lf 5436219409)) (node (lf 12819226791) (lf 954846689523875864) (lf 12819226791) (lf 12819226791)) (node (lf 48934106488855) (lf 1026920777309929524) (lf 48934106488855) (lf 48934106488855)) (node (lf 16174940336) (lf 7969660047360073564168) (lf 16174940336) (lf 16174940336))) (node (node (lf 18143619768329) (lf 119856096297012) (lf 1071975465952804952) (lf 18143619768329)) (node (lf 1414164371814629418) (lf 1035920280117379100) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 6107521051) (lf 1117021358502264884) (lf 6107521051) (lf 6107521051)) (node (lf 3383707) (lf 936823496263729160) (lf 3383707) (lf 3383707))) (node (node (lf 10805780625) (lf 1026937272601968724) (lf 10805780625) (lf 10805780625)) (node (lf 14430101703) (lf 1008923970718318620) (lf 14430101703) (lf 14430101703)) (node (lf 123709957996704) (lf 1144039658134208570) (lf 123709957996704) (lf 123709957996704)) (node (lf 3227961) (lf 5682272796012252938260) (lf 3227961) (lf 3227961))))) (node (node (node (node (lf 548883) (lf 3342663) (lf 6272613642368306118676) (lf 548883)) (node (lf 1351717) (lf 1080981567642140758) (lf 1351717) (lf 1351717)) (node (lf 118761216049288) (lf 1117018059967332380) (lf 118761216049288) (lf 118761216049288)) (node (lf 1603336999258325028) (lf 8855446073854818779212) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 614411) (lf 3449251) (lf 6125039693076896153626) (lf 614411)) (node (lf 96768366002340) (lf 7822176175558769311768) (lf 96768366002340) (lf 96768366002340)) (node (lf 16174948557) (lf 8855464068462118993960) (lf 16174948557) (lf 16174948557)) (node (lf 69826572574799) (lf 9150612001129799385178) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 10403111059) (lf 128652189450268) (lf 8781650069469870669862) (lf 10403111059)) (node (lf 1080961229026295952) (lf 8855392002071987912728) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 135804116066455) (lf 1035940071326974004) (lf 135804116066455) (lf 135804116066455)) (node (lf 7986798679) (lf 7969687068957837836296) (lf 7986798679) (lf 7986798679))) (node (node (lf 88520954912905) (lf 963870384875814966) (lf 88520954912905) (lf 88520954912905)) (node (lf 12752126112) (lf 126450682724380) (lf 12752126112) (lf 12752126112)) (node (lf 696349) (lf 8265096208204882935862) (lf 696349) (lf 696349)) (node (lf 3227927) (lf 8191020978444014092300) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1597603) (lf 3178841) (lf 765693307493105684) (lf 1597603)) (node (lf 30239724216359) (lf 1144034161180262490) (lf 30239724216359) (lf 30239724216359)) (node (lf 8634058124478159274122) (lf 918826688061014056) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 131407143526599) (lf 8634040113371674230868) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 253969) (lf 756688309610414104) (lf 7969786158045244817434) (lf 253969)) (node (lf 128654538793098) (lf 1008889885857513496) (lf 128654538793098) (lf 128654538793098)) (node (lf 14295916739) (lf 918834384642424876) (lf 14295916739) (lf 14295916739)) (node (lf 140203907735727) (lf 9150666047623862812768) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 954846693886673028) (lf 1035920282600914984) (lf 7969930285327948841008) (lf 954846693886673028)) (node (lf 105015642841255) (lf 9371927857734559154200) (lf 105015642841255) (lf 105015642841255)) (node (lf 66526426865689) (lf 1026938369496236084) (lf 66526426865689) (lf 66526426865689)) (node (lf 8121032793) (lf 7010510420318724866056) (lf 8121032793) (lf 8121032793))) (node (node (lf 119857170497674) (lf 1144014369970962486) (lf 119857170497674) (lf 119857170497674)) (node (lf 55531042086981) (lf 112155286781980) (lf 55531042086981) (lf 55531042086981)) (node (lf 123710025195727) (lf 9150593966940080570422) (lf 123710025195727) (lf 123710025195727)) (node (lf 3162407) (lf 6125039685380314759180) (lf 3162407) (lf 3162407)))) (node (node (node (lf 13221601413) (lf 3359079) (lf 5903651740395191353366) (lf 13221601413)) (node (lf 127005875364007) (lf 1080989264223535204) (lf 127005875364007) (lf 127005875364007)) (node (lf 5436465223) (lf 8412535045109425029160) (lf 5436465223) (lf 5436465223)) (node (lf 66528037642343) (lf 9150611997831264501844) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 1695919) (lf 1008889888743620632) (lf 1071944679627227168) (lf 1695919)) (node (lf 4228243499) (lf 819738698957897752) (lf 4228243499) (lf 4228243499)) (node (lf 117112149942421) (lf 1008926169741606956) (lf 117112149942421) (lf 117112149942421)) (node (lf 62129856913457) (lf 6272523563778688778248) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 118207768879251) (lf 131950724382764) (lf 1071965570348154950) (lf 118207768879251)) (node (lf 3691323417) (lf 9150638986443679940632) (lf 3691323417) (lf 3691323417)) (node (lf 136904298930389) (lf 1117015860944044084) (lf 136904298930389) (lf 136904298930389)) (node (lf 140204243271902) (lf 7969849198544423469064) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 6375596059) (lf 963882479772155980) (lf 6375596059) (lf 6375596059)) (node (lf 125907840311429) (lf 1117004865827602460) (lf 125907840311429) (lf 125907840311429)) (node (lf 53332690018385) (lf 1080976068271767610) (lf 53332690018385) (lf 53332690018385)) (node (lf 3522861) (lf 7969786150348663422988) (lf 3522861) (lf 3522861)))) (node (node (node (lf 9739988966106397196292) (lf 3285391) (lf 8781397859094644441110) (lf 9739988966106397196292)) (node (lf 57727112241161) (lf 83566776254488) (lf 57727112241161) (lf 57727112241161)) (node (lf 14966972615) (lf 8265096200508301541416) (lf 14966972615) (lf 14966972615)) (node (lf 1630363545429098538) (lf 8634085150467459645526) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 14026940557) (lf 9060171804) (lf 8781442903887011250214) (lf 14026940557)) (node (lf 62125695688745) (lf 7822338305145354944536) (lf 62125695688745) (lf 62125695688745)) (node (lf 52232641372183) (lf 1116992771199516724) (lf 52232641372183) (lf 52232641372183)) (node (lf 1666396739890462770) (lf 5903633718300100444168) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 48929945346057) (lf 125353654517812) (lf 48929945346057) (lf 48929945346057)) (node (lf 69823216705591) (lf 100059182366748) (lf 69823216705591) (lf 69823216705591)) (node (lf 122610245066907) (lf 1144050653250650164) (lf 122610245066907) (lf 122610245066907)) (node (lf 3260681) (lf 999873891047030792) (lf 3260681) (lf 3260681))) (node (node (lf 123156108083344) (lf 1053958870366240852) (lf 123156108083344) (lf 123156108083344)) (node (lf 8486466157489704943750) (lf 1144031961552699420) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 6913040483) (lf 8265096220299510841420) (lf 6913040483) (lf 6913040483)) (node (lf 3391803) (lf 7305586274501646270484) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 1138821) (lf 3260747) (lf 7674566191972782178324) (lf 1138821)) (node (lf 55528894341157) (lf 1144031961552699403) (lf 55528894341157) (lf 55528894341157)) (node (lf 99740291179273090748661770) (lf 1117021358502264860) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 15369781412) (lf 8855464088253328293964) (lf 15369781412) (lf 15369781412))) (node (node (lf 1663115) (lf 3416479) (lf 7453205266386399789082) (lf 1663115)) (node (lf 96768365985928) (lf 8412471985918548705304) (lf 96768365985928) (lf 96768365985928)) (node (lf 132505178579089) (lf 9150638995239772962856) (lf 132505178579089) (lf 132505178579089)) (node (lf 110620845065368920025317422) (lf 8486529217773582450784) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 14161240211) (lf 139647037456412) (lf 8781442906086034505770) (lf 14161240211)) (node (lf 3959873587) (lf 8265105198911463276568) (lf 3959873587) (lf 3959873587)) (node (lf 9076770979996205891734) (lf 1144026463994478644) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 16712130791) (lf 7969714090555602108424) (lf 16712130791) (lf 16712130791))) (node (node (lf 7969714099905612644488) (lf 1008906381149601846) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 5033746499) (lf 139646432870428) (lf 5033746499) (lf 5033746499)) (node (lf 69825498701915) (lf 9150539923744552026166) (lf 69825498701915) (lf 69825498701915)) (node (lf 3162395) (lf 6272568601973985820684) (lf 3162395) (lf 3162395)))) (node (node (node (lf 1409359877) (lf 3244383) (lf 855765300040679444) (lf 1409359877)) (node (lf 88859811084653856798556166) (lf 1035951068658057312) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 44535388921869) (lf 1008898681950601256) (lf 44535388921869) (lf 44535388921869)) (node (lf 135805726941351) (lf 8265123246295321624660) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 385055) (lf 819738704125280280) (lf 972862188887408666) (lf 385055)) (node (lf 24741897609229) (lf 83566776451096) (lf 24741897609229) (lf 24741897609229)) (node (lf 14430134419) (lf 1053942375476805676) (lf 14430134419) (lf 14430134419)) (node (lf 140203773485263) (lf 9150621013826612281444) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 116558434312324) (lf 1080956278874701864) (lf 999895881279586352) (lf 116558434312324)) (node (lf 135802505322663) (lf 8855446045267516456984) (lf 135802505322663) (lf 135802505322663)) (node (lf 12691900407449987498008) (lf 1144031961552699444) (lf 12691900407449987498008) (lf 12691900407449987498008)) (node (lf 16712122584) (lf 8191102041038283653128) (lf 16712122584) (lf 16712122584))) (node (node (lf 18143888236557) (lf 117657073008698) (lf 18143888236557) (lf 18143888236557)) (node (lf 15369543875) (lf 123151745237020) (lf 15369543875) (lf 15369543875)) (node (lf 140202833862863) (lf 9150611981338590085174) (lf 140202833862863) (lf 140202833862863)) (node (lf 3309863) (lf 7453205258689818394636) (lf 3309863) (lf 3309863)))) (node (node (node (lf 7231862348606289805445) (lf 3178857) (lf 6125039690877872898070) (lf 7231862348606289805445)) (node (lf 8486322024707362447494) (lf 1080990363735162982) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 6375989323) (lf 9150404808059149271080) (lf 6375989323) (lf 6375989323)) (node (lf 62129454227497) (lf 9150621005030519259220) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 2214731789) (lf 1053925885017407512) (lf 7969759141945038684196) (lf 2214731789)) (node (lf 7449600047) (lf 8043600154838469885976) (lf 7449600047) (lf 7449600047)) (node (lf 972894631594852500) (lf 1117018059967332396) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 1657386792662138928) (lf 8190984947447971807240) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 963853893275631750) (lf 100064886702132) (lf 1071967769371410506) (lf 963853893275631750)) (node (lf 8120606761) (lf 92361929850908) (lf 8120606761) (lf 8120606761)) (node (lf 136903762026649) (lf 1080989262411497524) (lf 136903762026649) (lf 136903762026649)) (node (lf 1148553160883421374) (lf 7674737322161552801800) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 1318945) (lf 1080976068271767559) (lf 1318945) (lf 1318945)) (node (lf 12027664488512300269574) (lf 1008922871206674460) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 6510223393) (lf 1008922871206674490) (lf 6510223393) (lf 6510223393)) (node (lf 3260721) (lf 891789699013197836) (lf 3260721) (lf 3260721)))) (node (node (node (lf 92919001325701) (lf 3408241) (lf 792716004769005590) (lf 92919001325701)) (node (lf 2751766537) (lf 981868287690506264) (lf 2751766537) (lf 2751766537)) (node (lf 62128917192781) (lf 9150539916047970631720) (lf 62128917192781) (lf 62128917192781)) (node (lf 131407411962027) (lf 9150611998930776129622) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 11879587985) (lf 116557561364508) (lf 855775195645329446) (lf 11879587985)) (node (lf 62125695639569) (lf 8412634115505134338072) (lf 62125695639569) (lf 62125695639569)) (node (lf 119311441748167) (lf 119852807700532) (lf 119311441748167) (lf 119311441748167)) (node (lf 1859795) (lf 7305586267904576503816) (lf 1859795) (lf 1859795))) (node (node (lf 1677893641) (lf 128652189450292) (lf 1677893641) (lf 1677893641)) (node (lf 11732696719070832476190) (lf 123151745122332) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 122060489244826) (lf 1116992771199549494) (lf 122060489244826) (lf 122060489244826)) (node (lf 3260685) (lf 5682263784414951669772) (lf 3260685) (lf 3260685))) (node (node (lf 2886000675) (lf 1117009265149542484) (lf 2886000675) (lf 2886000675)) (node (lf 14564335815) (lf 1080983764853276700) (lf 14564335815) (lf 14564335815)) (node (lf 15772459235) (lf 8855392030659290234956) (lf 15772459235) (lf 15772459235)) (node (lf 3244351) (lf 6051225691885624573972) (lf 3244351) (lf 3244351)))))) (node (node (node (node (node (lf 155653) (lf 3547567) (lf 7453178241490100633620) (lf 155653)) (node (lf 15235063971) (lf 1008923973335646294) (lf 15235063971) (lf 15235063971)) (node (lf 14564237449) (lf 1053965465221333020) (lf 14564237449) (lf 14564237449)) (node (lf 15504007331) (lf 8412679180088710447180) (lf 15504007331) (lf 15504007331))) (node (node (lf 11342585993) (lf 3391859) (lf 8191246163922941165590) (lf 11342585993)) (node (lf 57727649128457) (lf 1080947480969052184) (lf 57727649128457) (lf 57727649128457)) (node (lf 12396716473473078755344) (lf 8486484150990983086120) (lf 12396716473473078755344) (lf 12396716473473078755344)) (node (lf 130857655943338) (lf 8412724223781565628506) (lf 130857655943338) (lf 130857655943338))) (node (node (lf 1543675923) (lf 123151744991243) (lf 909818391173873702) (lf 1543675923)) (node (lf 11879702697) (lf 9371864807339775852568) (lf 11879702697) (lf 11879702697)) (node (lf 119311441649815) (lf 136347495383092) (lf 119311441649815) (lf 119311441649815)) (node (lf 8523817079) (lf 6051225685288554807304) (lf 8523817079) (lf 8523817079))) (node (node (lf 5972893705) (lf 136347495333899) (lf 5972893705) (lf 5972893705)) (node (lf 17114325167) (lf 3892740124) (lf 17114325167) (lf 17114325167)) (node (lf 745557) (lf 8486421108292781178934) (lf 745557) (lf 745557)) (node (lf 3260687) (lf 6493920523659648335884) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1335431) (lf 3260753) (lf 6493992585651732906004) (lf 1335431)) (node (lf 92370051022980) (lf 1035947767908483083) (lf 92370051022980) (lf 92370051022980)) (node (lf 120410282221763) (lf 819747494782402600) (lf 120410282221763) (lf 120410282221763)) (node (lf 61029942616135) (lf 9150639015030982262860) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 80999653353768227677749252) (lf 3473791) (lf 738675008263716890) (lf 80999653353768227677749252)) (node (lf 58827831861283) (lf 9371702677753190219800) (lf 58827831861283) (lf 58827831861283)) (node (lf 8855446076609906966672) (lf 116553870114860) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 140203907735787) (lf 8634112177562782056544) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 46732801155093) (lf 92368305340456) (lf 8191327239711350259754) (lf 46732801155093)) (node (lf 1387137825643986964) (lf 9150548914451132366872) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 66526426882133) (lf 1035944469373550644) (lf 66526426882133) (lf 66526426882133)) (node (lf 17114783927) (lf 7305649318299359805448) (lf 17114783927) (lf 17114783927))) (node (node (lf 1269787) (lf 1053942377423388726) (lf 1269787) (lf 1269787)) (node (lf 15235326147) (lf 1008906378532012060) (lf 15235326147) (lf 15235326147)) (node (lf 69825364418639) (lf 9150548930943806783542) (lf 69825364418639) (lf 69825364418639)) (node (lf 3211553) (lf 6493947545257412608012) (lf 3211553) (lf 3211553)))) (node (node (node (lf 4630814725) (lf 3375457) (lf 909808495569223700) (lf 4630814725)) (node (lf 127004935774371) (lf 1117015861950873696) (lf 127004935774371) (lf 127004935774371)) (node (lf 114362968260804) (lf 1116985074618105896) (lf 114362968260804) (lf 114362968260804)) (node (lf 1071983720075411622) (lf 9371927890719907987540) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 1187975) (lf 954846692946640920) (lf 7969786161343779700768) (lf 1187975)) (node (lf 1351106279510409228) (lf 1008889885857579032) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 5704933445) (lf 1008918473160097836) (lf 5704933445) (lf 5704933445)) (node (lf 9372026984762366017710) (lf 9372063008604333998182) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 47832447000599) (lf 100059182366731) (lf 8191291226307494019142) (lf 47832447000599)) (node (lf 1107989974220161174) (lf 9150611964845915668504) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 15101272279) (lf 1080983764853276724) (lf 15101272279) (lf 15101272279)) (node (lf 1720444884563640414) (lf 7453250292487068925960) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 1946329101) (lf 128652189450298) (lf 1946329101) (lf 1946329101)) (node (lf 15369609413) (lf 963882476215304220) (lf 15369609413) (lf 15369609413)) (node (lf 1144037465621479638) (lf 8855491097756464660534) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 3260715) (lf 747674510937079820) (lf 3260715) (lf 3260715)))) (node (node (node (lf 581639) (lf 3391851) (lf 738672809240461334) (lf 581639)) (node (lf 22542605918217) (lf 1117024658312331376) (lf 22542605918217) (lf 22542605918217)) (node (lf 14027448523) (lf 8043699242826365239336) (lf 14027448523) (lf 14027448523)) (node (lf 13282196222757368004648) (lf 9150666041026793046100) (lf 13282196222757368004648) (lf 13282196222757368004648))) (node (node (lf 5435957257) (lf 1143997877296545816) (lf 855774096133701668) (lf 5435957257)) (node (lf 11745452199) (lf 8855256894083166552088) (lf 11745452199) (lf 11745452199)) (node (lf 48934106587207) (lf 963870381587218484) (lf 48934106587207) (lf 48934106587207)) (node (lf 16175186096) (lf 5903624711100845686792) (lf 16175186096) (lf 16175186096))) (node (node (lf 18143619768341) (lf 116557561364532) (lf 1071971067906293840) (lf 18143619768341)) (node (lf 1405189058061467672) (lf 981877083783626780) (lf 1405189058061467672) (lf 1405189058061467672)) (node (lf 9150593986187843240088) (lf 1117019159478976564) (lf 9150593986187843240088) (lf 9150593986187843240088)) (node (lf 3350935) (lf 7674755336560062316552) (lf 3350935) (lf 3350935))) (node (node (lf 10625756950164884652048) (lf 981901276328181844) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 13893165251) (lf 1117009263874179100) (lf 13893165251) (lf 13893165251)) (node (lf 123710025113761) (lf 1008926169741606970) (lf 123710025113761) (lf 123710025113761)) (node (lf 3473717) (lf 972854492306014220) (lf 3473717) (lf 3473717))))) (node (node (node (node (lf 286731) (lf 3227975) (lf 8781343814799604269076) (lf 286731)) (node (lf 12013887651) (lf 1035945571368353878) (lf 12013887651) (lf 12013887651)) (node (lf 114362498449544) (lf 1035953265466703900) (lf 114362498449544) (lf 114362498449544)) (node (lf 57731139018789) (lf 9150566957436944203852) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 106507) (lf 3375481) (lf 999881587628425238) (lf 106507)) (node (lf 97318121824393) (lf 756688303771942936) (lf 97318121824393) (lf 97318121824393)) (node (lf 15101206735) (lf 8855446054063609479208) (lf 15101206735) (lf 15101206735)) (node (lf 62129856929895) (lf 9150593986731289870426) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 10403094675) (lf 126450682527755) (lf 8781587019075087368230) (lf 10403094675)) (node (lf 16174686377) (lf 8412670144302153367576) (lf 16174686377) (lf 16174686377)) (node (lf 135804653068487) (lf 981896874993221684) (lf 135804653068487) (lf 135804653068487)) (node (lf 8523800679) (lf 7010456377123196321800) (lf 8523800679) (lf 8523800679))) (node (node (lf 88520954929289) (lf 918834388870463542) (lf 88520954929289) (lf 88520954929289)) (node (lf 1564833) (lf 119852807651356) (lf 1564833) (lf 1564833)) (node (lf 794701) (lf 9371864823832450269238) (lf 794701) (lf 794701)) (node (lf 3227925) (lf 7453151215494289850380) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1597579) (lf 3359063) (lf 6494019607249497178132) (lf 1597579)) (node (lf 125355399856260) (lf 1117012563415990362) (lf 125355399856260) (lf 125355399856260)) (node (lf 8043708269824413548682) (lf 1116985074618040360) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 61029808136231) (lf 8265105231896812109908) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 918813498284261508) (lf 136348770959367) (lf 7453250302382673575962) (lf 918813498284261508)) (node (lf 129204361715875) (lf 954846689523761176) (lf 129204361715875) (lf 129204361715875)) (node (lf 6107619411) (lf 131948911951916) (lf 6107619411) (lf 6107619411)) (node (lf 132507192058063) (lf 8855491120846208843872) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 117108257235091) (lf 981877087072370728) (lf 1071950177185366058) (lf 117108257235091)) (node (lf 3691307031) (lf 8486484142194890063896) (lf 3691307031) (lf 3691307031)) (node (lf 66526426882073) (lf 1144030862041055284) (lf 66526426882073) (lf 66526426882073)) (node (lf 9372063017957162926262) (lf 8781388844198808289288) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 85232590831888008332066826) (lf 1080963975456096310) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 14161633475) (lf 1080963973643681820) (lf 14161633475) (lf 14161633475)) (node (lf 105785658228184424395685918) (lf 9150566945342316298294) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3326241) (lf 7969687071156861091852) (lf 3326241) (lf 3326241)))) (node (node (node (lf 13221568645) (lf 3424613) (lf 8781623037976501747732) (lf 13221568645)) (node (lf 100617059360931) (lf 1144037459983581280) (lf 100617059360931) (lf 100617059360931)) (node (lf 114362968211596) (lf 7896026211044618059816) (lf 114362968211596) (lf 114362968211596)) (node (lf 62129454243941) (lf 8855446078252865290324) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 1695883) (lf 1008889885857349639) (lf 936836690403262496) (lf 1695883)) (node (lf 4228259887) (lf 1080947480969248792) (lf 4228259887) (lf 4228259887)) (node (lf 12544182333624451366932) (lf 1008922871206674476) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 9372022478413690945710) (lf 5460866824533992112136) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 84023517546408279848181766) (lf 119856096297004) (lf 972886378143219782) (lf 84023517546408279848181766)) (node (lf 3691421737) (lf 9150620972045170425880) (lf 3691421737) (lf 3691421737)) (node (lf 14564384921) (lf 1035951066443415604) (lf 14564384921) (lf 14564384921)) (node (lf 140204310388927) (lf 7453277314084833198088) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 6375612447) (lf 139647037456442) (lf 6375612447) (lf 6375612447)) (node (lf 15369543813) (lf 1035940071326973980) (lf 15369543813) (lf 15369543813)) (node (lf 1843297) (lf 9372026953419035902006) (lf 1843297) (lf 1843297)) (node (lf 3391789) (lf 7969759128750899150860) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1630343) (lf 3162479) (lf 7969741119849947774998) (lf 1630343)) (node (lf 57727649128487) (lf 83565836730392) (lf 57727649128487) (lf 57727649128487)) (node (lf 13893198023) (lf 9150503887250951602216) (lf 13893198023) (lf 13893198023)) (node (lf 61030076604459) (lf 9150566962934502342742) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 9731940489) (lf 9328558108) (lf 7010528451209908797478) (lf 9731940489)) (node (lf 16040452263) (lf 981868287690752024) (lf 16040452263) (lf 16040452263)) (node (lf 52232641470535) (lf 1035927976698888244) (lf 52232641470535) (lf 52232641470535)) (node (lf 974947) (lf 666607518621007880) (lf 974947) (lf 974947))) (node (node (lf 2214797335) (lf 123154362794036) (lf 1071978764487688286) (lf 2214797335)) (node (lf 1414164371814629402) (lf 1080956277062172700) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 52232909905995) (lf 1144042956669141044) (lf 52232909905995) (lf 52232909905995)) (node (lf 3178761) (lf 8191327221019652587528) (lf 3178761) (lf 3178761))) (node (node (lf 123705863905425) (lf 1035944471588290644) (lf 123705863905425) (lf 123705863905425)) (node (lf 15503843527) (lf 1026938369496236060) (lf 15503843527) (lf 15503843527)) (node (lf 1013431976446263456) (lf 1144040757645852730) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3277113) (lf 5903633724897170210836) (lf 3277113) (lf 3277113))))) (node (node (node (node (lf 548899) (lf 3162443) (lf 7010483405318030360596) (lf 548899)) (node (lf 29140078370853) (lf 1117010364392734806) (lf 29140078370853) (lf 29140078370853)) (node (lf 1663051) (lf 1144039658134208540) (lf 1663051) (lf 1663051)) (node (lf 1603338648727093284) (lf 9150593979034708475980) (lf 1603338648727093284) (lf 1603338648727093284))) (node (node (lf 1155211) (lf 3473785) (lf 6272613645666841002010) (lf 1155211)) (node (lf 792726454291169416) (lf 7895963151853741735960) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 14027432081) (lf 9150611973642008690728) (lf 14027432081) (lf 14027432081)) (node (lf 69826438324327) (lf 9371972930014716657754) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 12013723795) (lf 131950724382748) (lf 1071947978162110502) (lf 12013723795)) (node (lf 1466419) (lf 9150539907251877609496) (lf 1466419) (lf 1466419)) (node (lf 9076798002144061571270) (lf 1053954470104891444) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 7986798647) (lf 693629116385280008) (lf 7986798647) (lf 7986798647))) (node (node (lf 119307817394325) (lf 963870385144250422) (lf 119307817394325) (lf 119307817394325)) (node (lf 1597507) (lf 128649974415388) (lf 1597507) (lf 1597507)) (node (lf 630813) (lf 8412670160794827784246) (lf 630813) (lf 630813)) (node (lf 3277079) (lf 666609717644263436) (lf 3277079) (lf 3277079)))) (node (node (node (lf 7158066364012550996100) (lf 3227993) (lf 8781415872393642328084) (lf 7158066364012550996100)) (node (lf 56628540153895) (lf 1144034161448697946) (lf 56628540153895) (lf 56628540153895)) (node (lf 1679437) (lf 954855485616848936) (lf 1679437) (lf 1679437)) (node (lf 131407143526567) (lf 8855401042256591503444) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 385041) (lf 83572212203544) (lf 7969849208440028119066) (lf 385041)) (node (lf 128654337392778) (lf 1116976278525018136) (lf 128654337392778) (lf 128654337392778)) (node (lf 14295916691) (lf 954863182198259756) (lf 14295916691) (lf 14295916691)) (node (lf 140203773485287) (lf 9372026976508780085344) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 116558434312338) (lf 1053934681110429736) (lf 8191291214212866113584) (lf 116558434312338)) (node (lf 105015642841239) (lf 8412724187497681911832) (lf 105015642841239) (lf 105015642841239)) (node (lf 66526963769369) (lf 1053959967663112244) (lf 66526963769369) (lf 66526963769369)) (node (lf 1693419988264484952) (lf 7305658325498614562824) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 14631002250) (lf 1144014370239397942) (lf 14631002250) (lf 14631002250)) (node (lf 11953940561512599404548) (lf 116553870163996) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 140202833862875) (lf 9371954895824997842998) (lf 140202833862875) (lf 140202833862875)) (node (lf 3211559) (lf 6272613637970259607564) (lf 3211559) (lf 3211559)))) (node (node (node (lf 11074183301) (lf 3408231) (lf 7969687076654419230742) (lf 11074183301)) (node (lf 6715398561535624495238) (lf 1117018061242564708) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 6376005711) (lf 8486322021404397453352) (lf 6376005711) (lf 6376005711)) (node (lf 62129454243881) (lf 9371972926716181774420) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 927837190414745734) (lf 1026904287253135384) (lf 6272640672762163413028) (lf 927837190414745734)) (node (lf 7449468971) (lf 7527091320773662916632) (lf 7449468971) (lf 7449468971)) (node (lf 119311307415701) (lf 1117015860944044076) (lf 119311307415701) (lf 119311307415701)) (node (lf 62129856716849) (lf 7305541231908302716936) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 118209782161559) (lf 136348770959404) (lf 8191327257303536304202) (lf 118209782161559)) (node (lf 8120623145) (lf 9150666008041444212760) (lf 8120623145) (lf 8120623145)) (node (lf 123709622493337) (lf 1144037459110920244) (lf 123709622493337) (lf 123709622493337)) (node (lf 140204243271870) (lf 855758702970912776) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 4228112407) (lf 981896878281670732) (lf 4228112407) (lf 4228112407)) (node (lf 125908377182341) (lf 1144026463994478620) (lf 125908377182341) (lf 125908377182341)) (node (lf 53332690018337) (lf 1117004865827602490) (lf 53332690018337) (lf 53332690018337)) (node (lf 3178801) (lf 792710507210866700) (lf 3178801) (lf 3178801)))) (node (node (node (lf 9740061023700435124228) (lf 3309935) (lf 7010528442413815775254) (lf 9740061023700435124228)) (node (lf 3288670245) (lf 918817891967795224) (lf 3288670245) (lf 3288670245)) (node (lf 16040714439) (lf 8412670153098246389800) (lf 16040714439) (lf 16040714439)) (node (lf 1630363545428901930) (lf 8855446079352376918102) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 10805715081) (lf 9328607260) (lf 7305766428382346068006) (lf 10805715081)) (node (lf 26941055115281) (lf 7896125281440327368728) (lf 26941055115281) (lf 26941055115281)) (node (lf 103367511432038939215151174) (lf 1144014369366392884) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2023651) (lf 6124994647185017716744) (lf 2023651) (lf 2023651))) (node (node (lf 5972893719) (lf 126452897726516) (lf 5972893719) (lf 5972893719)) (node (lf 69823216705583) (lf 112155286667292) (lf 69823216705583) (lf 69823216705583)) (node (lf 122610245001371) (lf 918834384642457654) (lf 122610245001371) (lf 122610245001371)) (node (lf 3293449) (lf 8781650052977196253192) (lf 3293449) (lf 3293449))) (node (node (lf 1335331) (lf 1080980467862077524) (lf 1335331) (lf 1335331)) (node (lf 14027382981) (lf 1008926169741606940) (lf 14027382981) (lf 14027382981)) (node (lf 7181475939) (lf 8412670172889455689804) (lf 7181475939) (lf 7181475939)) (node (lf 3473723) (lf 7969669061156398088212) (lf 3473723) (lf 3473723))))) (node (node (node (node (lf 1204357) (lf 3342667) (lf 7969714097152671875092) (lf 1204357)) (node (lf 88255274378863047984037892) (lf 1144031962425442390) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 99740291233317385788735498) (lf 1117024657037197340) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 125909249589412) (lf 9150611993433217990732) (lf 125909249589412) (lf 125909249589412))) (node (node (lf 1155085) (lf 3359103) (lf 7969714100451206758426) (lf 1155085)) (node (lf 1400875) (lf 8486258962213521129496) (lf 1400875) (lf 1400875)) (node (lf 16175079633) (lf 9150666016837537234984) (lf 16175079633) (lf 16175079633)) (node (lf 110621361578709332567638062) (lf 8634103170363527299168) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 7748434236364146507923) (lf 139647305891868) (lf 8781532978078582079530) (lf 7748434236364146507923)) (node (lf 12282388643) (lf 8412679151501408124952) (lf 12282388643) (lf 12282388643)) (node (lf 9076798002144061472918) (lf 963886874261880884) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16712130775) (lf 720650714149552136) (lf 16712130775) (lf 16712130775))) (node (node (lf 972865490711134356) (lf 1008906381418037302) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 5570650179) (lf 918834384642424860) (lf 5570650179) (lf 5570650179)) (node (lf 69825498701911) (lf 8043744286519220420662) (lf 69825498701911) (lf 69825498701911)) (node (lf 3195163) (lf 7969669056758351577100) (lf 3195163) (lf 3195163)))) (node (node (node (lf 2483101701) (lf 3277151) (lf 7453367392674450538516) (lf 2483101701)) (node (lf 88859811120682653817520134) (lf 1035951066443415563) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 42336231399437) (lf 1026913080728518696) (lf 42336231399437) (lf 42336231399437)) (node (lf 131407143297191) (lf 8486484175180238897236) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 647199) (lf 819738704393715736) (lf 7969741125347505913888) (lf 647199)) (node (lf 26941055082509) (lf 918817891967991832) (lf 26941055082509) (lf 26941055082509)) (node (lf 14698569923) (lf 1080963973643681836) (lf 14698569923) (lf 14698569923)) (node (lf 140203773485231) (lf 9150666049822886068324) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 1237015) (lf 1116985075625295912) (lf 972881980096708670) (lf 1237015)) (node (lf 135802505322647) (lf 9150593950447406153752) (lf 135802505322647) (lf 135802505322647)) (node (lf 12691900407449987481624) (lf 1008926169741606964) (lf 12691900407449987481624) (lf 12691900407449987481624)) (node (lf 16712122584) (lf 747672311913824264) (lf 16712122584) (lf 16712122584))) (node (node (lf 15944730714125) (lf 119856096297018) (lf 15944730714125) (lf 15944730714125)) (node (lf 117111747289283) (lf 125351036928028) (lf 117111747289283) (lf 117111747289283)) (node (lf 140202699612375) (lf 8634112154473037873206) (lf 140202699612375) (lf 140202699612375)) (node (lf 3326247) (lf 7969714092754625363980) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1105927) (lf 3228009) (lf 7305631311597431685142) (lf 1105927)) (node (lf 8486322024707295297670) (lf 1117019160754192486) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 7449731147) (lf 9371765736944066543656) (lf 7449731147) (lf 7449731147)) (node (lf 66527500738601) (lf 9371981933915436531796) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 3288473613) (lf 1080947482513244184) (lf 765702103586127908) (lf 3288473613)) (node (lf 11879702699) (lf 8264961083723387158552) (lf 11879702699) (lf 11879702699)) (node (lf 117112082825364) (lf 1080990361923141676) (lf 117112082825364) (lf 117112082825364)) (node (lf 1657386792661942320) (lf 630578721601978376) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 7896026202252887867526) (lf 9060171828) (lf 8191327260602071187536) (lf 7896026202252887867526)) (node (lf 8120606745) (lf 92362466721820) (lf 8120606745) (lf 8120606745)) (node (lf 16711950553) (lf 1117018059967332404) (lf 16711950553) (lf 16711950553)) (node (lf 3187075) (lf 7969885227341442498568) (lf 3187075) (lf 3187075))) (node (node (lf 53328528777241) (lf 1080976070084001868) (lf 53328528777241) (lf 53328528777241)) (node (lf 12027736546106338197510) (lf 1026937269984591900) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 53332287299617) (lf 1053958868151468090) (lf 53332287299617) (lf 53332287299617)) (node (lf 3309873) (lf 8781541968785162420236) (lf 3309873) (lf 3309873)))) (node (node (node (lf 10268778629) (lf 3441009) (lf 7305766419586253045782) (lf 10268778629)) (node (lf 7046766629) (lf 1008889885857382424) (lf 7046766629) (lf 7046766629)) (node (lf 62128917192721) (lf 8265105207707556298792) (lf 62128917192721) (lf 62128917192721)) (node (lf 131407411765419) (lf 9150621006130030886998) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 14027071633) (lf 117656804573212) (lf 8781505954281794551846) (lf 14027071633)) (node (lf 11215841098488869093392) (lf 8486421091800106762264) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 119311441748119) (lf 123151745237044) (lf 119311441748119) (lf 119311441748119)) (node (lf 1859763) (lf 7453160220494521352200) (lf 1859763) (lf 1859763))) (node (node (lf 5972893717) (lf 131950455947316) (lf 5972893717) (lf 5972893717)) (node (lf 11732696719070564040734) (lf 125351036813340) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 122060489179290) (lf 7822338321638029361206) (lf 122060489179290) (lf 122060489179290)) (node (lf 3293453) (lf 5903624713299868942348) (lf 3293453) (lf 3293453))) (node (node (lf 3422904355) (lf 1144030862645379156) (lf 3422904355) (lf 3422904355)) (node (lf 14027382921) (lf 1117012562409111580) (lf 14027382921) (lf 14027382921)) (node (lf 15369789635) (lf 9150539935839179931724) (lf 15369789635) (lf 15369789635)) (node (lf 3277119) (lf 6125012668180596998164) (lf 3277119) (lf 3277119)))))) (node (node (node (node (node (lf 286725) (lf 3195205) (lf 7674539170375017906196) (lf 286725)) (node (lf 11476983971) (lf 1008923973604081750) (lf 11476983971) (lf 11476983971)) (node (lf 14564335753) (lf 1080987063388209180) (lf 14564335753) (lf 14564335753)) (node (lf 15772442819) (lf 8265123241897275113548) (lf 15772442819) (lf 15772442819))) (node (node (lf 11342651529) (lf 3424627) (lf 8191327228716233981974) (lf 11342651529)) (node (lf 7046766601) (lf 1116976278524887064) (lf 7046766601) (lf 7046766601)) (node (lf 14027448525) (lf 9150566937645734903848) (lf 14027448525) (lf 14027448525)) (node (lf 129207784521898) (lf 8486511200076538052698) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 1812111379) (lf 123154631229468) (lf 8781559997477323096102) (lf 1812111379)) (node (lf 132503030849705) (lf 7896161310237346398232) (lf 132503030849705) (lf 132503030849705)) (node (lf 122609976631495) (lf 139646432919604) (lf 122609976631495) (lf 122609976631495)) (node (lf 8121147495) (lf 6125012661583527231496) (lf 8121147495) (lf 8121147495))) (node (node (lf 88520954929301) (lf 136348770959412) (lf 88520954929301) (lf 88520954929301)) (node (lf 140200551833775) (lf 112155286732828) (lf 140200551833775) (lf 140200551833775)) (node (lf 745549) (lf 8633995060882726027318) (lf 745549) (lf 745549)) (node (lf 3293455) (lf 7010429357724455305228) (lf 3293455) (lf 3293455)))) (node (node (node (lf 1597575) (lf 3293521) (lf 7010501419716539875348) (lf 1597575)) (node (lf 125355601207458) (lf 1035947770391609434) (lf 125355601207458) (lf 125355601207458)) (node (lf 129207314784459) (lf 1008898681950535720) (lf 129207314784459) (lf 129207314784459)) (node (lf 61029942616103) (lf 9150666036628746534988) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 81000833945388945089052676) (lf 3506559) (lf 6272640667264605274138) (lf 81000833945388945089052676)) (node (lf 90067113590792198824411146) (lf 83566373732376) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1728595) (lf 119852807651372) (lf 1728595) (lf 1728595)) (node (lf 132507192090831) (lf 8855473106447699329120) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 46732801187861) (lf 954855489039663144) (lf 972870984980430890) (lf 46732801187861)) (node (lf 1499191) (lf 9371909843336049639448) (lf 1499191) (lf 1499191)) (node (lf 48934106603545) (lf 1053958868151468084) (lf 48934106603545) (lf 48934106603545)) (node (lf 16577781975) (lf 7453223270889304653832) (lf 16577781975) (lf 16577781975))) (node (node (lf 50031738724379) (lf 1053942377691824182) (lf 50031738724379) (lf 50031738724379)) (node (lf 13624729795) (lf 1026920777309929500) (lf 13624729795) (lf 13624729795)) (node (lf 69825364418591) (lf 8265123229802647207990) (lf 69825364418591) (lf 69825364418591)) (node (lf 3244321) (lf 7010456379322219577356) (lf 3244321) (lf 3244321)))) (node (node (node (lf 9463472261) (lf 3514795) (lf 936830093333495828) (lf 9463472261)) (node (lf 100617059377319) (lf 1117015860944044043) (lf 100617059377319) (lf 100617059377319)) (node (lf 936861435992506508) (lf 1144006672784982056) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 1108012517094375590) (lf 8412724220483030745172) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 1433745) (lf 954846693215076376) (lf 792721502327144480) (lf 1433745)) (node (lf 1433647) (lf 1026904284635496472) (lf 1433647) (lf 1433647)) (node (lf 5973385285) (lf 1117004865827602476) (lf 5973385285) (lf 5973385285)) (node (lf 8855513644349823500462) (lf 9150666053121420951658) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 84022336846697872777953286) (lf 100064886702124) (lf 936857581124190278) (lf 84022336846697872777953286)) (node (lf 1107986125593821334) (lf 9371972893730832941080) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 136904298930391) (lf 1117012562409111604) (lf 136904298930391) (lf 136904298930391)) (node (lf 1720444884563640382) (lf 7969759126551875895304) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 2214846491) (lf 131950724382778) (lf 2214846491) (lf 2214846491)) (node (lf 13758931077) (lf 981896874993221660) (lf 13758931077) (lf 13758931077)) (node (lf 1144037465621479630) (lf 9150639002936354357302) (lf 1144037465621479630) (lf 1144037465621479630)) (node (lf 3309867) (lf 8781397853597086302220) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1122439) (lf 3441003) (lf 7231871356900223533078) (lf 1122439)) (node (lf 57727112241189) (lf 1144050653854679160) (lf 57727112241189) (lf 57727112241189)) (node (lf 14027448519) (lf 8265060171711282511912) (lf 14027448519) (lf 14027448519)) (node (lf 13282196226605860044840) (lf 9372026969911710318676) (lf 13282196226605860044840) (lf 13282196226605860044840))) (node (node (lf 3288604689) (lf 9060057116) (lf 891802893152731172) (lf 3288604689)) (node (lf 12819226795) (lf 9150404799263056248856) (lf 12819226795) (lf 12819226795)) (node (lf 52232775721031) (lf 981884780365135924) (lf 52232775721031) (lf 52232775721031)) (node (lf 132507124760752) (lf 6272559592575707807752) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 13745439023113) (lf 117656804573236) (lf 999917871512141912) (lf 13745439023113)) (node (lf 34638576115755) (lf 1008898681950502940) (lf 34638576115755) (lf 34638576115755)) (node (lf 1794139) (lf 1144040757645852724) (lf 1794139) (lf 1794139)) (node (lf 3449251) (lf 7969903241739952013320) (lf 3449251) (lf 3449251))) (node (node (lf 10625756950164884619280) (lf 1008922873824018516) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 14430036163) (lf 1144030862041055260) (lf 14430036163) (lf 14430036163)) (node (lf 123709958062288) (lf 1026943867054456890) (lf 123709958062288) (lf 123709958062288)) (node (lf 3522869) (lf 999876090070286348) (lf 3522869) (lf 3522869))))) (node (node (node (node (lf 548875) (lf 3260743) (lf 6051252713483388846100) (lf 548875)) (node (lf 15235113123) (lf 1053959969877868630) (lf 15235113123) (lf 15235113123)) (node (lf 118760544960648) (lf 1053967664244621340) (lf 118760544960648) (lf 118760544960648)) (node (lf 1603338648727339076) (lf 8412724216084984234060) (lf 1603338648727339076) (lf 1603338648727339076))) (node (node (lf 221195) (lf 3408249) (lf 8781650060673777647638) (lf 221195)) (node (lf 97318121808009) (lf 6715371531134182948888) (lf 97318121808009) (lf 97318121808009)) (node (lf 16174948559) (lf 9150593959243499175976) (lf 16174948559) (lf 16174948559)) (node (lf 69826572574827) (lf 9371954915616207143002) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 12013707411) (lf 126453166161948) (lf 8191327237512327004198) (lf 12013707411)) (node (lf 132503030800529) (lf 8486457120597125791768) (lf 132503030800529) (lf 132503030800529)) (node (lf 122609976533143) (lf 1008918473160097844) (lf 122609976533143) (lf 122609976533143)) (node (lf 8523800663) (lf 7305604282303086018568) (lf 8523800663) (lf 8523800663))) (node (node (lf 119307817394327) (lf 954863185621057590) (lf 119307817394327) (lf 119307817394327)) (node (lf 12819243169) (lf 123151745187868) (lf 12819243169) (lf 12819243169)) (node (lf 794653) (lf 7896161326730020814902) (lf 794653) (lf 794653)) (node (lf 3162391) (lf 7674512144379207122956) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1335443) (lf 3424599) (lf 7674611227969055965204) (lf 1335443)) (node (lf 125355601207428) (lf 1117012563684425818) (lf 125355601207428) (lf 125355601207428)) (node (lf 8634004080183119200394) (lf 819747494782468136) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 108203214782563847118798918) (lf 8412679184486756958292) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 112159850864778) (lf 83572212072472) (lf 7969759136447480545306) (lf 112159850864778)) (node (lf 95668988559498) (lf 963853888912719896) (lf 95668988559498) (lf 95668988559498)) (node (lf 14430150867) (lf 136347495333932) (lf 14430150867) (lf 14430150867)) (node (lf 132507192058031) (lf 9150639026026098540640) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 117108257235077) (lf 1008898684568207400) (lf 855780693203468336) (lf 117108257235077)) (node (lf 30239992635415) (lf 8855419023669752184856) (lf 30239992635415) (lf 30239992635415)) (node (lf 66526963769429) (lf 981902372551442484) (lf 66526963769429) (lf 66526963769429)) (node (lf 2039929) (lf 6272640657369000624136) (lf 2039929) (lf 2039929))) (node (node (lf 85232590957989897410068490) (lf 1116992772206690358) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 15235375299) (lf 1116992771199516700) (lf 15235375299) (lf 15235375299)) (node (lf 105785658223678075989245982) (lf 8412724203990356328502) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3195173) (lf 8191048000041778364428) (lf 3195173) (lf 3195173)))) (node (node (node (lf 10000375941) (lf 3457381) (lf 999880488116797460) (lf 10000375941)) (node (lf 127005338427555) (lf 1035953267949748324) (lf 127005338427555) (lf 127005338427555)) (node (lf 1695823) (lf 8043600163634562908200) (lf 1695823) (lf 1695823)) (node (lf 66527500755045) (lf 9150593983432754987092) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 1433735) (lf 1008889888475185176) (lf 8781587015776552484896) (lf 1433735)) (node (lf 7449485359) (lf 1116976278525083672) (lf 7449485359) (lf 7449485359)) (node (lf 119311307530437) (lf 1117009263874179116) (lf 119311307530437) (lf 119311307530437)) (node (lf 1974385) (lf 5534653800828964536328) (lf 1974385) (lf 1974385))) (node (node (lf 84023517546408279781031942) (lf 126453166161964) (lf 999907975907491910) (lf 84023517546408279781031942)) (node (lf 3691421721) (lf 9371981900930087698456) (lf 3691421721) (lf 3691421721)) (node (lf 136903762043033) (lf 1053965465221333044) (lf 136903762043033) (lf 136903762043033)) (node (lf 140204310257855) (lf 792708308187611144) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 2080595991) (lf 139647305891898) (lf 2080595991) (lf 2080595991)) (node (lf 125908377247941) (lf 1053954470104891420) (lf 125908377247941) (lf 125908377247941)) (node (lf 6510338137) (lf 9372062982216054931510) (lf 6510338137) (lf 6510338137)) (node (lf 3440941) (lf 765688909446594572) (lf 3440941) (lf 3440941)))) (node (node (node (lf 1122313) (lf 3244399) (lf 8191102048734865047574) (lf 1122313)) (node (lf 2751782921) (lf 83566373601304) (lf 2751782921) (lf 2751782921)) (node (lf 14966972619) (lf 7896161319033439420456) (lf 14966972619) (lf 14966972619)) (node (lf 58830516477995) (lf 8412724221582542372950) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 10805715085) (lf 100064618266652) (lf 8781415882289246978086) (lf 10805715085)) (node (lf 16040583343) (lf 1008889885857628184) (lf 16040583343) (lf 16040583343)) (node (lf 47834326425623) (lf 1053942375476805684) (lf 47834326425623) (lf 47834326425623)) (node (lf 974899) (lf 8781316786604770230280) (lf 974899) (lf 974899))) (node (node (lf 48930482233367) (lf 123154631229492) (lf 48930482233367) (lf 48930482233367)) (node (lf 1414162721943142426) (lf 1116985074618007580) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 52232909840411) (lf 1117024657037197364) (lf 52232909840411) (lf 52232909840411)) (node (lf 3211529) (lf 972852293282758664) (lf 3211529) (lf 3211529))) (node (node (lf 15100813465) (lf 1035944469373550603) (lf 15100813465) (lf 15100813465)) (node (lf 15503909063) (lf 1080981565829988380) (lf 15503909063) (lf 15503909063)) (node (lf 123709555343520) (lf 7896161338824648720460) (lf 123709555343520) (lf 123709555343520)) (node (lf 3309881) (lf 6124994653782087483412) (lf 3309881) (lf 3309881))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3195211) (lf 7305631310497920057364) (lf 77978150488493595035746308)) (node (lf 55528357437477) (lf 1117010364661170262) (lf 55528357437477) (lf 55528357437477)) (node (lf 58829979623499) (lf 1080990361923141660) (lf 58829979623499) (lf 58829979623499)) (node (lf 125909316706469) (lf 9371954907919625748556) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 1269899) (lf 3187075) (lf 7010483408616565243930) (lf 1269899)) (node (lf 92919873962120) (lf 8043537104443686584344) (lf 92919873962120) (lf 92919873962120)) (node (lf 132506252353741) (lf 8855473075661373751336) (lf 132506252353741) (lf 132506252353741)) (node (lf 61030076833839) (lf 9371981937213971415130) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 14161207443) (lf 136348502523932) (lf 7969786166841337839658) (lf 14161207443)) (node (lf 3691421747) (lf 9371900836136794882072) (lf 3691421747) (lf 3691421747)) (node (lf 8191327264458147414166) (lf 1080976068271767604) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 7986667575) (lf 8781343808202534502408) (lf 7986667575) (lf 7986667575))) (node (node (lf 119307817394313) (lf 981884783385329718) (lf 119307817394313) (lf 119307817394313)) (node (lf 4765294659) (lf 131948911951900) (lf 4765294659) (lf 4765294659)) (node (lf 1826911) (lf 8486457137089800208438) (lf 1826911) (lf 1826911)) (node (lf 3293463) (lf 8781316788803793485836) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1089541) (lf 3277145) (lf 7969786154746709934100) (lf 1089541)) (node (lf 56628540203047) (lf 1026943869403299936) (lf 56628540203047) (lf 56628540203047)) (node (lf 44535388921925) (lf 963862685005807656) (lf 44535388921925) (lf 44535388921925)) (node (lf 127008828350631) (lf 9150548947436481200212) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 647185) (lf 83571943833624) (lf 855768598575562778) (lf 647185)) (node (lf 26941055131685) (lf 1143997876691894296) (lf 26941055131685) (lf 26941055131685)) (node (lf 14698602707) (lf 1008906378532012076) (lf 14698602707) (lf 14698602707)) (node (lf 131407411994831) (lf 9372063005305799114848) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 954846693886673028) (lf 1080956277062172679) (lf 972874283515314224) (lf 954846693886673028)) (node (lf 100617327796375) (lf 8486511163792654336024) (lf 100617327796375) (lf 100617327796375)) (node (lf 12691900407449987498068) (lf 1080981565829988404) (lf 12691900407449987498068) (lf 12691900407449987498068)) (node (lf 16712122584) (lf 7453232278088559411208) (lf 16712122584) (lf 16712122584))) (node (node (lf 119857170497674) (lf 112159514787898) (lf 119857170497674) (lf 119857170497674)) (node (lf 11953940565910645915652) (lf 117653516009500) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 123710025162959) (lf 8486529194683838267446) (lf 123710025162959) (lf 123710025162959)) (node (lf 3227943) (lf 7010483400919983849484) (lf 3227943) (lf 3227943)))) (node (node (node (lf 13221666949) (lf 3424615) (lf 8191048005539336503318) (lf 13221666949)) (node (lf 8486285992611741450374) (lf 1144039659006836836) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 7449747535) (lf 8633895973994342301736) (lf 7449747535) (lf 7449747535)) (node (lf 66527500754985) (lf 8634112170965712289876) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 1187857) (lf 1035911486239457304) (lf 6494001601647080685604) (lf 1187857)) (node (lf 4228243495) (lf 7822239225953552613400) (lf 4228243495) (lf 4228243495)) (node (lf 118761551708356) (lf 1144037459110920236) (lf 118761551708356) (lf 118761551708356)) (node (lf 62129454063665) (lf 7453115184498247565320) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 118209782145171) (lf 139647305891884) (lf 972888577166475338) (lf 118209782145171)) (node (lf 8120623129) (lf 9372026936926361485336) (lf 8120623129) (lf 8120623129)) (node (lf 16711885013) (lf 1035953265466703924) (lf 16711885013) (lf 16711885013)) (node (lf 140204243140798) (lf 7305793433487435923464) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 6375596055) (lf 1008918476045942860) (lf 6375596055) (lf 6375596055)) (node (lf 8412670172895966150788) (lf 963886874261880860) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 53332689952801) (lf 963886874261880890) (lf 53332689952801) (lf 53332689952801)) (node (lf 3211569) (lf 8781442889593360089100) (lf 3211569) (lf 3211569)))) (node (node (node (lf 9740061028098481635332) (lf 3342703) (lf 7305676347593705472022) (lf 9740061028098481635332)) (node (lf 26940786647049) (lf 954846689523630104) (lf 26940786647049) (lf 26940786647049)) (node (lf 16040845519) (lf 8486457129393218813992) (lf 16040845519) (lf 16040845519)) (node (lf 1630361895557480490) (lf 9150593984532266614870) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 11879456905) (lf 112159246352412) (lf 7969849215037097885734) (lf 11879456905)) (node (lf 62125695672361) (lf 8043699234030272217112) (lf 62125695672361) (lf 62125695672361)) (node (lf 103367511432038939215151126) (lf 112155286782004) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2023635) (lf 6272568599774962565128) (lf 2023635) (lf 2023635))) (node (node (lf 18143619751945) (lf 126453166161972) (lf 18143619751945) (lf 18143619751945)) (node (lf 69823216705567) (lf 116553870049308) (lf 69823216705567) (lf 69823216705567)) (node (lf 120410684874907) (lf 1008906378532044854) (lf 120410684874907) (lf 120410684874907)) (node (lf 3326217) (lf 1071931485487693832) (lf 3326217) (lf 3326217))) (node (node (lf 2617548835) (lf 1080980468130512980) (lf 2617548835) (lf 2617548835)) (node (lf 14564253893) (lf 1026940568519524380) (lf 14564253893) (lf 14564253893)) (node (lf 7181492323) (lf 8486457149184428113996) (lf 7181492323) (lf 7181492323)) (node (lf 3522875) (lf 8191029990041315360788) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 1335429) (lf 3178833) (lf 720657311219318804) (lf 1335429)) (node (lf 88255274414891845003001860) (lf 1008926172358901850) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 113813212455107) (lf 1144046255204073500) (lf 113813212455107) (lf 113813212455107)) (node (lf 125909249589412) (lf 9371972922318135263308) (lf 125909249589412) (lf 125909249589412))) (node (node (lf 42333143965709) (lf 3383707) (lf 6272631660065350516762) (lf 42333143965709)) (node (lf 58827026571307) (lf 8633832914803465977880) (lf 58827026571307) (lf 58827026571307)) (node (lf 15101206673) (lf 9372062974519473537064) (lf 15101206673) (lf 15101206673)) (node (lf 110621361578709332299202606) (lf 8855464099248444571744) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 1220629) (lf 92368036855848) (lf 8191246174918057443370) (lf 1220629)) (node (lf 12282388627) (lf 8486466127796380549144) (lf 12282388627) (lf 12282388627)) (node (lf 9076798001593970114710) (lf 981901273039798324) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16712130743) (lf 6125057697579801018376) (lf 16712130743) (lf 16712130743))) (node (node (lf 972861642219094152) (lf 1026920779927552054) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 13356277955) (lf 954863182198259740) (lf 13356277955) (lf 13356277955)) (node (lf 69825498701903) (lf 8412679167994082541622) (lf 69825498701903) (lf 69825498701903)) (node (lf 3277083) (lf 6051225687487578062860) (lf 3277083) (lf 3277083)))) (node (node (node (lf 4630585349) (lf 3293535) (lf 7674728321559367811092) (lf 4630585349)) (node (lf 88859811120685952419553286) (lf 1053965467167572064) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 5167996941) (lf 1035920280117477416) (lf 5167996941) (lf 5167996941)) (node (lf 135805189808295) (lf 8634058127770183745620) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 647215) (lf 83571943882776) (lf 747685506053357600) (lf 647215)) (node (lf 1351106279510458404) (lf 954846689523826712) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 14698569875) (lf 1116992771199516716) (lf 14698569875) (lf 14698569875)) (node (lf 140203773452495) (lf 9372063007504822370404) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 30238247673875) (lf 1116985075893731368) (lf 999906876395864132) (lf 30238247673875)) (node (lf 135801968320663) (lf 9371954879332323426328) (lf 135801968320663) (lf 135801968320663)) (node (lf 123709622509781) (lf 1026940568519524404) (lf 123709622509781) (lf 123709622509781)) (node (lf 2040024) (lf 6494019600652427411464) (lf 2040024) (lf 2040024))) (node (node (lf 1946378261) (lf 123154362794042) (lf 1946378261) (lf 1946378261)) (node (lf 125907840311491) (lf 128649974464540) (lf 125907840311491) (lf 125907840311491)) (node (lf 140202699612367) (lf 8855473083357955145782) (lf 140202699612367) (lf 140202699612367)) (node (lf 3162411) (lf 6272631652368769122316) (lf 3162411) (lf 3162411)))) (node (node (node (lf 73735) (lf 3309929) (lf 8191075027137100775446) (lf 73735)) (node (lf 1384489) (lf 1080992562758418538) (lf 1384489) (lf 1384489)) (node (lf 6375989319) (lf 1053934678895444008) (lf 6375989319) (lf 6375989319)) (node (lf 66528037642281) (lf 8855491114249139077204) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 5435957261) (lf 1080947482781679640) (lf 8781415881189735350308) (lf 5435957261)) (node (lf 11879702695) (lf 8412535036313332006936) (lf 11879702695) (lf 11879702695)) (node (lf 118761551593620) (lf 100059450884148) (lf 118761551593620) (lf 118761551593620)) (node (lf 1657386792259289136) (lf 8781280757807751200776) (lf 1657386792259289136) (lf 1657386792259289136))) (node (node (lf 963870386017198214) (lf 9328607284) (lf 972891875701358672) (lf 963870386017198214)) (node (lf 8120508441) (lf 819747494782369820) (lf 8120508441) (lf 8120508441)) (node (lf 15101272217) (lf 1144039658134208564) (lf 15101272217) (lf 15101272217)) (node (lf 3195139) (lf 8191246156226359771144) (lf 3195139) (lf 3195139))) (node (node (lf 53328528777233) (lf 1117004867103031372) (lf 53328528777233) (lf 53328528777233)) (node (lf 12027736550504384708614) (lf 1035944469373550620) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 12986944728738332016672) (lf 1117009263874179130) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3326257) (lf 7969930265536739541004) (lf 3326257) (lf 3326257)))) (node (node (node (lf 11342520453) (lf 3457393) (lf 8191210135125922136086) (lf 11342520453)) (node (lf 57727112224777) (lf 1026904284635299864) (lf 57727112224777) (lf 57727112224777)) (node (lf 12396644407632502292496) (lf 8412679160297501147176) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 129207851638955) (lf 9371981935014948159574) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 14027202705) (lf 117657073008668) (lf 8191237165519779430438) (lf 14027202705)) (node (lf 11216124826914795126824) (lf 8633995044390051610648) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 122610110881991) (lf 126450682773556) (lf 122610110881991) (lf 122610110881991)) (node (lf 1728691) (lf 7969669054559328321544) (lf 1728691) (lf 1728691))) (node (node (lf 2214797321) (lf 131950724382772) (lf 2214797321) (lf 2214797321)) (node (lf 96114251522628260181950494) (lf 136347495268380) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 120410617757850) (lf 8043699250522946633782) (lf 120410617757850) (lf 120410617757850)) (node (lf 3162383) (lf 6051198665889813790732) (lf 3162383) (lf 3162383))) (node (node (lf 11208532131) (lf 1144030862913814612) (lf 11208532131) (lf 11208532131)) (node (lf 14564253833) (lf 1144034160575987740) (lf 14564253833) (lf 14564253833)) (node (lf 15369789603) (lf 9371900864724097204300) (lf 15369789603) (lf 15369789603)) (node (lf 3309887) (lf 6272586620770541846548) (lf 3309887) (lf 3309887)))))) (node (node (node (node (node (lf 548869) (lf 3162439) (lf 7969687075554907602964) (lf 548869)) (node (lf 12013854883) (lf 1026938372113596502) (lf 12013854883) (lf 12013854883)) (node (lf 118761216065732) (lf 1117015860944044060) (lf 118761216065732) (lf 118761216065732)) (node (lf 15772442787) (lf 8412697194487219961932) (lf 15772442787) (lf 15772442787))) (node (node (lf 6198790635083801870468) (lf 3473779) (lf 972859989864153110) (lf 6198790635083801870468)) (node (lf 97318121824421) (lf 1143997876691763224) (lf 97318121824421) (lf 97318121824421)) (node (lf 123709085573325) (lf 8412724196293774934056) (lf 123709085573325) (lf 123709085573325)) (node (lf 1071985919098699946) (lf 8634085152666482901082) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 1812127763) (lf 125353654517788) (lf 8191291208715307974694) (lf 1812127763)) (node (lf 16174686383) (lf 8043735262827291246616) (lf 16174686383) (lf 16174686383)) (node (lf 122609976631447) (lf 954875276826345524) (lf 122609976631447) (lf 122609976631447)) (node (lf 8121147479) (lf 6272586614173472079880) (lf 8121147479) (lf 8121147479))) (node (node (lf 84122774184073) (lf 139647037456436) (lf 84122774184073) (lf 84122774184073)) (node (lf 139650796011694) (lf 116553870114844) (lf 139650796011694) (lf 139650796011694)) (node (lf 745501) (lf 8855355989767643299894) (lf 745501) (lf 745501)) (node (lf 3326223) (lf 7231790286609372577804) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1204363) (lf 3342673) (lf 738671709728833556) (lf 1204363)) (node (lf 1026913085091496068) (lf 1053962168901124186) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 129207314800843) (lf 1026913080728453160) (lf 129207314800843) (lf 129207314800843)) (node (lf 57731273252903) (lf 9372062994310682837068) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 112709673787525) (lf 3539327) (lf 8191102050933888303130) (lf 112709673787525)) (node (lf 90068884478223274941366282) (lf 819738698689380376) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 5839167571) (lf 123151745187884) (lf 5839167571) (lf 5839167571)) (node (lf 132507192090799) (lf 9150621011627589025888) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 83417800140907063963435012) (lf 963862688294420520) (lf 8781623050071129653290) (lf 83417800140907063963435012)) (node (lf 4228309031) (lf 8265123213309972791320) (lf 4228309031) (lf 4228309031)) (node (lf 66526963769431) (lf 1080980466318344244) (lf 66526963769431) (lf 66526963769431)) (node (lf 16577781943) (lf 7969732104954111623176) (lf 16577781943) (lf 16577781943))) (node (node (lf 50031738740763) (lf 1080963975187660854) (lf 50031738740763) (lf 50031738740763)) (node (lf 14161600707) (lf 1035927976698888220) (lf 14161600707) (lf 14161600707)) (node (lf 105784551419033653416149022) (lf 8412697182392592056374) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3277089) (lf 7305604284502109274124) (lf 3277089) (lf 3277089)))) (node (node (node (lf 10000343173) (lf 3375461) (lf 8191327227616722354196) (lf 10000343173)) (node (lf 127005338443943) (lf 1117015862219309152) (lf 127005338443943) (lf 127005338443943)) (node (lf 114362968260748) (lf 7527091329569755938856) (lf 114362968260748) (lf 114362968260748)) (node (lf 1108016365720617126) (lf 8486511196778003169364) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 1695889) (lf 963853892201398296) (lf 8781442900588476366880) (lf 1695889)) (node (lf 3288719403) (lf 1035911484024455192) (lf 3288719403) (lf 3288719403)) (node (lf 5973385237) (lf 963886874261880876) (lf 5973385237) (lf 5973385237)) (node (lf 9372026984762365821102) (lf 9372063010803357253738) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 84023517438318590189256710) (lf 112159514787884) (lf 8781587036667273412678) (lf 84023517438318590189256710)) (node (lf 1107989974220062870) (lf 8634112137980363456536) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 123709622509721) (lf 1144034160575987764) (lf 123709622509721) (lf 123709622509721)) (node (lf 1720444884563509310) (lf 8191120055436793167880) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 2214846487) (lf 136348502523962) (lf 2214846487) (lf 2214846487)) (node (lf 15369674949) (lf 1008918473160097820) (lf 15369674949) (lf 15369674949)) (node (lf 1144037465621446862) (lf 9371999931821271629878) (lf 1144037465621446862) (lf 1144037465621446862)) (node (lf 3326251) (lf 7010528436916257636364) (lf 3326251) (lf 3326251)))) (node (node (node (lf 1237127) (lf 3457387) (lf 7305658333195195957270) (lf 1237127)) (node (lf 3288670247) (lf 1144050654123114616) (lf 3288670247) (lf 3288670247)) (node (lf 14966989007) (lf 8486421100596199784488) (lf 14966989007) (lf 14966989007)) (node (lf 13282196226605860028456) (lf 9372062998708729348180) (lf 13282196226605860028456) (lf 13282196226605860028456))) (node (node (lf 5436088337) (lf 9328492572) (lf 972867686445547556) (lf 5436088337)) (node (lf 16040452267) (lf 9371765728147973521432) (lf 16040452267) (lf 16040452267)) (node (lf 52232775720983) (lf 1008906378532012084) (lf 52232775720983) (lf 52232775720983)) (node (lf 132507124760752) (lf 7305577260705321746440) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 1677910037) (lf 119855827861556) (lf 8781650096957661364312) (lf 1677910037)) (node (lf 34638576050203) (lf 1026913080728420380) (lf 34638576050203) (lf 34638576050203)) (node (lf 6376087635) (lf 1080992560946430004) (lf 6376087635) (lf 6376087635)) (node (lf 3482023) (lf 8191264170624869285896) (lf 3482023) (lf 3482023))) (node (node (lf 10625756950164750401552) (lf 1008922874092453972) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 15503777987) (lf 981902372551442460) (lf 15503777987) (lf 15503777987)) (node (lf 123709958062240) (lf 1117015860944044090) (lf 123709958062240) (lf 123709958062240)) (node (lf 3178809) (lf 1071933684510949388) (lf 3178809) (lf 3178809))))) (node (node (node (node (lf 286739) (lf 3293511) (lf 6125039689778361270292) (lf 286739)) (node (lf 8338730055520019054755) (lf 1080981567373705302) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 118761216065672) (lf 1080989262411497500) (lf 118761216065672) (lf 118761216065672)) (node (lf 1603338648727339044) (lf 8486511192379956658252) (lf 1603338648727339044) (lf 1603338648727339044))) (node (node (lf 352267) (lf 3424633) (lf 6051252716781923729434) (lf 352267)) (node (lf 792726454291169416) (lf 7527028270378879615000) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 15101206733) (lf 8486529186987256873000) (lf 15101206733) (lf 15101206733)) (node (lf 69826572574823) (lf 8486529214475047567450) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 14161191059) (lf 128651921014812) (lf 999890383721447462) (lf 14161191059)) (node (lf 16174686353) (lf 8634031073187070640152) (lf 16174686353) (lf 16174686353)) (node (lf 135804653068439) (lf 1026932871938015284) (lf 135804653068439) (lf 135804653068439)) (node (lf 8523800631) (lf 7453178234893030866952) (lf 8523800631) (lf 8523800631))) (node (node (lf 119307280507017) (lf 954863185889493046) (lf 119307280507017) (lf 119307280507017)) (node (lf 1450145) (lf 125351036878876) (lf 1450145) (lf 1450145)) (node (lf 696397) (lf 8043735279319965663286) (lf 696397) (lf 696397)) (node (lf 3211543) (lf 7969660049559096819724) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1597587) (lf 3490135) (lf 7969759133148945661972) (lf 1597587)) (node (lf 1368103) (lf 1144034160575987719) (lf 1368103) (lf 1368103)) (node (lf 8634058124478226456714) (lf 92362869473320) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 108203214782563847118798886) (lf 8486466160781729382484) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 112159649513604) (lf 756688309341978648) (lf 8781415875692177211418) (lf 112159649513604)) (node (lf 1053937981793255562) (lf 981868287690637336) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 14698586323) (lf 139646432870444) (lf 14698586323) (lf 14698586323)) (node (lf 140203907735759) (lf 9371999954911015813216) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 83572884127876) (lf 1026913083346157608) (lf 8781541988576371720240) (lf 83572884127876)) (node (lf 34638307581975) (lf 9150566928849641881624) (lf 34638307581975) (lf 34638307581975)) (node (lf 53332287332377) (lf 1008923970718318644) (lf 53332287332377) (lf 53332287332377)) (node (lf 8121147497) (lf 6494001586253917896712) (lf 8121147497) (lf 8121147497))) (node (node (lf 10403070090) (lf 1116992772475125814) (lf 10403070090) (lf 10403070090)) (node (lf 1613893) (lf 1144014369366392860) (lf 1613893) (lf 1613893)) (node (lf 123710025195735) (lf 8855446061760190873654) (lf 123710025195735) (lf 123710025195735)) (node (lf 3227941) (lf 6051252709085342334988) (lf 3227941) (lf 3227941)))) (node (node (node (lf 11074117765) (lf 3539301) (lf 1071938082557460500) (lf 11074117765)) (node (lf 127005875298467) (lf 1053967666459263076) (lf 127005875298467) (lf 127005875298467)) (node (lf 5436465227) (lf 8264961092519480180776) (lf 5436465227) (lf 5436465227)) (node (lf 57731273498665) (lf 9371954912317672259668) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 1695879) (lf 1008889885857349643) (lf 972865487422292000) (lf 1695879)) (node (lf 3154468903) (lf 1143997876691959832) (lf 3154468903) (lf 3154468903)) (node (lf 119311307530389) (lf 1008923970718318636) (lf 119311307530389) (lf 119311307530389)) (node (lf 62129856913489) (lf 5682227753418909384712) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 100615582834835) (lf 128652189450284) (lf 8781650087062056714310) (lf 100615582834835)) (node (lf 8120623157) (lf 8855491081263790243864) (lf 8120623157) (lf 8120623157)) (node (lf 15101272277) (lf 1080987063388209204) (lf 15101272277) (lf 15101272277)) (node (lf 140203773386943) (lf 7305766411889671651336) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 4228112411) (lf 954875280517398604) (lf 4228112411) (lf 4228112411)) (node (lf 117111747289221) (lf 1080976068271767580) (lf 117111747289221) (lf 117111747289221)) (node (lf 6510338129) (lf 1008918473160097850) (lf 6510338129) (lf 6510338129)) (node (lf 3457325) (lf 8781415867995595816972) (lf 3457325) (lf 3457325)))) (node (node (node (lf 79790579942186610048679940) (lf 3260783) (lf 747680008495218710) (lf 79790579942186610048679940)) (node (lf 7046766631) (lf 819738698689249304) (lf 7046766631) (lf 7046766631)) (node (lf 16040714443) (lf 8043735271623384268840) (lf 16040714443) (lf 16040714443)) (node (lf 1630363545429098570) (lf 8486511197877514797142) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 11879456909) (lf 100064886702108) (lf 792724800862027814) (lf 11879456909)) (node (lf 1450033) (lf 1116976278525132824) (lf 1450033) (lf 1450033)) (node (lf 65427317907527) (lf 1080963973643681844) (lf 65427317907527) (lf 65427317907527)) (node (lf 811059) (lf 5682272789415183171592) (lf 811059) (lf 811059))) (node (node (lf 1677910025) (lf 125353386082356) (lf 1677910025) (lf 1677910025)) (node (lf 1564735) (lf 3490021404) (lf 1564735) (lf 1564735)) (node (lf 122610245066955) (lf 1144046255204073524) (lf 122610245066955) (lf 122610245066955)) (node (lf 3227913) (lf 8781623031379431981064) (lf 3227913) (lf 3227913))) (node (node (lf 15100813457) (lf 1035944471856726100) (lf 15100813457) (lf 15100813457)) (node (lf 127008023044291) (lf 1117010363385823260) (lf 127008023044291) (lf 127008023044291)) (node (lf 1859683) (lf 8043735291414593568844) (lf 1859683) (lf 1859683)) (node (lf 3359035) (lf 6272568606372032331796) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 1106053) (lf 3244363) (lf 7453205263087864905748) (lf 1106053)) (node (lf 55528894308389) (lf 1144031962157006934) (lf 55528894308389) (lf 55528894308389)) (node (lf 99739700883462732043010058) (lf 1117019159478976540) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 15369781444) (lf 8486529206778466173004) (lf 15369781444) (lf 15369781444))) (node (node (lf 1400971) (lf 3219847) (lf 7305631313796454940698) (lf 1400971)) (node (lf 96768366002312) (lf 8264898033328603856920) (lf 96768366002312) (lf 96768366002312)) (node (lf 123709085556881) (lf 9150620980841263448104) (lf 123709085556881) (lf 123709085556881)) (node (lf 69826438324303) (lf 9372063002007264231514) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 12013756563) (lf 136348770959388) (lf 792726999885283370) (lf 12013756563)) (node (lf 3959857203) (lf 8043744270026546003992) (lf 3959857203) (lf 3959857203)) (node (lf 9076798002144061571222) (lf 1117004865827602484) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 17114800375) (lf 7453205256490795139080) (lf 17114800375) (lf 17114800375))) (node (node (lf 720660063086346376) (lf 981884783653765174) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 5033730115) (lf 136347495333916) (lf 5033730115) (lf 5033730115)) (node (lf 53332690034775) (lf 8634031089679745056822) (lf 53332690034775) (lf 53332690034775)) (node (lf 3326231) (lf 5682272791614206427148) (lf 3326231) (lf 3326231)))) (node (node (node (lf 872488965) (lf 3211615) (lf 792714905257377812) (lf 872488965)) (node (lf 88858040197222780681601030) (lf 1026943869671735392) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 5436448843) (lf 981877083783725096) (lf 5436448843) (lf 5436448843)) (node (lf 135805726941383) (lf 9371909876321398472788) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 647179) (lf 83572212269080) (lf 8191327230915257237530) (lf 647179)) (node (lf 26941055131661) (lf 819738698689445912) (lf 26941055131661) (lf 26941055131661)) (node (lf 14430134467) (lf 1026920777309929516) (lf 14430134467) (lf 14430134467)) (node (lf 131407411994799) (lf 8855473108646722584676) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 116558232961156) (lf 1080956277062172683) (lf 8781623053369664536624) (lf 116558232961156)) (node (lf 105015642742935) (lf 8634085116382599184408) (lf 105015642742935) (lf 105015642742935)) (node (lf 12691792317210438565912) (lf 1117010363385823284) (lf 12691792317210438565912) (lf 12691792317210438565912)) (node (lf 2040054) (lf 7969741112153366380552) (lf 2040054) (lf 2040054))) (node (node (lf 18143888236565) (lf 116557561364538) (lf 18143888236565) (lf 18143888236565)) (node (lf 14295802051) (lf 119852807700508) (lf 14295802051) (lf 14295802051)) (node (lf 140202833862871) (lf 8855464076158700388406) (lf 140202833862871) (lf 140202833862871)) (node (lf 3260711) (lf 7305631306099873546252) (lf 3260711) (lf 3260711)))) (node (node (node (lf 13221798021) (lf 3457383) (lf 693636812966674454) (lf 13221798021)) (node (lf 8486322021408760414342) (lf 1053968765970890854) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 5302214727) (lf 8855256902879259574312) (lf 5302214727) (lf 5302214727)) (node (lf 66528037642341) (lf 8855473099850629562452) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 1140957193) (lf 1035911486507892760) (lf 747687705076613156) (lf 1140957193)) (node (lf 7449468967) (lf 7896026202248525037592) (lf 7449468967) (lf 7449468967)) (node (lf 118761551708308) (lf 1035953265466703916) (lf 118761551708308) (lf 118761551708308)) (node (lf 1657386792662138960) (lf 7969624018563054534664) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 819738705199775878) (lf 100064618266676) (lf 999910174930747466) (lf 819738705199775878)) (node (lf 3557105689) (lf 9372062965723380514840) (lf 3557105689) (lf 3557105689)) (node (lf 14564368537) (lf 1053967664244621364) (lf 14564368537) (lf 14564368537)) (node (lf 140203706269886) (lf 7453376393276635529224) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 6375858207) (lf 1035940071326973963) (lf 6375858207) (lf 6375858207)) (node (lf 1630279) (lf 981901273039798300) (lf 1630279) (lf 1630279)) (node (lf 6510288977) (lf 981901273039798330) (lf 6510288977) (lf 6510288977)) (node (lf 3244337) (lf 7231979437793722482700) (lf 3244337) (lf 3244337)))) (node (node (node (lf 9740061028098951421958) (lf 3375473) (lf 7305703369191469744150) (lf 9740061028098951421958)) (node (lf 57727649128485) (lf 963853888912588824) (lf 57727649128485) (lf 57727649128485)) (node (lf 1712209) (lf 8855392010868080934952) (lf 1712209) (lf 1712209)) (node (lf 131407411962059) (lf 9371954913417183887446) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 14026940553) (lf 112159514787868) (lf 8191210143922015158310) (lf 14026940553)) (node (lf 62125695672337) (lf 8265060162915189489688) (lf 62125695672337) (lf 62125695672337)) (node (lf 103367511405016791359471638) (lf 116553870164020) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 2023603) (lf 7231799291609604079624) (lf 2023603) (lf 2023603))) (node (node (lf 2214797333) (lf 128651921014836) (lf 2214797333) (lf 2214797333)) (node (lf 11732412989545260630046) (lf 119852807585820) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 122060489244874) (lf 1053942375476838454) (lf 122060489244874) (lf 122060489244874)) (node (lf 3195149) (lf 5534689831825006821388) (lf 3195149) (lf 3195149))) (node (node (lf 2885984291) (lf 1117009264881107028) (lf 2885984291) (lf 2885984291)) (node (lf 13356277897) (lf 1035947767908483100) (lf 13356277897) (lf 13356277897)) (node (lf 15504023779) (lf 8634031101774372962380) (lf 15504023779) (lf 15504023779)) (node (lf 3162431) (lf 675621314945531924) (lf 3162431) (lf 3162431))))) (node (node (node (node (lf 1597573) (lf 3211601) (lf 8781370836397368541204) (lf 1597573)) (node (lf 125905424130211) (lf 1008926172627337306) (lf 125905424130211) (lf 125905424130211)) (node (lf 120410416455883) (lf 1144050653250650140) (lf 120410416455883) (lf 120410416455883)) (node (lf 15369535652) (lf 8855473095452583051340) (lf 15369535652) (lf 15369535652))) (node (node (lf 42333143932933) (lf 3408255) (lf 6493992588950267789338) (lf 42333143932933)) (node (lf 58827831877675) (lf 8855193843688383250456) (lf 58827831877675) (lf 58827831877675)) (node (lf 16174948497) (lf 100059182432300) (lf 16174948497) (lf 16174948497)) (node (lf 110621361574202983892762670) (lf 9150612004428334268512) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 29139004497941) (lf 92368305291304) (lf 8781541985277836836906) (lf 29139004497941)) (node (lf 100067571941522) (lf 8634040080386325397528) (lf 100067571941522) (lf 100067571941522)) (node (lf 1777753) (lf 1008922871206674484) (lf 1777753) (lf 1777753)) (node (lf 17114783975) (lf 6272631650169745866760) (lf 17114783975) (lf 17114783975))) (node (node (lf 972865490711134344) (lf 1035927978913873974) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 13624713411) (lf 963870381587218460) (lf 13624713411) (lf 13624713411)) (node (lf 69825498701855) (lf 8486466144289054965814) (lf 69825498701855) (lf 69825498701855)) (node (lf 3293467) (lf 6125012663782550487052) (lf 3293467) (lf 3293467)))) (node (node (node (lf 1409392645) (lf 3318163) (lf 8191246162823429537812) (lf 1409392645)) (node (lf 88859811120685952352403462) (lf 1080987064931844192) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 44535388872717) (lf 1053934678895394856) (lf 44535388872717) (lf 44535388872717)) (node (lf 1108016365720846534) (lf 8855419056655101018196) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 81605370723245044590002182) (lf 83572212318232) (lf 8781415878990712094752) (lf 81605370723245044590002182)) (node (lf 1351106279510458380) (lf 963853888912785432) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 8043744303020015894674) (lf 954875276826345516) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 140203773452463) (lf 9150639029324633423974) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 30238650343447) (lf 9328558124) (lf 909835983359918150) (lf 30238650343447)) (node (lf 855784546461073558) (lf 8486529178191163850776) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 14564384981) (lf 1035947767908483124) (lf 14564384981) (lf 14564384981)) (node (lf 2089087) (lf 7010528434717234380808) (lf 2089087) (lf 2089087))) (node (node (lf 1946378253) (lf 123154631229498) (lf 1946378253) (lf 1946378253)) (node (lf 125908377182403) (lf 136347495383068) (lf 125908377182403) (lf 125908377182403)) (node (lf 140202699579599) (lf 9150620988537844842550) (lf 140202699579599) (lf 140202699579599)) (node (lf 3195179) (lf 7969732107153134878732) (lf 3195179) (lf 3195179)))) (node (node (node (lf 188423) (lf 3342697) (lf 720658410730946582) (lf 188423)) (node (lf 26940786663461) (lf 1117021359777448042) (lf 26940786663461) (lf 26940786663461)) (node (lf 7449731143) (lf 1116985074618155048) (lf 7449731143) (lf 7449731143)) (node (lf 13282196226605860044900) (lf 9150639019429028773972) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 2214731785) (lf 1116976279532273688) (lf 7969786163542802956324) (lf 2214731785)) (node (lf 12819243183) (lf 8486322012608304431128) (lf 12819243183) (lf 12819243183)) (node (lf 1761367) (lf 918834384642424884) (lf 1761367) (lf 1761367)) (node (lf 132507191877809) (lf 5534689829625983565832) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 963870385950048390) (lf 112159514787892) (lf 8781623070961850581072) (lf 963870385950048390)) (node (lf 1405152774043533336) (lf 918826688060915740) (lf 1405152774043533336) (lf 1405152774043533336)) (node (lf 136904298930329) (lf 1053968763756265524) (lf 136904298930329) (lf 136904298930329)) (node (lf 3252619) (lf 891787499989942280) (lf 3252619) (lf 3252619))) (node (node (lf 10625473221738958618640) (lf 963886877550231636) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 12027736550504854511622) (lf 1053958868151468060) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 123710025179345) (lf 981902372551442490) (lf 123710025179345) (lf 123710025179345)) (node (lf 3391797) (lf 8781587004781436207116) (lf 3391797) (lf 3391797)))) (node (node (node (lf 92919001391241) (lf 3482023) (lf 855766399552307222) (lf 92919001391241)) (node (lf 3288670217) (lf 1035911484024258584) (lf 3288670217) (lf 3288670217)) (node (lf 12396716465226540220432) (lf 9150548923247225389096) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 130857656139978) (lf 9150666042126304673878) (lf 130857656139978) (lf 130857656139978))) (node (node (lf 7674638256168252833928) (lf 119856096296988) (lf 7453376409769309945894) (lf 7674638256168252833928)) (node (lf 91882494582086001678942224) (lf 8855355973274968883224) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 122610110881943) (lf 128649974464564) (lf 122610110881943) (lf 122610110881943)) (node (lf 135255098540210) (lf 8191029983444245594120) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 48930482233353) (lf 136347495333895) (lf 48930482233353) (lf 48930482233353)) (node (lf 12819292335) (lf 139646432804892) (lf 12819292335) (lf 12819292335)) (node (lf 999919527894007962) (lf 8265060179407863906358) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3211535) (lf 6124985642184786214924) (lf 3211535) (lf 3211535))) (node (node (lf 11476967587) (lf 981902375571374166) (lf 11476967587) (lf 11476967587)) (node (lf 14564335813) (lf 1026943867054456860) (lf 14564335813) (lf 14564335813)) (node (lf 15772475619) (lf 8043744298613848326220) (lf 15772475619) (lf 15772475619)) (node (lf 3326271) (lf 7010456383720266088468) (lf 3326271) (lf 3326271)))))))
set_option maxRecDepth 524288 in
private def p41679 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1df43c0889511121dac3c8806f25a6051296ac6d308fd4b4e12e832504a54b460479248a59f201c3b5476180ba02443b09232a55b017495652cd87324a7a965c05d02fa09b40378005046d486e90d80bea5930b3c8fa52c781fa4b0a962c809102b225c40a52c3812e0b6c069442f813210ba960c327047d4afe02e80bf0efa22543b58073000a4a42910c7410b59202e05f9221028d01c605f877d0f022254444876b101601c400383d8a57b0cdc1c34431813210c2926c06905ba034a03bc077249a0792959c1cf011a4aca95dc5cb08f94ae62e58480a56f119c2e452b5865e4812959c10725630cbc92452af8926034a94dc0e108ae4a6a956c2690602469c8fa5233889e017491952ab80ba0f6a954c0bf0efa225440e847ea54f017400380708f0f1e1c05f52a58b960792951c74106f94a8602e8169028d4a7e335841aa53b17548c3529b85061d7e02e875ea53313c422e876107bd4a5e3be80be8edf1dbc44487d706014a5602e8076a52702fc3be88950ed601ca948d1f704714a3e0b79204a51b469c18048839132220c378528b80ba098c01d806ea5130d9c1bb5287a4961f5a942d1ef00ed4a0e0b480df04d20b24902528180ba01c293fc05d007a01c293ec5d50901481602e922b107e1ee411b800f000a4812915c05d0ee61e54915521ba43608f293dc74106f549e605f837b0f061fee43887faa41302fc90481e4a417005405f920b0eb91f1641f87c4a4ef0b84365527580ce13fc0ac481190022042939c83f0f3d49c60ff82228eff1dfc05f5187817e12048c3877ca4df0b84370526da49a077a935c1fd04450a961b382a4911f01a44475269811e0a92933c89f0fe322643f8477b8f8a20fc3bd523d812603bc91e51e9a3d2047c0918bdea3d32c3c0928a80914b0b74129488f85ba47a2422c891111d1e163c280be905f20bc42288a4905322644145265848a0d02931c24906814986386859b0e8d497e570925d86b633b292dc31906e20daa44dc89d11364732043c0f30316021a92cc46901a5495e23a85c48f6303ac3d85255817e482c3df47bd912a1ef2929c5df0a3149460fc862b047d493e44487b4a49b1e94925c8890edd491603082692489492602f80bf244205323f7c89d0fdd491e3df87d505fd491601c806e8eef225c3bb5243a3e20bfa920c7d3060148fe8b98846a3ff1bc48ff8846a47b013c0545235811e01840fc9235054e1ecc90fc8970f7d486e90f87b499b7018491a47b18126011405447638d1a336a3b0c811017e1d8c3c3475b8f621ee43ad87610ed6203c90d523b8f0202fa3afc0bf0efa1e043ad875f0ed6202c90dd21b00e548e6444880aa46f1ee441f880ea46b07e411c523387320f6a918c39909e20f82917c16f242948b602f80e104fe05bc05f877d0f021d6c3af876b0f2248ae037800302891f5644b87d4a4530264913c46301a5489691080bea43b487405f522391121e42910c791243f22243c0521d8f06467c0a247db8ec21f6a90dc00707b548665648acb0d1a2b3a3c6c8950f19485e02f803b01be05a490ac06f23df02fc8f7876a8f3b21c43ce5201a4021ec2909c1cd0289484644a87b0a41f0194043479b912e1e6a403c895100d483605f879b2417225c3bf5209a3de1e820d9c0950365481e08481568f271e4c43887b6a40b051403792038f1a480644a876a824f077c09387898f46225c3c451ff913a2202116c0970459466604c9198a3fb1d843dc51fb85d20d128fcc89f10c7226443151f78f7202fc3b08784845b0b941584225844a007411641b5812a06d28fac1f9046d06d608881b4a3e70bec8f8c0bf0fa647be44a877ca3db03141c351eb80d20ba48f4c1fd04a521f603482e903fa09523b3c76710f9479e2ca85e8a3cb1c0c3a29175a2ea1cca3b4c01f0062088a3b2c89b11421da43b2887710aa1b64133862ea3c703d418851e188ee110a8efc0950369477623885c8a3b71aa43a951d98e52054c18d8342a3af0f0426a51d5840e082437f51d38aaa1cd28e8c07f033d473e0a98344a39b1c0c3a347df91321f7a8e5c49f01a5472638e8738a38f466c01951c58e1e1d1a8e1c71b0a921ce2442c8850de1470624c86e6a37f1c6439b482b913a20aa3f0c8910fc146f6187830701a51c5638a8529028613d28ddc2e5055946e617182aea36f0f3422151b5884a110a8d9c7430dae46c644d889d10ed46be0ff82aca35b1434282811aa357019407a828d010d146e1d2851aa353026423583a50861387e0c28e19821204ba70bce171c32192c32b8e209c3338943268e1e9c2f386c70c86511c2d469e3d888950fa54696238850d0b811fde44a87f6a347031c0f851a1901a467e4388792a33b032c0678032a337080410186fea33311b421851978e2e1c6c2e151958dc21ba4170919388ea034a81fc10f097d3fd68238ff509d240fa8c8c7190e75463e079818b03e146362ad873ca3171c5c39c5189900e461e44a881ca30b0b84364451b813211ac21545158a361bd428a518387e614528bfc099073e45fa8c0c5e308ce17128bfc44108c610aa8bec205055945ee4468849913221228bcc63b22d945de245849d01a545d64459173913a226a0d8c119036145c637c86f50c8a18fc17582529c6738cc72585231ce538ce293852d1c6545be25884b3006545b610282e304b5) (ReplayFast.packedGroup 6 0x48e48fe923b001608e29dac09108b621aa9d9c01b04454ec631788570de10df61b3837ca75f10bc218839f08954eb63bb8808a7570e649d4c3db274f4b3c03953a581f61e429d1c05f09e2221c8d0814ca74300f4070828300e54e7e2ff867ea73b00f41ed939ba59e4a02022c04501554e6608890168ae304440d741b18ae206c29cbc5ff0d8d4e5636786230d314e4e3908752a7230ca40a2538f8aba17aa936c1c924d94e360e9832f02894e2e25a85af0aed4e260ab815f09fe06829c3c10b035d4e163988664a70706bc0d981190aed491e15a81f7248d1f0616781f906ce0cbc3e052f38c0e4bca9c0c6310c6e1bfa9bfc2e101a54df619792f88753150c2db85e4874f0ea41d386fea6f720441ec5255811e0b441b39254a6f3480411c5377a53e08e29bac26d25911f063e082a8a6e71abc3a85341838a4d029b8c47107e14dbe9089362a6db1c842db8754a6d71dd44138480a6d31ae43a84f638dbe3d8a9b3c5f90c2d4d9635186829c33011c70c5363864e4b229b0c06701a5077e0ef935f8f4a492c940535d8be218429adc03725014d661b382d10f321ef49ac800f05514d661b381cf03514d5e0148222a6ab0124111535385be4b4a3d7c1f7054e1ebc10d53518d921b1c9a7c5ff0d094d3629f84ad23ad4d2e1ca83d8a6931a9406953478212057a9a2c06725e94d0e2f181f0a68300dc0dc926ca67f08e499ec01307b54cc623a9330a6770c9411e533986760ccc37f5337859218943688698a3270bb48c953358bf21a12999c5ff0c8938660c38e1886bf0d7c96453318e9e4c92997c32b24254cb618b8368a65721ac3c3876b102201cc00383d8a65310cc1d943b584721ecc3dd88051022217c1da83dd0a46198a993c4f102994c9617686c8a6471f6c18053218d0a17e4303822aa63f0e741f8531d89be4c6e31083f0a633466c11552cda3fa1dcc94a47c1a59a1f0298bc6d306014c563139313872a0f6a988c46507e14c3e3908750a61b04240ab435f8f6e1fac1af530b89361ba2984c2ed260f11cc069530589221ba2923c2c7248e0a9a981d24f10414c069259294a5ff114443552fd82f201ba97dc2fb25221f5a1d1c3a307421bfa975c06f2406484a96bc7210b6e1d423d7c7af0f8106460798191008e483a966d24f25914b2e0b49212a56703c405452ad846e47f43b98072a557058494a434782b21ca41a0433f867e1bdc1a352a1847a4a7e91b83daa5371cc41b152978f861fec1bb5291a49601ca3bec0690ef901de02e8076a5070184948521b80c2486a93ec0df25954946048929a8ec3115c3b0523585924ab23adc0630eb5485e0e39216a463018497542a5811e0a92910c45324f9227616583009133024494f489781224b3244ac4612441224616a92b29113018c928488788b248c2442c06b25ad22060e392a090ff071c941487588a24aaa439c2cf246901ce02e807280df0174037407580ba01d20d4c08d035108de0308236854f023c15341ab811a06aa0d6c08d03590f7603183dc87b7018c1ed40a38116028a20cc09108310f6603183d887c3018c1f043df80c60f7a11dc061047508fe030823e8473018411c423d80c208f20a6c05f0299051e02f81468293017c0a4414b80be052a0a2c05f0289105e0488416814b022c05242a9811e0aa220dc091083521c6448888490ab224442a482d912220b2425c89110951f2e44c87ca90b7222442d4833911220ca3f4c8890fd11ebe44487ae8f1722243c5486b912a4a5a409c89510d5200e44a88128feb200c3fa47e590061f923e8c8030fa1219e43f886690af21fc42b484d90fe21323aec89d0eb9218644e886090a322744284801900221d242fc80110bd21064008840904f2004413483f907e21ca42ec83f10b91fb641f87ec907721c441d483590e220d23f5c8710fd51e9e43887a6802b225c00a4805912e20123d6c8970f591bc644386f08ebb220437840158eba0052936c0df00ba49b297cc367039e0b441bb52c980c24b22909c10700be484a97bc0eb008a483a452c0691149021e0328086a373025c8dc51bb812e46ea8d7c097235d10ae04c842a815f024c057517980d245e2129c06904a510b604c842c84b701a412d425780d2095a12ac06904a909660348258855b025c15642af812e0aba158c097056145f604b917c8567025c159415780ce055a0aec06702b9057e033815e8157024c05540ad812602b20adc06702b505660338158836302540d841af812a06ba8b6c06922d94bd61769258a4db49b4037520780ce061490340778bb601da979c60500651f3e43f87cea48b038492252f181da02a604980a8a02f019c0c581568e6b1c6c39a4fb99f7206e40db8f8a9f733ee40dd90168fab0c9c8fa47bf8faa1efa977c5e103e10fc603583f0a4e709a4939528f8b8a171c944c4b50af91ff641f87fca4e7038494751f585aa01840e792890f6a47d23dcd2730f714bb61959204a5d70b540e7836723ea0df43dac7b511121fe240dc801103546ae02491aaa5d312442214799912a1e62973c08b01b60aec02080a2a5cb00bc1ea52e3812a4b4a970c47524994b7e0fe8226a5bb0fb428c5255a4aa0aa296dc18103c94b0603092c08f0703a48f940bf8f0602fa96cc55d0bd94b5e07e846501a54b4e07e879188ce034a3c0c49b0bd91df602e80bf00ba)) (q (ReplayFast.packedGroup 6 0x28044a2947f12a6245ca5a9093019202640498097005202544ee80a11f320a7c52f93351f8e28b40d294b31f2e096c19485ff1f4a1a1c35983869f8f294c4ee80c9012600ac00c8963213e27e41ea838714ce0ec41b88fd69f33424c0648093012e02547d08f99034a0ca45168fc7213e0e1a500d47f1402291ca4189630b0228b2a41d47f1402291c8edc58913f13ff604c80931f5b12442234a1b8e3e476a500cffd1402470c47e4a0194363ff487b894521263eb48e180cb012a28042e094829437286c7d6d2891f59286e7fe87370e361c5c5008a050b32286a87bc0c9005246fc12d4ffd89be251484980cb019200a404a8ffd0b821cdc38c871704b60e1c51990a714960dc4a3c81a51235292e83e832b21ed28ce5258a1f0b3628ca525c5970b42292a7dac02700323ed409b812f0ab21cf282ec14320ba05f477f5483834a429e82a832b214d3ff626f8fad8e6e265e0658099012a1bd438b85c70afd262e17782c2928b25144cd898b132e258c4d9c589131d262e2c0899a928b51fc4d789451ffa151447789451316264e38b87358ab61ce22a2c5450e69262e4d981a50aca032c0498095132617242d08fad014252d44c54ffd91de032c04c80270032025c04a899712c64e2c84f857b0afa1bd437c87390abe51c409886851ff951fea3f88ef290616444c7548392c6161c4cb547fa90a258ca3f8587290552e60f6819aa90f07b40985485a90e5214a3f94b9296a164c4e754b98b2251faa5bc48f0bd952d604c8093294952ce7cb832b1f3d521e2c69486a9630c2c37454af8de61a12a56c6890e8952ae042854b07da1032a54c30b0d421b8aa53c085033d52962478446a0a3164c2c389d29f6b3ecc7da836720a1528e42687e2a9431c9496e549f8a7a275aa4ec83f0f09526e10c8f9ca93340340dc8f7ca0a3024c04a90511f69525ea4b8213043224baa4bc91f042a25c2a4ac0990126524e24a8446a91317cc3074ffd9f660a7c7fe5481853e3eca84fc099012a16cc2bd4ffd8192026404a8a270af616cc1c394891f693ece04b8ffd1f6606e40dd90109f673ff404980971f0206dc7d94fa38126025c04a81a50142427c7d182b51f41258e04c809529012316a498963116e049446249638242047c4b15493915a23ac09188f8a91b3fa47bb81b91fd5427e0498097012a3e7484e82b7213d5206257857ca0a352041978fe920a207047cb548b8b0e28b2a40c093012a42447fd81c11f3d424e013815f02ae5204a4590930b0e5232a48c29f06da19c4a47c8670fe552362a68916a917009c944815ea12715345164ffd8126025c04a8fa1212607047fe5489934a0dc4530547994660dc44cb53ab88ae4eaa9b2c54728f9425604c8095096a16ec2bf4fff8132025c9b249398cb6195c49c4fb5812602547da8ffea02707b4a3e4fb5a8f2404c0dd8fb49fff3ffc84a5487a8fe23baa42c34f12d95206013815f251252044cb9483869e25a2a40d4810b0e23baa40c58728ff0d3c475528981320254944547d8b6e179aa3dc34f12b9153638d854d0e713ffe7ff81c11f4951e60db81b91f093eee0dd8fbaa8ef0b8c1028254a8eb0a1c935420d85ba07f414382548417082c10686fea8e7023c1638784a58b115c1cc83e1258a106aa38c5e10b8d51be07e84a2a8db116c1cc862b07c151ae31583dea8d304e4218546781221164435546585aa075c91d54638ba216aaa30c70b0e89517e07c80d2a8b30b6c8d74f4da8b23d3413690eea8bb03cca2dc049241d5166140826704fe3cea44dc89b1115513e033944ea8af17cc3085455887210d47c354538db251463b38892a7374e6c1ec41719f1e05c47bb544f80d61452a26c4730ea1512e07d80ed1f194e9e22893a707bd491e33592468ef70adc051877b24d1512631d825aa88f038c227880aa88b19ac34d5443812e0b9406954418206041c7bc480b80be202aa1fc057006550f630087270dfd50ee16382fb0f7e49a2a1cc2c703ee0ad4153543788be188c1ed54358222057a912c1c7244a052aa19c55d0bcd50c6a189433188619646ad54338cba195c61d54319ada310432d8d58a85f158439e542d8be2183aa15c62f10a2211aa14c71d0e6d04e625a8578826704e400d8132a84f1a343a254258786185aa11c3c109b9508637c8616a83f12bc8eb541d895e1352a0dc60d2833212c43254178de61862a0ac4af09ad504e247941183da17b2a07c425271550361e084daa817153c26b5409895e136aa03c4af079a136aa02c2910bf20bac36554038e521472a00c72906854ffe18586e2a7af0f1c25684d894770f1c26e49ed810a06824ebc4ad09ad242e4eb89ed0b22242a511c30b2609275e485858d14764f5c51184af13ae4ff62a784d493af242c2c983c113ad4fee1e6861ca7f31ca40a98342a7ef16542bc53f58bf219fa9f9c4250aed4fc60428410a7df1ca40a9854b0a2d4fb639481530a82145a9f5c5f927d30f1c30b53e78bfa00ca9f2c805103d4f8e1d7860ca7c317f42fd8032a7bf12bc2bb53dda37a1b9a9edc4a10bd14f6635880d2a7af161c48553d585da1b129e9c3af08854f462a793cf878e13529e6c4772797153c2f253c9822e06ba9e3c3f309a94f1617291aea78717e430c53c1862e0db29dfc84510c94ef62f98674a7770b941c353b98e421d629dbc061101e) (q (ReplayFast.packedGroup 6 0x46e2a8dc2d5064e486a1d9c0430c160ecaa8cc46d0ae61712a8bd5172a322dbc10b8b7aaa33084c10a8b8eaa2f2d645b3821916b55456321863f067a1c940af46c383fa096a360c6c101a21b0aa15c5f1285a1a3ca1551878daa461a028c0510151544e774816f1fe5544629285290a563932a65c62b2995097e0fa825eaa1f177c2b285c0aa1b15cc8ef550b838e03944055509a4d21f14a395507838206dc7d5550583aa13c40a35503807e06ec0945501804206baa7fc61729fb1be426d54fb8c4e09ac16480e5276e0f840068013299d53e603580690e4a1912a7bd4510dad53d6197887e908321043cb54f38d1e18b2a78c1f92505336e1678cda84bf097ca6754ef82da071c0f254ed85723cf2a72c5f70c31538e37c86f30a31425e40a87b28c8f0b5495a46438c8e1bcc3214fb7838e3dda7d3cfa7212e06ec7db4fa7838206dc7d353a98f1a05128a6c7030e85450e212867ea2231c84a7150fd8432184a421c013000a4ea22eed4e50aaa4534a7285dd0e5a50a439b87190e2e450ca7694ef222222f487e8842a223158445c50fd81c64444366847700d2009400b845121fa53c48878285252a1dcc3ba885d104e199c23f860908660f52a78d11100ce189c845826d06561ba41858920a1fb44f431390fca9df158446a54ed88ee01ac03283af0815210e034806510863ce2a75c03d250253a61d988050ed9482e2b081349de3019c0328ef0827b04fc09e920aa75b4eb4052514da9ca50a42aa80670e6e1c648a194e7229a210ca74862702de422aa74c9eb0b1228e2421c06700ca3bfc7b8832b1085539e035806700ca3d740b79082a9cb177423b806b00ca103a9cec3952739537e067806b00ce171ca6f85c4a9c701ac03384ad0a31450e067871b22855386035806700ca3dac77f84e91eb94e5e32293970c8d17762ee873ca9bf12d428c51438e2e171a778cfeb1de205dc883c16b1dbd3bc60338feb00ca3b8e77881671dc53fae0be817902de3faa82ec23f0f260532421c627133d177682e88430aaa536c06785490b8e453428f806b285246fc2ee910722861b7ca6f80cd070e0e42a6fc16129bb030c0f845dd819e171c03380650bb9417642194db019e15242e385550a3e019c0329111285246fc2eec99f147227ac504905d094e07642ee514d80d2019c0328f3902de41b2888c0cf019a01ac03486210d92450c88791010c4644428a1d143229a18948a751438c4e18ac8b5510780d601a48b091430c4e441a421c561108522f6035806900ce420c19591009087536c06780cd11c650a445c87370e36171c1c3806900ce292c1b888bc8bbb17744218714a9b71c5c39b54d980d601a4a6bc5f70c89210e4158842a9ab01a40338381067d08760fa8809101e1eb48fe885d043a08ec1a78662a54f1dc440692a707b1534e33d867d0c7d53461338300a99f0b2494152ed82de4bb23adc75b047153360fa94cb85ae08e2a64c47d25234a4441052bd85d24af2a63c0c7018a1d3c36554c5873e10aa3bdc7230ea51de68ea825283530d9c15b87790352000c007877a8ef31e7c3ce87c50ef20a9400280a2a9870a0418054c18ada06b2951c1d705b24a8a3bdc2c70ef552fe0e68107029952f602f81d50f0952ee1d686fe830b06140ac549d8ae6146a439c2cf047d1f1e02a83d509a6103a17cc1150a12057a179c1d302990a9e048866b03f20a9c941823910e61eec17b88010d310a9e17982a70f8e487c400877f05f21a62179c2f505e6527434c54b38a861794a279176a95f07bc24b85e8a90b0e049b6548388de19dc1d6842ca8ff15c428b53c78b6e14f42f284ad278e144aa3dd47b0b06161c5f0547b9c7e16445fc54798b663f5a9bcc1a3082615ea9a7c4130cdd4c460338159004e034a972c06904aa00a40695197954e028453750fb95be193456e50f78d5243ae38f8750a1531c1439950a7895a429639486fea10310349888410a0e717cc3064fd78e460e043aa4fb58cde47e43a14fa58e061cca7ccc425089129862fb861694671ca42894a0d8d1617d43374a0187720f2c01949fd80364b924e6c5532829270602880ae9373026404b934e932f296c329893c9263197432889309313156439c4945a6f201ca343c687128a2724a3d8988929b021414c49458d0e43dc4a2894d0e6e262484980c90e361c5c4cb919713720e1c51983291495253687b86871312424c06580c9129a1ce438c87171f8e27041c389cd13861b2c34988e6929f20ac27a494d8aaa1a1c4a290930ac226dc47980c10126009c00c8095117e07c4098812129192516479873d0aa216444db48e7a1020c9c8384687928a280434390f713fa239c39c8fc7129a253a473c8e70aa225562c88948929b19a484980cb01921c6438b894d0d960e1c4aa869306e2420419590fa93fb43dc84980c9012e27f47eb8911053e156c39c8717070e246c1b88f9893fb43dc2a290930196032404a89fd0aca06942ad87390e2e3f1c1c385c9214e3e9414f8a0d0b4229827d2c097012a429419390a893fb424c4fe8fa5053e3ed47ebc7351f8f026404b94ae9f6b289c4b189f18b2227c24fec3711f8e3ed484f859113f93f1e4b18551231651e27dac36f21ee51e438b8fb50e7217843aa4fa5a1ee424c06480971f320e1c38b909f0e7215442c889e29f3343ac19590728d0f) (ReplayFast.packedGroup 6 0x5a2e1778390ad13197432a8d60ad0f1a348ba56858b16160468554478122511ab41c58b0b022bd2adfd5bf08915a06110861aab17026cac5567f869a237ab3ec39f085959ee346914caccb0d3cb325555895a5552b3cc35b156959de1ad8ae6aceb155c26e56738e4e09242fb8640a4c71c9c93156718b424532b37c68f0ca21b5ab36c3c714c159ae1ad8ad8acd3166c29391749b670d3c6d95667a336088ab32c35b15b5598e3d8840a9c7b16242c08e3c90a317c4ab08847109a45cc42888932b3e53cc27295aaacc3155439e565facbe16142c08e12acbf3a2c2c58e0a8ddf1bbc191565d8e4e180c37f565b8b42166473a5659acae3a2c2c38c06acaf16042c68bfaacab34342c28d3aa83717ccaf4864d2835594eb298b8d0b0e34eab29c5810b1a2e2ab28c34f2c9f0d6c56e564d869e0d64628564ba2f61cca308c7e110960c8cb1e8610ac930d346c44ba7869e2e9ab23c34f2c8b0d6c53756438bfa087c30c56418b163002b1fc7250dfd58f61d7811d09b558ee6a8858d172d58e6b1c8bd10b16301ab1cc5930b1a384a706ce0d0b1616345e44e0d9c1a164c5ff5637ac6e38542c98c08ac6f162c2c68bd29c3b3a842c58e1cac6b0c9c43288550c5d58ceb198d0d0b262e32b19c58b0b1a2e12b18cd0f0b262e3ab17c4af00ae58b602984daac571a4caf491f928c158a666485811995589eb1385810b0e2f62b13ce390b1a2f5ab12c66f23f24532abed5e90c9a55f2b11d5e923f2586ab0ec5912c3958862c1858f1a15587e1aa8ac49d0f160c2c48e86ac3b160c2c48bf2ac371a4c3858742ac3330ec1a98ce8ac2f021420756158b06163c2c48e04ac27160c2c48e8caba349bcae8561189e23e42b07c49b271d583642e880eac17166c3a1560981422e5ab03c58917454f9e30f861907a24f9a937d26f0dd149de93b86e8ac0b091419f56038e4e0d12b00c4b5146557fe18586e6abfb12542f455fb892a1792afcc4950dc157de186830501a557d639283ed0a2555ae24886e0814f029cab555f38e2e1d42af8c04f015d57be0f685e6a9770eaca5d55ed84663f12af5d4e50c861b94a93888eabd317d4349866eabcf126c37055e588de034aaf1d5e32bca2f042c58bd8abcb16342c98df0abc7163c2c48591178d57865f185931bf5577e23185e4abbb45ec7d2500ba016407c0dc8f94abb7280430b55d9869e2e6aaebc7250c7d57561d2846b0859574e203804b081d574623786ca9fbf148c5f44e718a4639c27eacfdf1faa1b547f355cf8882118c26a84b1095e10c2ae6c7210dfd572e0638430ab9328349df95aaab8f0d645ae55c5869e0d6462b55c3959e0d5467955c186aa33b2adfc43108c6112aadec34f1b6d56ee1ae8aceab7312dc01955b782a6553aadac3ad086156ce24785e4ab63098431755af8e3e1922ad6c727068156ae32890a8ab531be43798512ab4f0f0c53055a58d1e19448f255a38cae1b62ad0c8790dad567e385868f0e85397672e868f1ca9567634686931d49566e34686931cad566634686931ac1565e25c86feab2b0d4c673540389720554a0152a981d24aa2a98c3ed2a6154eea9d819e953b0d6c1ac8a9cab270d7461f55918d16396aac7c8650ce956367d287330e0e34e2ac5c4770895562609d84f4ab0f1a348f2558590ce228c3a2558389220f0c20555818d1e5182912c05f244955fe3139174aafb4efc854557b86a62adaabcc34f06b60d6454655778336100c0cb557583b20e42ab9c34f174955c61fc8642aadf1c5c3aa4845908a1ccaab6c527160955ae24983c50895532607194c883530b2c0d45255839e495203bc0e300ed55a60719524a4db05f4936542b8c9650aaa79c70b29e54a9e07192a6a9a30b2ca6852ed84da4bb2a61c2cb29854c5e0749316a8cb0184a32556788ce171aa31c45328c54e9e07193a6a74707549d1437d85a20df29cac45f272949ce16492728ec3038c3b0523581c248d2a81c1052a0553060e894c0a8d7117ca35556585be517a809c54720254e460e99390854b0b44152522181ce488244ec0e51139558e22d8898912f115c44b489583ae2252444c2d31111221e0318886a4d70a24935551d889e54729e3c721278d5586325942ca8930baca24517d85c645f2217c42f085a12bc1cf84daa34706348d1555f8c561d6aaaec4752ab70b9c069555984320b02aabc54f0bd9555629f84d4aaa7153ca0e555187021deaaa7c54b0a29553616e825880e301c4000800d2735552e0fe8256aa9321ac00683d89087210c11d55478e4e0d14aa2c6fb0c89550e1778296aa830cac4cf52fd865605bc136810300724bf40a280b9016208f4900806ea5fb00e41368795233e47f43b8823d01664bf2a9fc6fd068949ae024926a911f0a1c447553d872a0f72a9dc15d268e0682a9cc0f1015954de23782e70cf61b123adc8430eb554d60fa8261046d54ce23a874f0b8921ce0fc8872aa631c8425a85bb0a2554be2dd8138aa5b014c09b509b8b06426aa83c3b128ad426e2c8858f17893eeea838fbb213554ae38887070e1a3b0aa94cb070b0e29d20bdc17b1dbd549e39385f70c7d477628291dcaa4b176c2405523817a02ec11b8793029503ae0fa82d5046d01160758044aa4312bc2bc551f8c0600ca8bac70322ea1d0a573cae7159e0d3c5ab551d872e10d420b51b9840a)))) (q (q (ReplayFast.packedGroup 6 0x4872075c32701d536a616587850fb6530a6d0c62b253e532a4d2c169254e467c440801100064e6a4d1c049238d264e1f6854b081d1456bca85151326555c6cb4993af2a1454bc485831b5114564d2848b1326145496b4993893649746e18da108ee4b6434489931b8a14ac4d18dbb0ca253dcad549a38d7e26944d19176af3f5e343aa57938a9e179a28ac49d09364db42a185b7268a0bb428a83ed0d89497692e95f30bbe462a92ecdc524ba4b629b2c71f0d7e1d4a96cd2d915c25e544d289a326ca157424e848b2f3e0e44bc98ba8af3f5e3407b953aadcf5b9c50d579d8c2e590c50052d995c25e5496c579781f64962bcad7972f2a0e2c3aa5795af2a1784bcb8738af3707bcbc657998aa6135abcbc7172f2b37140f6925ea7b31abc9ec5793934a268c2c385910b2636a46cb8d85095e16cc2bb8757083e4dfabc8c41f0aed5e3e170945eaf1b0e0c069578b8aa657babc4c5b30bd149de93b86e0af0f02140a9854b03395a0618e831b0e4e53642fb96ef14025a04b9d489b91363e92bc2d78506b60d746195785957a0d645485783812602642245781812a02642be577f82aa538abbed73b2b2d5dee0a78344aef30c1435686e4aeef1bd437b811aad0b0f44b535655ad0a5952bbac5fb077e185abb9cfd10af95dc62c1858f13a506a606d81a8acb71bec3798342ab7718e437f552b8e4e191288ac4af0966477a745c055026939aeb2d8e6b1d15437e2fe8618896f1ca425b4e7daa5639f23c4c22303fa473a15ec29f057904e62d7813882531e2409450d9877e12c426d4e138d421a026fdce131c9a162c6fd4e138b12163c7094e15ae6e393c2c78e149fa30264add4fcb9f9644547e882b921bd3f2e86c82b505763f2a86ccfbf056e4362bb7c59502715db62fa829f0ce9429625a90a4aed74a3c2bd576985b60b84340576785b60ab2bb2c29f06d15d8e344836f23c95cf62fc86192e7a015c30b42b383fe0acab61c6fb04025b0abb0c3512a270d5c6784179aa2605e40b38efcaebf067c0a98386aebb04440ab53b3805a4ecaaddc39f00652a8e55195ba8fff20043ff575b828e00244354aa386b20d6c551575985ca0abababc3ab08555d560fe975382b20d12ba8c6f90c395d3e37c857cae9b054c8e794012e970ba412a56a1ad4215f2ba4c2ed0d950d1e1a3833eae8f5ac42be4eb38e4e5cec37f4e439c863acaba2c3452e87045437f5741ae760d02b9fcd03053e35a2acbc7292b2d5cf62fc868524e21862b9dc31b063a00cab9cc2eb04a90a9e16b82a69cd7166c73557378b12162c6fe5735949228c42cb8a16ae671ca425c831d0dfd5cc60a9833e946728cc394972f8dfa0d02b6cd6d9164e168458c4f4d9662165c592407180c601c2797cf4d050a0a041378f2eae5b043408786fea75f358c3298d6c99e70c741a04c4599e60d4c622525583f2495273ec7051cf92c5e9d785230a622c5ab95c4bb08595ca61ea840c963f5ca42918531163d4ebe583852b1c51107622393af083a4662b94ce310a562c3ab93c34b2e4b0d345505723904e11fab90c1570a315c7e32686571ac15c7637a84d4ae371bd48eb571984560a42b8bc4130ce95c5610c821718555c4e2f9866eae231c9c32054538d1a514c7d2570f8aba1e02a5bc543296d568642495a0adab5b5416147358e321cd2b86c0c70b91157e2af8738a3ff47fcab0570b891e4b62b84c497090e034ab83cb330a5639b2b81c5272e05593eb83964f19d15c1e1a7961eae0b369c1a78d3cae0714cc58d5701869e0d6c56a56ff8daa490ab7ec7250dfe547e300951ea5d30f0497456fb8c06090c32256f98a4639dab7bc3bb09b55bd641784f48f57209c3d555bbab763112b6fc2152dbd5bce1aa8acaade304ec19f478385961e0a663c5270a5a331a4a7c94f11155bbe39382490c020f9c3224dcb869e372a62dcc45069e316ab76c3ed080d473e39491ceadd70d3c6a756e9810a1032b73c6a921ee1b8c9a986e0adcb16fc3a85509858e5422b71c0e90da60b3492156e18c9a196c64456df8cb645eab09c34f1a3d45ee399917b29115676298852316313aceb098e4e9d5356747548eb29c8716242c08e42adbb17c444156db8b1258a2b6cc5990b362c5aac2d5852daf17cc33847638d261d8ab6ac7d1109d38fe2c485811c7d5b4e10a8a8a99af17d466b56d18ac2462ab67c46f297610c2957c485255d5b360359306ad9700c425f56c9874e0fc2b63c5170a3211c42e256c585d61de2b61c61700ae088ab60c0c70b8d478620991e0ad7f0bd436c44b7896e1bfa9e9c41327a55af62cd959ead77217433156b98796186ab5bc58f1c213aa63458ea8ad6b0f0c22156b38b16162468356b188da10b2b57d66f28a256aab56c89310ae18baaebc5f72bad5aae357848d0dc138e63928e38ad5317dc30d55d787da575ab0ac7271c730fb43224df1ac2a37c42c585811bdd37c66f885851c715a9e110861ead4b0d3c6245207869e313a8c1d207230512a674584a91c995a8e233841f08855a8623685c6ad3f0d3c45c569d80ce01940ce569b869e26626e0c7030e121c146e056998bea1a2c33856978e121c1c6714d2d9a5a351c2cb8d389a5b166c2cc8d2cad235a44565569586de0e42b49cac706aa33aab48c35519dd5a3eb478ac30a5634bab47c5330a4e2afab46c35319dd) (q (ReplayFast.packedGroup 6 0xd641a789211332269a196c5a30b4a1bd44b2832d0b2a165c4b3835faa0215e2196c35f0e46255c38b85a30b4a01ac0348067065a13d488089f720cd13d62d185a50e2e0d7c196872312ae259429384f500d2019c25384ed12c224b483544f58b46292c2d289650e021c5c2d1852706be1c7c4b9872312ae1d74445882b0e2a22d427a832d00d2155c886874d065243d23aed5ab06a618a64bd899912390cb639189570e3e25cc4b285270e02019c45e862b0c4e1ccc445832d065642343a5832720f90cb638f89730c521c8c4ab870111ce13b4196875c91cf1d343a4871f12e618ac391895700d2019c47348bd8e46255c0358067117a1d34195832720f50d7e2d185a512ca033c2e389870b3629241af94e711690d7e0b0806900d644040328f5d00ce420c011832b04da255c1af833f23764472524c5a30b4a25944c3859b019e171c38b852700d2019c0328a49221a3ce4779906c93cb0dbc4f2833f12ad3bce779816f11693bce2ab8a4b8b122582524c70100ce28f44b9872712ae233425384ed12c24214496c557125928f6315957e919b27948e6832b2de91c5e2d285a3119a26044b285dd0e2e166c4c349f78e9a0ca487941df81be077a466c5a3147a23342c489f6919b16942d18021002e177438b88cd0ac204d45218a1da9ba3bc22ccc5a32e6a166c2cc89fe919b1c5c38e8a1d00ce01940108017069a2334521c8e30b36231a51fc0cf018601ac03291d70946103a51ec5a50dea28f438b8723135a0d3446f855723ae58e251ec6f50b46033c03480670b8e28f42ee8a65142628fc4d6833f06de49844e3889f062e1fc41b581a30af216045154a3f80d2019c032832506960d344f2893b11be292c2ab8ef32a7528f6b308a3994ca166c5094a358b36539c2cd806b00d2019c03288bd21063d7488089ad04da0cfc1b1836f0fce49844e3878d2422227c90992c90fe24f0250ec9910b3626c24f2c06900ce0ca4193906c8b4b168c38d85a512df163448a45a58b4a1c84392872912de168c1a788ed8b1a23b24b7c0cf12ae261c4b989e50a82513c2ca85c5283a0ebc0348067078e25bc2f8864d0c1a211c8b991c514070ca4193906e93cb255c496c3551169169638d85a300ce019401080170b4a24b44c089610a5a279445a813502f12796033896b80ca008400b88cc925b1694496896b13c9267e1a7899e93cb1ca403380650042005c466969e92d70d6c496c5a50e521c6c4d690592d3a59fa2d2c7290e3616944c089ad069a152c46f45a58e5216944ab83550a9622d22d2c729069e0d6c2a588b88b4753dc52185a3140625ac2d287292d351696a7b8a430b4a25ac37e806900ce0d14b4d48cd826e06722d2c96b29ee290c4968a3f0b4a28e42d18a0300d6019c28c851d0a3e23342ca95ab13ca222c8b9959f149228d42c18a1c946b1c840358067096a28d2466c5a3140653dc521854106b6233251ac5bb0a3924b6a61892d133301a403289988b4b530c496806900ca169451f899986160a5a2d2d4f71486168c5018725298624b4035806900ce0194a7c94d9052a17fca7188a9146a084451e851f1332195c384917a8b4725ac2d18a3900d601a47f685a51331168e4b585a313323fb6a7b834f148526f62ab9316915301a403386fb0de60d122d1c06900ce0cfc1b78065298624b414b85a309be53dc52180cf29aa0c2c52485c7147e188406780cd00d61b3434795a50d92139c274914e900b0c5c3ae464980d601a42d2c0672a8d168ea7b8a4320ca2014a7b8a43298624b4034806700ca005c01185a312d60d3c4cc833f07020dbc52489bd062e1694313829514721c9ca6c822a8b4b3fb428f880529ee290c383806b00d21ccc44d91e5111613ac344862b0eba28e42f786488b4753dc52185a3069e25aa2d1c06b00ce019477c8161100a137c45480cf00d2016c4cc833f20b6065c7f88381071a29242e390772106038416492450b4616948f7505b80d2019c4cc833f02c23fb4035819320b601ac03380651df2037c4cc880509be530c45480cf00b60e0452485c72106072c2d181e50f4a1e84925924f10d64a2c96482c920c241d4a2c90769fdb53dc5218fed20cb587446650598042005c09b4fed80ce01940cf94f7148625acb4d94c3125a01a40338065067e3bce1c68296900b137ca7b8a43019e01ac034806720ce201483584e520da171c4b5834f273520160348067100a3fb4b1381610aae064c4f290592986019c03280691de6037c94a8775104e01ac833892d20de0a5c832906908a2163c23e5065a986019c03280691de64a543b5880700d6419ca7b8a43019e0ffc8328395286e41c436f8a3f28de195c21994ea900b01a4033962702c201ac83380651de653dc52194c3125a033c08e8039033a155c03a89e50ed61db4403880520de0a5ca6483ff20ca0e54a1b90710dbe28fca37865726515326034806700ca3bcc01c806b20ce530c83484510b1e5322b13c8cd29ee290cb0ec35b12d553dea7b942f119953de4b5834d28522662a61c96b06b20d2c1ab8a4313322334a15c56123914e6ea6a89988c931c9c3245317878e507296cc47708154a9e173820b055d4a7e31d9738a4e71c2ca15525d859a4c5a1bec1cf06f9487619592729b875874b134185821206122afc71d0abd04f602f813c843b09ec10e4dbb80be) (ReplayFast.packedGroup 6 0x1bec8e78be90de60d041b78345029e17bc37c89050b46195c2718c012cba50f401980790529138e38195812b4a227c450888310aa138ca79478396ca13842b38c07171a0d3c5d185ef17fe1c0c4818901045e0924600864d0b4e3014939868f043218bc42b8855114621ecacf95812cde1b643b2c45303ae1e0a2d3c9050b46169a378cc050b4f0c2c37486e305220a6423482eb01ee034a2b3cb6509c2301c381873f120a168c21b8c050b4e505cb2186190c3e17bc37d85f70bf217ec60086c1171a1944874834f06422e8c8278055006604241a28343045e0dbc317946110ae228a270c4e117fe505c39b44e18ace13846024567a37e3004325868f0ace0bbc36c8b7910f22124ab0862d84322e322b3d1bf180217c4385862d1146567cac0859506de2ee45bc8b8d06e20c5c10c8ba30de249cc38e84a50ace08bc6798bf3035e15e2316c68f0c9617c438588570c5e08bc14844e18616138437445a78d1a4f0c601456b8ca2300453095a7078e2f1c2c78bd889c31cf42028298886f0c2ca7286e90dc61864234940487370cfc1c8918f052d0bc6ac0923f2ac107ee2fa868d0e060d4c3b288fb284e59ec0eb82f10db221e443d886310aa2834338862d05a213940fd829f06ee0e6c3fc41fb85a2075c0fd88830ad6139422c85cd0b4e20e41cdd2390c510bc6381868d0bea1d94a13967b03ae23ec1a982f505e2099c317885310aa218c43d8a0d0ce259bc22c85d103f64ec4270839b0ad6169c41b8815086e105a0fdc36503f64a5c93448fb8bea1a3438194530e66099cb5648f5987a23c61a78c5291db03a422991f291d3015c7e848e7812a03ec91348cd81d24b523c8c05d25251d7614481fd04a50ece21a83b28e730cac9ba471788ba4d2a38ac0f700ca1e42324c09705c6034a314c45707320f622eec1112a1916960ea93268b3317e4340432d8d461b8a189c5a3065a0c4c4b7452984560a5227ac38d032d13b60348065052d0c4e02d83130b460d3ca6a88ec865b08d4b68805a86270cb44b0831312ae08d402d806b00ce01942ab918b033a26041a9891d133210342688a3e865b16242d14313a9aa016a11ac05b046a0c4ca6a89568627016c11a88b506aa536c4c04235a9aa27dc11a834d29b6237a11ad4db1359033e1158292819b038403940ab8ee24a0202dc32d0626033406785c7004a168c02d89870b3608d44c3858912c2147c05588a9125a255a11ac06900ce2792055c59b00d601a444d864512e6569432a862880b70d6c2d1805b134e238a02dc35b069e0d6405589f70aae016a055c51f00d601a4033833f11520dbc2c4864509da02ac2ab8235115d13b628f95a511aa155c4f5432d8626033428f8a1712ca0d641a789271322266438a8a0f06de56943248a08862703341898a13065a008400b855524150c4e189832d865a058450e4313865a058406685a30042005c09a83130aaa28e2189c32d023a00942d185dd13020c4c1afc34d13590c4e4c08a6500d2019c032833f068a0dbc1899261113e1f7c191835704220a5449d432d865a168c4b7856101990cb627a85a2819b033c2e380250b46019c03280cd033a0cb41af84ed09eb237c52185dc89db14a40bc435f8e72284a196c06700ca067419688c70a6605e2196c06700ca067403580690a4e05e44718a4329c2452488690851fea28f497e40cda0b2033450b80250b460cb4293852914ca2624471432da0b2033450b80cf0b8e00942d1806900ce0cb4a70910d210a13b419588e313620d14a8089190dfa239c4e590b7034a28c2196c32d0b3103360108017026e0cb406689ff0b0e23ea066c32d0b32177406785c70b4600841af80cd145624548ef8a350b4a13a427a90b68b4b019c82a84f5834a271a276c52902de4212066c70d0b46149c034910d00ce4214035914909da233451e80cd0042005c011812f23be058485b92130f2a47f443982ad22450d7e2ee85a31302149c47489670042477c85b81a512b50cb625780cf0b8e0d7a012c717065a13d401288f5004a2424196871706b601a403389f70e4e23541ac833f115e0dbcad282359332236a012c90911e2169427a875d065a168c38b8025046a0d3c02d4235804a168c393871506de25ec1ac8589015727ac49295a5133227ca02dc589131900960b080cf0b8e1bd4061806b00d2019c032805b004a008400b855723ae44348428f6b229210ac05591df22a63f8485b80910732115c01b80d7039a4a043b588070f1a21ac1ed82352425242647885a30e2e1694293858113fd23d61ad88e291e3540406785a509ea171c472c6f50af11c560348067067d13d619687170b4a168c0678715132a1704a80871f0e4613d444688630dea23d42be8413084a16344788909121e5db447248f58b1a162c47a49958e2e168c1968a490e460d3c2c089948e2b1c8c2d185270e291d7619685a30e2e16942ca875d0e4627ec2cb834f132a292637a835e93f71c8c38a49f7869e0d6c45c499f862e0daa27ac4f5133d1d762d2875d0b4a16642ca832d0e2e1bd42d1859b06b6290c47389a78aae25ee2d1858913f5239e033806511cd1d762cc8595065a1c5c37a85a300ce019450b834f13220d641ad892714861d74473c19d117b4e1c2bc475d80d2019c19f836f0b4a1c9c50487170a3e56944cc8a0e8e2b0d3c4c844f5ab56))) (q (ReplayFast.packedGroup 6 0x3bf2105c02d2375079e016812e83c7172c26680d903ce1e9492580a303b204a426985ed12320f1c1f9935b033e13042e581e70f4a20cc0f181d90f0229f454186570e7a2a120f1cf011eda14ec7af4177ae5a04ba051c1d90252134c2f385ed09a2015426680d91232172c033810902ee079c3d287a32472492c419877701460264220917f073e3f444c885af0c0e4d1cb9d86ff06760e44bb492d28147134405180a5a70e15f2051c4d30bda179c084806708ee134402a811d0b96028c1c882ef025e078c105868905c24b4c47f88eb11e6244c18b86db10f21f7c19185850149082e1c8806708ce082c26f850f02a6424c4ad92d300660c0c8cd84c1078e4d6c29b95171e4d082ea9d877b0b91078e0338467237a1b7c343877b02a61722051c4d30bda179c08483f300ce119c2688055071204bc4e389cb03c6082c1bf82ed05d24d1c4ad84df0066466c9ad80a30d2a3c92051c04125ce53b405146959e3a3caca368f228417179c03385ed08ce034c105947d2ebd082ea9d83812e19078e060868702a625ca0bbc18103b217b42f3810902c205642d7917f28fa137c0ab872907e6036404581b502fa07642f685e708ce172c7ad8f6500c60e6422b8f11038a05dc0f186690f4a1e8491c886b07c20b1431086950d963dba0bbc5cb038a078c3d0886b058a05dc7a281df84160ab20bbd359059e3d4495e8f368253077c0bb812882eb3d742b68f568253036448c84cd03be13042e5812902ea07644d381e70f4a1e2ca81854f0bda179c4d689eb1ddd05d62e580d903be13340ba81e70f4a492c9ad41df83b2555c48c84cd03b2269c4f980372f2627ec0ec85df13d626b47f98fe902fe07140ef49fb838e05a40ef49f3a93e0764bc985df13d627cc1f98ee693e73ba476f816d09d229da4f5d49f0bbe135c259815885f70adc16382fa9397082c8dd49c78676143ca9d49b1a50e0bea4d6c5e70362135a4c6c27500dd14ee2748536899b26340ec84cd09a6179c23380550372036448c85cb09824e1c4d8849d07e614ec4d689eb29de1e94925883326b614dc2748f0c8a774e1c4d881b901b213044e389f30ee21f649ad8f130e6214ec41987a503ca02e40e48f0b07123c244e5828105f527ce26087a7106a079429d85370392137c9a389730e6242d24b9c38106fe25cc9b049eb936206e406c89ad1dde415c9ad8771106a1cc429d49b1837205840978109136226b24e3c1b9138d27961b7957493970adc15d8f07278a3c0a4e3c0d91e2200dc94087710ee61e9c3ed81e5017207248598389216209fc17d82b7057642b49e290a0936305fc0b68eee935b03647889053006e071c0b4935f03c91336a0581d901b224644d3949f038206e404d85cb099a12cc2f381b11dc2401c01b817f25021dc43d394ef02b252324d3c5530341266608a815e932b1054801499188c659f24c6c1d92aad0dae18c836a93130d3c565497b82ee25ea4c3c7db113925ee0ec8feb220d25ce06589630b9125be19b839092cf18542b34965859a47c492e496183ee0ad4a1d4129820604a23e0cf851eee3de47bf87c11f01256e018802f12b5058e1a78a6c8253071c0b181c1007e04a40f2495b863e0e8a496c08f058e0ad48f94927858e0c02052c041014924660ec8918924b10042f649198802100c2f64915a02e006c043490f840a0b8c129490982220562481c46b074a0fc2480c625299a1eec42f8660843b189c10e83da91f74edc1ed88ed801a004c9414857873e5ac2429c4610d3d2146212857c907316cc2bc459d8d2216743a148378212056a3c1c2eb04b11bc62d895df0aed18b60a9819e8b4f0d041a2829706fe0c249b0456b889e11fa2b3c0570455138624d93ca898f18041f78644875b1be42bc857d075a5ac21cdc46d085501e603c8b8c85e3092419f407980f22d941788c050736159c603439b861624142d1834f1746131c374839b0dc5131e1bf830b120a168c37486e308d2472a1cdc3912f2e09141cd42f197720c5c108890516ca168c2b38c07069e0d6c5d18a7b0b4e0bc45ff821f0442131c1b7856b045e0914143824922fa0e4460081e901a613845f493f90df60c74bce44e18ca21c0c27095ab22ea224c2d0885717e618bc2f785f51806109c342456b980e0d6c53d834f174624142d1833f029e00cc2fd979c898f1c0c3a2889f0fbe15ac19191e5098e047428f84e117b2275c5f442f18b4e1c0c108862d05e20dbc3a288a30ece568c042954285e3084431682f118021c9c32b86cd06821bec042829705de1bc2178c2f109c60dbcb988be88c5b08bc12492731801169e344868f0d1a300460182490e4e17fc3204567a8522e8c1a6942f14f5138e328885089c3147c48285a30a462f641e3916f09a901e65b284e1180e159c5ff80790b4e301432b84e305de18b45d18b8d06b629ec378cb79180a2ee437888790db21a243478c0104925c42378c317043221243ef90fd06460ebc08e84c92cea2f62316c4e10de2301a271c56717fe2d9427085a7180a18b414784e1171a301c1ad84e28c5b301c32b870312062d94480822f0f06092460085f10d1e49cc317885710aa228c43d959f2b0259bc36c81d7059618b44764783980e2e8c378c34f1719138e0428a7a80f3159c5ff8b6509c2301c48285a3171a0d3c1ad8ba314f61e0c5dc83170de2) (q (ReplayFast.packedGroup 6 0x36c06e8f631e951c667a2813d1dde05d40138719082a26840af8727066e54ac2ff873714bd26864d08eef81923bbc1c34eff8dfa15fc5164eef8132025439383372a561be42bf8737145926861cc84570c42032404a84df13420f8238cc1750732115c09e8f450c42032404a871907b6268640791fd070e0c9419b88731e0a15b479c47198732115c15142a18c4205d404c80951dde3bfc77d856d08ba0e6415082a38546105a150ceff01323bec04a8eef0ada0a844d08a2c8547027c40b42a18e32026477d80931d9a00ac00c843308763bdc8e983d4827b46fc781409fa4720f6a04ec1cd020e0e6422b84f10ada4e8c44392c5101220343cd8815233e53040d58417028e0a84151809d013e04f2781c98514a6006404b8029012a1a1c3938f55139224f411482171e423c0c1b38f1e9e8b1c7c7a28a1b29b6294c5318659127a1a1c7aac2490c8a3d3e37d83409e8b536c7a28381135d3d1619286869e1b041c9d18f469da7254452e829f1389268604c80950af51c7638f85ff1e8905d638e91bf012e3d0404c8f57012a26e452f866b1ec226840ba8a2d1da61d3c2bd4ed3812a3c3404b8ed31e8105d604a8f0d012e3d0404c81750e9e3b4e7a783671391282e04c8093213e28b420a94a513b9268604b8f4101323d5c3358f61019603245058ef926a11c764d0871d01263b4c04c8f5714a6192c5318ef914163ffc52f8f5d1eaa102c21d849113b93d7604c80931f5a00ac00c89dd07aa1054799c96314593be60158019093652542078ee90815282e53380cb01320254523928f012a3c3404c8f5d02ea166c5168a15096a15fa38ed4db0e6e032c06480291f8e1c74365825b1ec2189479949a194b61cf401385610a92235c0ac8a0b1df2050ca1489a0a1ff00c4017831ea1eb04ac0a8854103392ee61e694fd27f52ece87a8bb90b122eca87ac58d0b223762879c02f097643560d7857ca16b592c8394c0797c616246034e8d8b1a16245ed4bb79d1a378c2c68bb69d1b161c2c08bb897fb2ff42c68e8c8b9b17342eb91b2a167107c2d88576a163162c2c98bb8a15b025c04c9334a14f16ec98750a18b6217a24f6c54b13d9424e2ea81cb03c9423659d847916010ec61d88d28a10716548ba507d8a8616bc2f2507ba50e497283bc34f1b6941d62399360a0e30d6c592506f824a5c02836c46f0aed41ae9018148a0d35c7c6aa86511ab12a4e1ac8a9287630ec468b506799c20d4c619506586b25652830c5730b81416e0fa8263047541661ac8a98a0af01e46045055a59e01d2829c50d1205406e06e862908724eb280bc5bf26e5405623a863ea01f16d4a595007959a08645a1500197c6048c5cb4ffb8a5a14c459c4ff582ae00b412d4ff38d621b8a7f8c305048a0a5a7f6cf0b0dc13fa62988b1a9f3f127c37446ad8d5a5e5a7b2c6ad0dc53d7e24e8f5b83d617b27a6d6d91e9a2cf24b2c0e912c93cde18b836d853e0db2788c7832a9a1b8a59bc5ff0d661a0258cc57f0ae21472376c2152911131626294db16750eae1d5856f086113165619665098a3cdc59b44c5898a2ac22d1c3452e8a429c0ac44c59eb63c4459985f30b462ce432b8aed098a3e7c376870716323d7c4238f650c1d3d7e3f788611ebd13161d7851f098a2c24a0e8b27964e161c53d4f9f9e222ccc2d18b390cae45ec7b2c21915853d6e7888b330be6168c59c865720e6211c42687ef10c2224c7ad851f0e661bb43838b1915da3d7e14f836d0cea068c2b4952f164d3d6e7888b330b462ce432b9073108e21842f98aed053e19d42098a7b0b0e16445938b091ea312bc05284d69e8b1acc31f4f2b809a02ba2d1c5a311a25b9a788d4db16763cac7888a969e6f1accaa84f2b9586234479594db2cca2cea795c71f07020924793d68106813c961e684d49e475df40194f1186b22b0a785c4752f1d3c2623a846d273d3bf638f86b30c813bce25a97569dd3153c1ea4cfd995233f414f8d5e9dcf038414186d5124d26c6269827513613b861c0877b072207a49ec4edf895a3aee39481530a313ae638696f50e8d3ade253870d24c2166c29096f49cf712b49f64e13a93e14f46d0c05509a932461b8831906d1323e23a853698a717fc7094a658216043c2bc4a4b892a110a524c3271461290e04b82e72f2d28fe0e081b71f3d28f61c88a398bc6463a51ace7b1696149472c4a3185aa08f2515c23d246e54f250ec6f52e5d285e31388fa9427189c16a92a0941f117caaf4a0d8a3e1cc439e8c6a81af00f41cb843b29d2035c0394a098d821b1423a875493ff0b9c15749fb93f60a0413d826f21a927ee4fd826104e643ba4fdd0e104ce435a4f9c249052127ae2f280fb0bcd272e4e59103227e18ac8ac49cb939643fc31191049397189c312914092e725cc7c4495b92b63dfa4e3c6c726661b224dbc28b12dd26b64db812512b926367c790070372406a4b9d015037240024adcffb0372403a3c5cf871efe3e2422f81f5072a368234ac78b0d2a324c64d864b192d24666498c43043230aa3d1c213042a356a3c5c78b0f4632443288c8e8f47193432b8c948f17195432d865d1d6d1dde02496668d2b1a5475d86531d711a5632786591d8114ee529895304322612269c03b13191336141929483c700ec9404129923204a426980a3099a078a29bc2ed0d8d13360b5817d0302) (ReplayFast.packedGroup 6 0x274a4f1c5850b16287a4e3c019005208aa4dcc0e912c126861ad88d292730e3c9854929aee2278c2c289ce90d3193432b8a588e6b24e404447198182025404c81f10afa1bf437a802702720564343838b068504c61c0834281af258c01380190261022638c80d7011227742c58a46811321a44948735011124a604c809307821112455c09901260f0c22248698e3227e406b8589148d21060658099012a5daa39ac3f32f051c6604480cb005646fc8e183f08753025c4d08ee485430ae415b902281af0224065802b01ae151439a83f081af035ca4a89dd0b1e161415040d792a61a1c4e480d70e320ea4533891714c6032c0648093004e006404b80950cd20a7c34686c7215e3f3c0d281bb037228b481990bf12c6521a38cc917012e272404c80952aa2427c3598a2d14be069414f8a0b21550ea64dc8a5e81af0224065802b07e2035c49e87191082126c1d4927681af035c21ec30b2615035e04a8089019600ac1f88139145a296c0648a630c96294c8568a5f0d8a1a2c4a985f5130a272404c8097062e0a7ca4885692241033e37b86fb0c7d0226455808900da032c064868701ae1c9c12480cf1eaa190c1858381138d035e04488ab1252254c4c289c9062e01b400c802914b6035c1858299042208ac85693ff14be1a242fa829f292219c443288690fc21f4448b832303760b0206bc089115624a452d8953012e272412e80cb019202640498a630c96294c8568a5f0d8a1a2c14f91211f9e035c88d83c3087a27724ddc249052d033e00c80290e4e0924a6b80ce915724a445549a1812e3ecc8088fef02d222b24b9d4991ff124ce7d7908f03764032494d4290d0d22ae04482851279210604b90ad14a6193c32c8a5b18a6298a044c0c900521a1c420897301120954a14893d126627ea044c687285202223e3c3c32f05041e4dd829f144d0276200861e811302744b989531082296c8568a5f11561a1c06580c90132024c0448097012a272414f89290f8e3c1c7688f431e823cf406d862308ae3d2436586c5020e1b340e78da8925302744b98953215a297c4e4829f1082296c06580c90126025c4d0828912521b14531868b22323f3c15d90dc925324a430f49a1813a25cc4a990ad14be1a1c4e4829f1082032c06489a127fe1ba43658fd707020e4451c833e9343210452d809d215a297c06580c9012e1b14531868b1342447a4b9c8410d0e027485680cb0192025c4b994290616297c52d89c90d8a298c4a9829f0d163d2488f828b1343189c87649738d0e50a44b9499783763ec24b9c841013a42b452f8029019209544e48953053e254c49e8019012e00a41118985042609bc8694841813a1a1c2fb88412a5524ce00c9356925310043744841849220ce00c802904465392418c0c901820c423e3cf410c4e3cb238cc99714c514d67d3897287ab100c30f42a3a1e2189c897409d813a1a1a0f0c6f72a8905d6332885f0f7504f67be860b1f0d0276a14809d027a294c0ba81e114c6192c52d8727049214d20f0c09d027a05d404c809703c21a1437c808511c2024c0138019012e00a4185930b12a608ac3748a47080a10040978fcb09b214bc4fc42a19e6627e20f0ca5f013a04f40ba8a670196032400c809700520c2c4e48953053e14ec11589f314b61b2c34990dc82eb294c04b893d0c9e196452d8a630e4e314c52f817506de27244a98215053e261499682810fe61f3c15e417594be025404b89c90182006490780930052089c4a99497130a0c5c0ba82ef053e0af484e8fbd0f9a1f8419181bb122d05d64a980951392032c04c93050722277448b818b03da3e8c1a1928f1dfd04f6a6d8a53070204f449e864f0cb2296c50d8a62827b0e04a6d80c1027a298c042830b07224c2c0f8413d8702536c52987230c963d5452d41078e7e0c9404c80971e863cfc7a48457066e1d3c77a8f47020e0734278856d0b5a21042d2409d8d0e027409e942914b504f634380190052028c327864b285224f4531830b04560a62051d42914a502760648f45027a02743938386813b0a8c0f080a3027604f47a2862102ea032404c83d50a6a0a8431f86f90bfe14741c3832504921c6404e8f6709e228444948659140d02760498089012a1f1c3358edd1ee6027478a47c7812e02547868f068e3324cc527865914b90a867a283d5054114d606580c9272d0f5639b82a3145a3be42c08a468547026404a857b1e8a0a8c0658099012a4a3a151c099012a15f437a86f90c7e3be4150c0cb0192026404b935081473d14310817501960264049802b00320a840518ecd1df607842b289632512171c1518ef7296a0f52151c39908ae10ec15141e181463d1406585c50b921c940f085431d9e26820f0c4ad0a7a1462051c13d1e8a18840ba80cb012600ac38c84df0a0e13fcbc085c50b963b3c4d084c109aa275c3e3918103c23b5c0518f1883c3026404980950a6a20c441988070f4a0f7c31480bb016a3c3c76a8f17030206e40f04ecf891e103a4d0c02b00325ca238cc0cb0132009c04a815f0b920cdcba7952a854304f47a28099012e02541508f071e863bd47a3856d1ddd0a8609e8f450132024c04a82a11dde1c6476a8ecf0ada3b6238ccf45027a05d40648099012a1c647878f6708ba07441c386210196032404c8089064a1c9c19b8643138e3cd413782cf2436))))) (q (q (q (ReplayFast.packedGroup 6 0xe7c2368f851ba23de42b9949d08623b7435b8ed901a603cc7654dd19f0a02640358f0b1f063e4c31d8f7f04d60fd41cf8ee31dba5ac4350867b1f020d9c6e84ee39db20fdc7654edd8c6201ac1cf8099078a0f041f682f91d6604542b784be85f3057c17c811327013b667bb8171256917761c58f85039e074c7bc85dd1eed3b567c2838b1ef53b4639f85c698a7296c7c94a63a2fa3e0252ec2751ef9296e52d828124b9296e31182cd0da603a422887d70fa61f7491c8813104e50dc1ef93950d3a233424083930732166c33484331f165ac47c84a579f060b34369825d01d23e4c9918a51901e1dcca1b800700e51dbe3b78072948309bc7c94a279f2217747bc4a258d3a518c41d886e9443022436786d11f1a3e0c16f8884942318ac1ca845f07c1282e22a80e304fe1b4c9b5929493eb0cdc8b691b90e3a4af24f8d38709ad27be18686e901ee0a624f3c5310a663912280c54b294d13e628084f90dfd1416282850b23a9273e12c86c30531270e87d8ae4937f144437f49b5ae7650024d6c7290a2d10fe21f89ad16ea048c5b749ad823e0484651443f955629ac0928aa48877515481e4435886a410421d8f8c886b10fc21a8f8a93570b2c3c849a181c64a442b5499d82d2052a4cac473253e18ec01883f0931b071c274814a92f71144a9249758b724dca4afc4350ad619ac40fc81f102a10624aec055026d15ae21a856a92ab0b4ca22494b80220f6249fc93f21ae0a1478e493f84f209ec79d493194fe2f740918b9092575b0c11248c18b1216345b048698b8a210406947359fd625ec77147198b22164c6fa4529895a58fa083c3f30c2d035e0f683908113041c04485651341022606b871901121cd432b865d125e02144348019005214a404487350cae1c644ce834f12e11cd64be80d70e32294439a808510d2022400c8029069e26ac294c2490a511c6638c88c1020d24361e1861e918315943e389288e33237406b80cb01821c644608557078e4fc476784a29183022400c802904463b4c498471991ba42b408389c31225041e0138019020e04dc4b188ff11821c62455c3c70c3d1c664b1808914b628a4328966d1449041e083871912c62434455892b13ce162c4e7492b8b12163c4ea49239246148c2968a049247278429389e69157258c044809901263ff42239783091e0f0c53185891482195c51b47198e32248c49588ab144124ae044865b144624aa491d05111fd24360f680d68e33035c04480cb0182296c514865d0ca224ac51280852b4e24a42ab83c714b2128c20841078e3223fc7d9890d14b642b4083894a921b1c6446088fe91fb17047eb48f992c623e404a85230a5a23f409c89048e33258c4c6871891e7092404289c705291c664b180890e32298c47986570b22241a479c59112251c664b18719122616444fa4719a15a258c04980950112032c06486510e321b144868a5713de25d47d98a0b0cd622ce092900a8e33022432e871911e6035c49189630196030404295a70342157425189ad137e26d423c8a268e3302243288a5d1f6642b44b18719053e27c238cc96312a9035e38c88b318a642b44af895d12d225e406b88eb1f660a7c49f495d916625724afc5651da21c6462990ad142222cc4ca895e9da70f1cb544ed1804e006409749c392a23b4c4e189da98a72844459808912fa195c4b84a63811227d432b89e890d302244348a510ca22932434c8690111284638c88b30112025c50880d711d63ecc49f895d053e25e48568c5312e219344ba4a1194c6284445987190112009c00c8097025e25c44af864d18a625d2531ca1111661c640138019215a04bc4af49c38132024c04b809501423f247d08415034a270a4afc96911d6257c4bc8415141528464598a1112e222ae24888aa942322cc044865b1446247a4d0c8c1013223fc4c6858525d223da4c6c98d0b22164c2c689cf292a279a4c6c8f90b1e162447b9495120923062c6858720a2525450f48b3931a1c6404c8027003222cc4b189a1025e282c50892e90112025c46488c1082a23648568a629417026404980951f72282c84c81c11f512686044835b11591e062a787809167009c00c81351342263438c8089012e0d6c4598a6391a6314c32688d6944f024c04a9019200a06e47c649a18e32006401381351342022245fc53111b122ce1ad88ad11b222cca4088be9417026404980951f72400a4d0c35b14c622b24c6c7190112289c3288a0b131a2682531d0ad1f660d6c46c88bf053e22ca4c6c093012a29744c685870b1a3eec53188c49d9f0f1ca1093fc931b024c0138019012a04bc52e85910b0e164c2c6898d14c6273c4f3848f1155298e4b1854f143d297648695a711ee16142c788ff12c623e2505c731011123761e697828e3302245058719132a23745058719132a022432b87c711a628461ad8088932b02244be86570ca225c4ad389748e33282c38c80890132024c0138019142226544be896912be195c4b890ad12f2105449f812f11d6296405088c51f15296e0448a290cae288251cc3c72aa926565088719011202640138019012a04bc51c90ad14b60d6c45688bf1192230446c81a51329296e00c8027025e231452cc54f147528e650589a18112237404486571341289e04488dd86b62372508c71913c5282e060893903e1278e4f189d50b02) (q (ReplayFast.packedGroup 6 0x3e5423a846f1f223e2c048862909be13c42728f771f1e06347fa8909066e3de47c281cf13553e867c1827501d20b3452b86d328ee0bfc15a8f809ee748cc7c5846f18a63e527b3c27d1ec700ec9d54f6182be3dda7aec4551f293d5e01481fd1efa31f41028f9304120fdc30d813d249a309e7c08f7d1f060ad46134c7d841208147c0821101ea3e0c15a83f71f26186c09e8c2784ee309a305cf7700be3e04174898d1eae3e3c30580d501e603d47bd8f83038e09cc496460b80ca084490784030a963e1c30d8f930c16188c13d8f9518fa464cb084f579eee147c274894b1f0603d4907838d03353c1e0fe828904a9252e139894a931b11747838f909297252c7bf8173131a3d5c16382cd1f023e543148f431f152636034880d1022467c3ba94bf131a05240a58f791ef6000c05881d303aa02540378f851f223b2c17480f30e2a464c7c985391f193d5e4a58f7f02e63d5c76580e109a61dac3c681490296004405d83d89eaf05cc7ab845101d20f6400692251ef603ac7c94f579f1a3cf422f845d1f2a3e441758f069e7b4d2c2008f86929705cc164832b03ea54d4a9187b70f76467c408894b02910ece1ca8451011214e410e860b1f0603a436a865f0c4e3dfc1758f3d08de3e2c2b593e507653cf6079806501a520d607180728cbf3cf41ed421d8a7203ac7c784031f0e0e540ca80f308a246ac7be813d008609ec10e8f7f0516483c00e97390c425aa41ed8c3b1532203c1ad96ba8a7303ac7c784031f0e0e540ca8f9514b61b3c7c191ab0cbe3df2075c0eb0a71197e13d8f3e8a730f5c28f8477080d03ae04480f300ca012c29c800d00260e647c5865f01d611bc41a86271efe3d1e17580d2906b03cc032845107be137c27484e51eee3e440c5808712124c44785919304ba3de41758f831f0a073c7bf80e9299d197e025851f08a20f5c7ca8a5b0c463e0c398865f07be137c2748f7703160574043815923920a2c08a84d70c8628d232fca5b1f061b3c3118539002203cc406880f233e21749c2825d04de09ec90780871efe3df40b08f77111e13a419281488a7314e47ca8623286e1b3c407885d270a1cc412e826f04f6197c7bf8f7d0c124b7a29cc0f308a203ac1ed83d90c4e137c27484e51efe3ddc7c882eb031611d498840eb811203cc032880f23fa03ac29c8f471f0514e6079806526fd03ae91c8821101e47f4406883501e6114423a8f9109ca17447a48f830e6214e40b091ab241e3df412e828b1efe03ac7a5c38d1f093d2607486d509013d1e06982c505ce0bac7c08f7f03f2189c13582389e8b3e3c2018f869e8719ec8dc4f4184fe249a79fc623027a50dc79ed60d0cc13ce61428074902f0e6444b8817247250da79ac46d07553cce0b592129e5b0e641cb8f8907ee3e1a790c0610f0e4a0c40d801308353c7e04794f09e2f3e4c3688f1d0c56117c2028f8f0e62199442c880724223c5a78ec26b1f253c661338f190fae497278cc62b08be48e49278f1787b6004ca654f1581d20b5c1348a0e9e1f3e1c4c8c44113213c3607281cb05613c1e22b84511f163e3404c87149deb3bd47c08cdb0f76200434c86690cd63e2c782c57323513bd62388065288603cc7bd81c71de93bde058862504d6336c3dd88010ede19a43358f8b1dee46a2781cf8d1dff0fec7c44efb83e607e4bac8f808edf1b44135808905924cdc22a84611f1a3e4477d800503f23e0417287150ede3b2a77dc6d10c4a09ac164928d04710ac6368862504d60b2412f808f00163e0411c82e50f760ac440086690d31097e164928304be07e47be93c51f013bde13580bb119a11dc77b944b1ef607140e58efe9def11ac03586d10c4a09ac16494431f02336c3dd921110021dac34c86692baa11047c393a107f63b2a466c6d10c4a02ec1648f8d14b63e24035846b074a3bec7818f851dee510c7c08cdb0f76209c40088cd0d3210cc334842c9e07075c0e78eff9f2215cc7bc4efb874a11ac368851b086210cc334847f266e3be641f88249def3e3452d8f89074a01ac34482ef0dca1b4431280bb01120b241178ef71ef207140e681d11ef63ddc7c8850d0ade240c77c815902ba006c1928eb3047a17fc3dd83ad104e10cc4664ef981e606340f5829723223e3ca0a8e3319353bde2b98f9103aa3bd62b88f769dc73dec07f81c923263e12318cf8d0c420b244a2808900da0bbc95f845108aa114c7c48f951f2201ac3e08f7b01fe464c7c294f50c623dda4a2c001001625123e0c62108e201ac31d8f7f1f260b2413580891dc64e940698f8d01e63b2c77787c11f153bbe048844f257d1f067c980f31d9618ec7bf826b0c423bbc7c286311eee1f041978f87146248049d0463187ce0fb4044826b0c62188403582f9064a28c4908876b099a01cc0b0803502b204547594eef87da03cc238874f28e25c342e384110ade07ac3e0938106660572772d21d1eed3b8e7c9863b1efe09ac164862105ce1afc35b8f81011e07e466d92830f76209c23883ed0b8e172c2f18f8d0daa113c2418f8b0866575276ec0b103a63ddc286890902c2062c6e8d2951d951f061ce863b1efe3e4c03580891e163e0c1358f771ba25ac4a4e86690cf60e2c3e04dd18c763dfc0358f9301123c2c7c182c9086611047c680e90daa0e2c7c281d3013201ac7858f831f2618ec7bf826b07ea) (ReplayFast.packedGroup 6 0x98c11c42f981ea3b2c01d80fd1f1a035405e844f08a2114c22a8f8b1f123e447ca850d12060be431d832504f24ab47bf41e381ea3b2c01d80f91ef603f47c680d5018a071c0b4911b1efe078c2278451223a3e2c7c4825504b6240c12e832509be01bc901899c83c7035407a8ecb01f23dec88d8f7f02d2071c01d808f018e03140f18f8909f2095412d825d064a01bc90b876b05a21e347c2814b06620ce426f96c883c703e47bd80f51d9605a40e3808f00ba03f47c680d5018e269427881e309be3e443b58775249621ac4138a4305a63e147ca93310e9e1b3495c85c689f3035407a8ecb01fa3e3407c8f7b22363dfc1038209006205a406383f109f23e3c0f185db0ee21e9ca77511d889e11442298f8b1f123e442828902a237071c16792eca23305840b4910d82ae3dda883c2c7056a26c27b0c4df09e23d824d5c1d503a2072c7bb8f791ef64e644d58eca8a3b0ba401681170a3a1bfcacb872504b51476080802d0276025426f82e900d21bcc319825504b60974192851d02921e5c8cf88110ee2441c7c494032326531c33b86291f15441e04a847301a642ac06a8dd08a3b3ddc0b9816b02de3e3c7bd8ecb1f5203cc983851ca20b201c3c69105064a0cdc7bb816f029544168bc916d1f12440e31083dea2033e3c39d81830e622a8284ccf930daa0bbc23b81d901fe020404183fd1f1e06041409098a1e314347c850ed88a64a7286ec0d51f1a512c07b83f91ef63b2c7c78f9302fe133277cd1771df2434e22a8f8c9df30b342e591771f1a1b4c2408ef90d3142fe2be85c8a15f4bb47bf50ab81ea3e0c84e82811f2542760798f7b01ee3e3407a8f830102020c1fe8f931f1e1b540b690998dd22a7a847c669055d41060088013028e1e4c11c503d901a203c8cf91fd028e003c11c502390422074911975aa03302247c950118c4e3e4a806c06501ea034a799c325066e3ccc7bb500b811a3d3a802c0d501864a540f1928104da3df401a8f7f03fa3f42801c06d01f2065c19981530342058406a8ffd07ea3e241cc8fc71f253ff607e8f8d01f23dec06a80c71f0e515493f876b0eea200c413951d08fa15942e585d50b823e427e7c1c9059621aa7e3c28507b64b3c94a47f9866e3e141758335067a0ccc0a78067064a026423780d301aa1fe47c7818d1ef63eec7a1cf431f013eee0e4808f05a202fc3fd92f91e9f06bc7bc4f478cf60aba521c08f05a248ea3fcc0d5013201b40b0851f034203e47c1827f1f621dc43f5929b1f250cce0338161064a113477f8ecb0ff23f3c1998f8908ae117c7dd8f8b1f2a3dfc04c8f468667019c0a98eff0ff23f3c76580b5089a0584192833312064c7c1f88f8b1f0e00ac7c9845b24fe034c1428f950ed60bac17392111efe4b247c0433380ce054c77f87f903421f047c68ecb016a05841928a431f2a116c2308f8b1f22026419993a504a23dfa521c621148618ec7c08f7f10e609b496647c1816a02ec228844f08a611547c48f8b1f223e5404c89031e161f047c147f99dfe3b2c05a80bd02a6058419287f91f1a114422784551f123e2c7ca83f512063e1c310863b24fe3dfc3b5826d242208f23fcceff1d9611340a9806707f23e247e3845d08ae117c7c88f8b1f2a177c3fc80990b8e17047bf87230ade0cd417586ff01a6520c33b86330932282277fc18f1dfd0cce117832502c2054c7fe8f9100da1fe47c4890307e6400c39395711f0e19041998f4e8ff301b405d80bd089a11dc0a98161064a3f1c7c290051ef606842ef85c70e7e0dec3fc924b249e49f2802c06728963eea801c32502c2054c7fe8f9101321134033890307f23f3c0d080d30bc61afc2e34ffd816a02f4230845d1f2a3e2448183fb0c4218ec1f98ecb1efe3e4c7c3827124fe480411e4fef85920b3c7c192c71f013fae234874f0bbe171a7e3c15300ce113422b845d08be3e2c7c88f9501321d3c8c985c70bbe3f3a77fc18b1f8e3e3477f8f8507f63e2422f898d05da3e527e3c15300ce114422784551f123e2c7ca8099074a240c7e387270c7601ecba04fcf82a63f2404081a09f9302d405d944b01f21144227845308aa3e0c7c48f8b1f223e543e089029dff3bfc07b81a09dff3bfc0d04fbb816a02f4226845708be3e2c7ca809901a60b9c1708f811f0607e413492cd046d3bfe0a78067064a11341fd8f8908ae117422f8f8b1f223e5404c80d305d60b9c1708f7f1f023e0c13391f52a1a3de2199c15300ce0c9404c833706660cec7bf8fbb03423f1c7c680f7268a3e5422f8efe9f8f026422984551f223e5404091929f77019c0b080b5017a11340c58ecb007a09b4940876b24224b2411e8f810c42510cb64944b08a23e227dcc2851f253ece1d1943e9f6301a4269806f1efa00d40fe803d00660e8c7c34faf82c2060c93a8f8e9f5b0f6ca1b86210c4e3e547bf828b2e7200749074fa980ca03cc2018f8707fa10147c48f8d072a11447c98089043a14e47c1847501a60b1417382eb1f023dfc0fc862704d64dda7d3c1c7038a3ddc7bc818f09fe24227d1cf8f031e49d27d0c3371efd3dce41187a703c926ae0318f8301d209d401d80730ed6201c90889ab1efe0b240fa8f15046e3e54192847508de3e447c594670c5207540e884df1eee50d47bc49ab9f0603a413a803b00e61dcc3ed876b100e11347b986211f42))) (q (ReplayFast.packedGroup 6 0x39e47c784e70d2220f40ca4691801e51dc7c081751f2a118412c8f850e823e4c41f869108ca11ac7c68f8b0d9e2552348c83f0ffa003ca3b8f81011e05d47ca846104b23e143a082d903a6017c7c9808901e63d5c92682571f060c9436892a30d360a7cb718a2a8ccb003c12c8f851f260a2c7c183290d223e3c331c1732535087600782591f0a3ddc0e98f931f2a0b643a08461043a0a2c7c183290da20dec3ff869c843b3e54230800f04b23e143a082d91eee074c7c98e791f1e139c10e84651f1a1b3c512421d88c2003c12c8f850e820b647c9808901e649347c186d10d3a21bc41d8195a8c628aa0bac00f1f260224079806505d64c1a007c6631f1e003c1fe8f88801f198c7c78fa91f22100c7c3819502ea09747bf8f93011203cc0328627072a11741ed880f247247f44108cdb1f020b9c0078f7726c25e5c2378f8d1f1608747c180e90daa15aa007cf7f02ea09747c986270cc63e3c2018f87072a3ea47c8845d07b6203c8fe880d233e0cac11d800f0b49198e0ca817504ba3dfc7c9808901e601941da8f870cc63e3423486651f120e543c58f8128860b9c7c293a526c23e447bb845d065e284a3c5cf7f1f2619947c48627032a198c7c683b51f0e05d412e808900ca5e5c17682e11f0a3e0c79e866719b63ddc3dd88112a7a137c0ae8909064a47d47bc4667865e4b243dd881109d254f2332ca2b0cc706547c9808901e601940758f8908e645647c080d3032a05d412e8f7f1f260bb41708f851f0603a436a832729a2469c964453985c20a420cac195076b100c7c78f9308020fdc7c680eb1f1106567c98f7f1f2a189416b817504ba06541da8f8f1e8a0a347c187310cca21649088813149208e48a48f851df619a43b743b59f2610141fe8f8d0a723e220cacf871f263dfc312817504ba03cc36786d11f1a3e0c1468f7d027a53343dd881110be09947c781951f523e441fd84611f120e547d642658e62198a0bacf7f1f2603cc3338f9502ea3e0c1da91ab241e3df40258265027a2404367878b14570fec7c643b59f26189416b8161032a062c7c78f7704de0cac515823c82eb3e4c31282d704d61b4473c8f8f076a062c7bb8731065605d411e43b5876a3e247c986d104d651741fb8f459efa04f448046679efe3e4c3338f8304d639e47c783b51f1245647c08f3d28ba0fdc09e861f184d3cf60fc82c91f2609ac0b0818b1eee0cac11b8a2b8f6e1fac94d43b59f2609ac73c8f8f059203ac3138f8d08023e1c1da818b1eee13a41958a2a876b3e4c1358e791f1e03ac7c684011f0e0e5431382c901e6483ca2e80351efa04f40fa83b49cf33e4c0ca840528ba3e341fe8f7d07663e22333cf930cce10147c683fd043a3e22333c2e11efe3e4c04480f31cf20e3419f90750ccd39e67c78f930e7a0e347c2832704de1cc462c466780ca0cfc0c580870032006c7858a3302b109667c991cb01e63d1490781951f1e021c7bb82e900ca0224333873101a63e2422684e901d63e349d284011e7a3e44aa7880d03aa467c8c783250eba096409e96a9232239e27a2c2e901e6019412e828905163df47c18f930112199c0698f8923a611a47c683b3876603ac7a251d3811201947ca85390c461b447c693a5080a118c7c88f8f1f161cc427286292c1a19928e5c2e900ca0064024804b1efa3e1c8e5825d05163e0c7c986671f120e541d98f8d239b5e5c7ca86d11e7d472e7c982e9003a094c19b8f77064a0954310806501e60064069844d00963e1c0248f7d0cce09ec7c483b3072a3e341ed93a5101a10147c8919f1f1e07548c7466780ca03cc04482e901a611947c684731f2a1b3c2388f91089a0e347c1828101d2454c39885d10902208442d8667270a188478383f7027946ce1fc8f8c8d23074c16583fd1d960384976816f04fe3dfc91587fd0fb60dec180873f0d9a45f47c0808f245a11343488f9505d618ec364518f89d205cc0a5515988e603cc03280972ab5454e1fe8f8ea29f022431386251f124c247ca514984ce03a47c680b301aa019466d823d1f02025c193832b1f0a3ddca21934508ca3e5478b8f888d330b8c7c0808f05ba3e0c1758f9500be0b1406880e908aa1b4c3c3877f10021e6c34c869d0cd61cfc3a08f8b1f2217242b285731ef251048a0c367035944fe0e9805f065e417491d9249249e003c11f505d8012002c82e512f85d23c647bf5123858a0b7416f8f7f1f0a07e41979121847e1e4ca5f511b8da64aa2153c45b054d1eb60e381c90edb3ddc131c3371f09086e047863b1f12018c7c980d5018e0314060821b1d9603dc079900d1f1a3dec7c184510daa0b1c15a827724860bfc0e587dd1f22209c7d3897b1f1d086e0fb82110c763e247c9862101aa031c01d827d00e64eac3b5876d0ee63e2c3de82630f5a1f6c7c182c7056a50e410d82ff0cd204f436a839f1f1a1104216426381fa3e34131845108aa3e2431d8f9484c703e47bd80fd1f1a0354063803b0c42023c1318f89274e20d426f87710f4e446c05c82d105a63e147ca86330c72447c7bb816909e23e443a792a50b8d447e19b815f223b044cba1511b80ba485c4358f77038a07247bc8f85066e50d2131c0f91ef603f47c6803b106a1884108876b0ee61dd4908885d104e098c7bf863b1f2a3e4c13e86cf0cc255a409e84f987ea3e3a131c1f7059e) (q (ReplayFast.packedGroup 6 0x3940708f459ef6003c7654a639f2626c67ca8901859a240232fc0e1059626c415a8a6281d73df490987950fda4a6c7c783fd080a100c7c48f8d1f0e04f41ca80eb0cbd3cfe8cf877125293cf60b78eca9def05ac7bd465f8daa114432f4eef88a61e4273cc2811f0528f651e8f9298a70c447c14a3d850a3b2a512c79710222762509c83b101928360b78f7693eb117c22a91b31f11276627883de92ab1dac3c69390929711841458f931f060b3436880e5264652f2496c3291f09216676582831f0a0b2c06f88591efa00ec4d882b51f0208148bc916d055e3e24310867b27563e2a480c6d10601217e1f98f8690b307644478390907b01ac04480d328860ba416f8f811efe3e0c04781f9229e038477b94ce90470b5c138844d08e21194235869d1f223e347c580e31dde167c24047ff8c4641541ef47f7840a3e040fe8f7d09be00c4014802305a63e543cc91931f2213c47c487e98c761efe23983f08f330b4c7ca82c71f06086c0f1473b817a02cc162806901120e6439d86210f0645b412d86c304ba3e040168f7d058e00ec7c180730ed6201c1ec84df02be3ddc27881e323263e4239dc0b30e763e0c4478f671ef91cee1cc80bd07b620443ba83d701660b1c2668f8102de27d47bb471781121c5c7c2873b1f0202f405982c501fa4934442846908c63e247ca8f8b0c460e643318ecb0f16243c447825d1ec63df23c5c3371eee05bc7e34663840a0a2c487866302951c5e16582d90e2d1cee16382d30e2f3e0c7ca80fd08d24932348c2710c4e210a332c46d1f21052e7bb800f1ef61eb407a828b05ba3e4c044832500d2095431087270cca483c0b0819b2aee10141fe8f871f1a3e241ca845107b620348cf814b028a13c40808f910066180480a900c8ccb3e4c024804b2d52012c024813d1efa3ddc0078f7b051605ac13d807b1531198e145840101fa0b747c98089067a198c12a866500923df409e96a904f630eca148c930e620d6c7c7818f1531199614582dd04aa0cf407e806907f6483c0a7900d006611a4300863e8cc73e4c00e820903fa483c7be813d0c36063c13d8f8f0e761cc4649460b84f23df22ecc0f926c112fe228803b106a1dd441380e3097e3e5436784810b1611fa25fc451007620d43b5880708de11d47c58f91073248cc31484e509e2137c7c78f770c4200ec41a87710f4e1dac401879905ba12fc0c683b51ef512fe0ac8ff51212040419b8f791f0a073c2b684178356164c20b43b581c605f484943b380d20cd437f83a3022a45bc25f42fd85d611cc36242658d9e3e4a10ecf87072a3cfa079c28b18a63e0a075c0eb1f0a03cc7ca81758c463e4a079c62102ea3dfc09d80f31f060a2c80c973928ee0074104860a81e7114410e800f1ef6039c0e3806300ca24b40798f811046025c8c982599f223e4c2ea8f48843b18840ba8f7f001e3dec07381c700c603d47c1892d1f02020ca3b4175a02207d411d80f30f6d03ae2028f8d002b018c0078f7b038e05ac22880e7002a3dfc19480f302ea488c3d280ea83ef3e2c0cac39907b505d60078f7b038e018c0a5814509e20024a208f91017e025416582d91f063e5407a92e081e7003c7bd80e702d6071c3d380eb8bb2079200ac32903ea098416a82370f6e493c8cf923b00120512007cf93001e03cc7c4817501d60a247be83b31f1a00540ca404386523dda00ac00f01d60a247be83b51f0e010c0798f89072a09940ba8f9307663e34145806304b23e1404480650a3e08747bb818b02ae4e640ae8101022a3de426f808d147a3e4428987170e4a20248b6801503ee3e0210ec329043909961da800f01d609140798f8902ea3e4c1448f7d07663e341458f83011201947c38395239906562028f8e81d73e4c0798f8902ea39e47c7800f04b23e1439880eb122a3ddc274832918b2470c62540eb9f2605d473c8f8f0e6203cc7c480eb1f1a10047c3800f04b23e140448065064a06547be813d043a3ddc043833d003a1cec64996a92e72325c3118f94843b074c274918f12961e5c7c1881105ba1c5c9d28f90832b0c940798f891f2605d473c8f8f01d63e342008f87072a003c12c8f85009207f404382291eee18240e9918f0f2a1e5c42e881104ca50dc31097391f2905d60078f9304f60a047be8f83009251d2079c0f302ea003c12c8f930112019413d82811efa3e0c024820d111e18f41a183e72e7505d612e8f930316517413d8f7c81e7003c7c9808901e60ed47c381751f060a2c16e924d1cf222142358f8f088a10d4506417581e63e4c044800f02ea08747ca83b504b23e1417786d10cc60bf40ca46639f263e5436882cb05de3e1c226847108ca11ac7c88f8d0dca3e2c222843503ae02444ec911a85fb003c1448f7d04b23e141658f93011203cc03280d30c9209147c09399056a07dc7bc82fd0f7e0a9210ec2eb20e906560ba800f1f2639e448a80871f1e0cf400e83fb0e621cec94f8f8d0dca3e543678c9a82eb003c12c8f851f263ddc0ba8f911f5211c47c781950652198a0cac00f00ca03cc7c9808901a60bac7ca924d1f060b147d48f8f04b23e143f487d70fce1e343fb81d3065205cc1bd925d02961cfc7c684df0bc6171a0bac00f04b23e147bb81d302ea3e5416c8741032a19943f383290fee0dea0cacf7702ea0874310800f04b23e147ca874103a6) (ReplayFast.packedGroup 6 0x3dec7c18f93038a03943c2821b8fb62402105c115022600b412d92911f2a094c010802701a6082c76580f301ee3e32105c0270042034c06a8115022600b412d92911f2a117c129825d0c4204447bc808d01d61d7c013802101a607147bd944b28be295a075c02d058a082c39a8f9501d6096c10d8f7702260454948421b804e0b14010821b0e6a3e54016820b01d6096c35a80d30d66094c1688f89017204043ae80831d9605bc79fd505028e3e4426f84e90b8e3e3c2f085df061203fa774c5a5028a05347c884df09d2171c7c785e11ded1d76162821b0e6a3e54016820b01d6096c35a825304ba1acc31082d11f1202f4059802f00361e5c8cf88110ee20f6c4ec83df000e0e641ca8f9109be13a40398f8b1f0e17242e38f8f1d9615bc2b988511dd21d74a724a259f1a512c07e80f71ef63e0c7658169099903ae39a8f9505a23e2410d820b017a0404192831d01d6188431986b30d6a4a44acb8115097a3ddc2e48f91144a1692075c31d064a1cd47ca821b041602e405982c5020200b412a825d1f8e3e0c16382cb1f023e1433c833706721bfc7bb81191ef23cfc765800f05123dec7c9816b01d53cfe0b78f3e9f8f08341458f7d1d963e4c93487171f191cd61688f890436082c05e80b3058a00b434482d9059a3e147c187351f160e647b183371eee4e7c12a828b1d963e4c0b786231f8d3d8e7c4825b04a6223c310825d23de3df47b18eca8e6b0b4c7c082d91f0a0b4410d820b058a00b439a825b0e3a4eea39ac21b05a63e0433e82cd1f060b647c2868905a2082c05982c5005a0c9418e833706721bfc7bb81191ef218fc12a820d04ba0a2c7be8ecb007605bc97542d18436082c1688f8b253a3e5416c87351f094a76017802d289218ec33b831d25411cd601382c500420b447c5846b01a6082c01682cd1f061cd418482528e6b009c16282cd1f0622147c682d11f1611ac010956504360b4c7c0867d22b2082c05e80b901660404192831d066e0ce437f8f770e6a12f40a2851b0f2e0994219972285a3082c016929d063a0b447c2833725463e5416991bb1f014a8e7bb802f0c761efc25c851d02350b4618e821b041600bc16c82d11f2a3e0431d86792543565c3df529d8826086c10582c5005a096ca24939e8437082c10d8f9505a649768dc8f80a34346840a6421b84160b14080802d043611cc23a846f1f123e447c5929d04b60c9492e8f7709e216948d0d1a10c514976016820b058a4a7412d8115067a0cdc7c292a724b94a7610d86bd0c4211bc7c584751f2211cc7c4820b058a040401682af1f020b447c28387257a0c9494bd3a31eed086e10580bd01660b14017801b0042009c01680d3055e3e0416382d11f063e1480680f91d963dec94986210c6618ec10d8f931f123df444783251d660cdc3c5817d050a04647bb800725d63de2949c6c5061a0952948c6332b75082e7bf82d51f0a0b3c1058f809fdf0b5c7ca84691fdd4a3e3a886f30cfd4a36237867728d14a2e0c18f8e903f115423b8f8b086a216c3358397103d208e31282d704e208e43dd88271002208a890c2d709e218ac8904fa180be01847d08f76a513115422f845b1f1a3e247c5809911094a1e7bd80d51f0605a40e3832504fe49f479fcf3f028949f608081af288149a612e8f93011249f4184924ca4bb0b447c0401183a6492c02f80e714863e0404b876b100e04ec0048011000621ac16a82cb1efe3e0c92e8ecb24d251dc106825d1efa3e4c93e924d24da03e47bd527d88e612fc7c4526d8ee21e9c0e9816924da16340f252698c4218ec43a8f88a4bb0814145814b121d26760e9805f01ce05a491b92430ed6492c403878d133a051426f80090022489c7ca89951f12114443a8a430c424916a3b8f80a487039c940523783a6017c0738001000e000c01d81451efa1e5c911820d1022188443a8f890c763e54913c45505b248ea066c2690199414e7c481751f120e5422883db2472208413292209dc73e1c7c4839508a2018c04c80e708da3b8c7ca90531ef64b6403280f5201a493496182df1efe3e047c2862b0392027c52150539f121144073800f01f23b2c9268f7f0c560b5c80a4ee388da11dc170900d081519864088f870bb6039c31b8f8900c611444bd839526961b3436983db09ca3e543108f912a6e4cc47c08f85011e07247e787a125b518de2ed84831f22114c285cf491f25120e1d2846b00d6176c28f80e708ee3e4c20886d51e92120c22a84331f2a575428d866126ce15bc7be850b0f7e18dc35b919b01a6020c9aa450b8092142c98c485b81ce11dc7c58435089e11f2330c1d908ee01ac1778f930112198477192268cc33e4c13b8089042201ac1fb8f87027a19847c290992325198636a85db01ce11dc44e87d70fb21f7442d87a7104e1984a7784830c423ddc8298434a44f3b2c13a817f00ed489623982e12032403290ec0e71efe3e240fa94cb0f76209c0078f7b04ca25ea905c2e124b147ce06f817f250147c63dd921110221dac1ed800700e947be1458642a3a73e4c25f8f7ca39b074c97651cb811e0ad4921518f88aa463a8acc2c5059a45628c7c1c700be039c2ed86cf204612028acd00d1f0545268fe8872a12749fc7c3507582da3e3a073c0e301ce3d1282ac2711f254056136875a9f5b100c7c993151f0d3ea67a38f8a9ecf)))) (q (q (ReplayFast.packedGroup 6 0x122c7424195889a03947bf81111ef203ac0ca81d1038a3e447bd847508e2003c7ca8f891d9618ac80a4195889a03947bf806102223de404680eb0f0a1e1c41f881b05a23e540ca846b08c63e247c688190cd24e547c94819805a0aba39ac44d07b506560888f79011a03ac22680e51efe01843c3881b05a200b41578f8b1f2a113404680eb00c21e1c40d923b249648e433485690ada3e442388f890c5606522b4c44d08360e641cb8f891f0e0fdc1fa8ecb1f264a2c138929485a31134016847308ea11bc7c48f911f1615b41cc8734835703947bf806102223de404680eb020200b40e781ab054a0b443ce8569089a11cc23a846f0f0e3e247c88f8b103615b4a60839906ce16a420d456985a21e740d582a502223de40e780e51efe023408a811301d6009c01685690c424e047c48f9310de284c7c082af103219a433d8f911f1611742b68f209427073c0758101005e07e41b38f1f19b606b422b87b30aca3e2c90f84310cd20aa2437c26b04e23e0c8068eca90330abc33c867b0dfe15f45174569804e008406982d10f3a06ac15281111ef2073c0728f7f022a044c080802f005a1d6450985691f1621bc15791991f0215948a04569805e06ac50987d91f120a940888f79011a03ac0e780e51efe01840898115004e008406987590f0e206c168879d020200b41cc8819055e3e041b385690359206603086690836159451786ff0cf22062517c7490a1e1722509c1ab054a04447bc808d01d6073c0728f7f00c200bc0898115004e008406987590f0e206c168879d020200b47c88a131f1615b4a6083671f020abc33c86690dfe106c1cc8f890a221efa509cf7910de26fe2bc843090df0184334867b103349547c047598eb23e4422e84591f123e2c404c7bf251a26fa3acc7d91f1211447c6875908ae3e2a3acc75909321284b5894830d461bfc28785c68fb314343df42d183560a940888f79039e03947bf8061011a045408980eb0042009c3b880bf089a034c1688f910fb211442278f891f1614349c089028fb3044c08a81ab0ee204447bc81cf011a03ac0728f7f00c20a9405f80270042113406982d11f221f643db802d1f1a4b4c07b8f831d9609a418086cd21ba3e2422b8f8b0eb2188466d8f471f011d6636286c90cee1d2437f42d188a611747c68f8901fa43747c142a58042009c06a80e701a611a47c641ab82223de40e780e51efe03ac0808021004e00b47ca82a501aa039c0698f8d08ca119c2318f891f223e2c31587410ada0b442728f8f035621bc40c8853112e16a633482af1f0106ae0738f8d08ce3e442318f8b0ada02d43ce883b035616a42e581dd23463dea168d46d14262252152cf9502223de40e780e51efe018404680eb054a1a5c3c280bf247647f441d923905a2137c3ac8f890c560f8400992c08eb3137c0888f79039e0084013850d0a063e447c78741112a518c2b2856d1f1a3e2c957851a85a304447bc808d01d6073c0728f7f00c21a5c3c2883f23fa1d647c882d10f8718947c942d18e8203947bf80eb005a214c33482af1f0221cc19282d08eb303947bf806102223de404680eb039e1a5c91d92390f0a47f401793711f1218ac193823fa67a08fa34bc1130222118422f845b1f223e247c591ad12050a967ca80e51efe01840888021004e188415287250e3e1c9c0ae82d10d2e113423084551f223e348bb85c68d2f19a43108f951ef2073c04680eb0f0a02fc41f87a70d3e1d047c88f0902c2073c010802701a6171c2e581eb03ca3dea168c1111ef203947bf80eb005a0abc7c0832705a10a963108f9502223de40e7836f01ca3dfc030808d022a044c0758101005e006c01686ff0bfe17dc1578f8103f20d9c34b82a5055219ac7c5875d017e3c7c3ce825d035a089c2b28f7d233208547c887590e8237a23aec02f0042009c2268455085a4abc7c64697811a03ac08087c3243e1e743bf81ad08be116c2b28f8923523e2a168c1cf00c202341b388731aee1edc92787fb24761a5c1be40e582223de40468115022603ac0728325067a053c19b86ff1f0a073c1688f8900c61d7412492910bfe3e548dc845f1f020d9c40488178f0a1ff497c4809a3723e0400d8021004e035407380d3241e3e342318ecb1f163ee43358c5c8ebb0b447c480e5066e3e1419e81111ef2045401080270eba035407380d31f1a118c23484671f1615fc7ca8f910eb215b43a081751d291d761688f8900c604447bc80e5066e3e140e78113022a0cf437f8325011a03ac3ae8f9510123e3422887850ffa00b497c8f810cf227fa404c1111ef2039419283371f0a0b447c4875d1f2a0084013979708d2034c07e896e8ebb018c0e7808d01d600b422f87850ffa4be41568f808c6b117c12e80f31d9605d43af42d182223de407283371f0a073c0898115067a1bfc0aa8325011a03ac01786350f7e240c1f88f951f16113423284711f1a3e442bf875901ce15b43a08a2f24f1039608a8113005a096c0728f89041718d431e86fe81cb0454089802d04b64a447ca862104a604447bc80eb07ae082c0728ecb0eba0b440e88f9108da119c7c58f8d1ec6295a3aec45f005a039c7c6846308ce3e2c7c88f93073215b41ed881710123e0440a8735a11e106a168d29101ca3b2c7ca845f04ba1884046875e81cb3e5422f806307ae0974046800f23de) (q (ReplayFast.packedGroup 6 0x404017802d03aa071c0e68f911ef63de400781b1022e3b2c105825507e2097426f84fd02e241ac94a4569889e3e547c5863b253a4a4a021c0e500850de6911924f029a4c74439425fa7423e4a0d5c25b07e20c9426f94be834f1e7c3fe937c81cb03ac080802f0222044c08a8f79011a03940d381ab1f2a0b8417682e705d63e0c7c28f811efe3d9c1b3806106f2097c7c487d91f2220247c594c108b2483212fc0e503563e541708f8305d63dfc13382ed1f0a0b9c7c0936301ca06ac7ca82eb1efe01840888f7905da3e141738f8106ce07e41708f831ece069c068808d01d6040401787b3249e487c3cd923b055206b422b866904bd0de607281ab1f2a0bac7bf82e71f0207e41708f831ece0bb47c280d102223de408a811301d618849c08f891f2609ac50987b9047106ae07281ab1f060b7c16d82dd1f0a3e047bf83790f6615a4310832710e515a61bc87b301ca06ac7c182dd1efe0b7c7c282db1f0215a47c48327111115a607281ab1f060b747bf81111ef20b7c7c282db1f020d9c089868901a200bc1f891ad27723e447c987410c4a37aa1bcc1111ef203940d58f8305be3e1416d8f8106ce0b747bf81f9034e03440758101005e487c3cd82a9035a19a4335825f8aca10c47c541ab81ca034408a8113005e00b40d58f7f06f23e2412f820b07e2055412b425f83563dfc12f8ecb04fe01740888f7901ca3d9c0d3808d01d6091c34b87850fb63d9c4808f9286f304040888f7901ca06ac7bf82e91f0a0b8c7c08367034e3d9c04680eb04be3b2c02e845f017e1e740d685650ff609fc177837912ca1cfc3a08f8d072246047c8425f81ca06ac7bf82e9001e5a2a0d5cf1d034e03940888f79011a03ac0d58f9108c21f0c7b38f1f1f020b94a8d8f8483a33c6478b8f8c835706ac22a89f508be1a5c7c68f8f1f1218841f983fb1f0e3b2c7c986d127421dcc42e9384835701847b381a702223de404680eb0f0a1f6c0d58f8503a23b2c0078f7b113a07763688f9283a3069c0888f79011a03ac07280d1005e07447c4862b2a35074628683f10c424afa0d5cf6705623e4a0d3c0e501a203140888f7901d6008401380b1017607440e281cf1f223dec7c29193001e55941748f951d963e0c7bf8269032a283c7c44195907a3e4a072c021004e03947bf819501a603542b481a71f2a07747c5856d1ef603ec2ec8f83035623347c941ab804e00840ca80d30ada3deca2581a71f2a17647c184550ad203540d58f8501ca3dfc0888f79011a19e412f456d8ada3e240ee8f8b034e3e540138021032a034c06a80e50cf216a4230845525121a5c3ae8f911f1a3e0c2ff86690a1a3be477e95668b5304447bc81c50cf2069c7ca8569004e00840ca80d301aa03947bf8061011a03ac0168785107e16b478f85a90d3d19e60d38f9501ca1f0c7bf45ad82223de40e280e51efe069c7ca873f0f8603947bf81111ef2023407580270042065406980d50ad206ac4df8f848adb069c7ca8569004e00840ca80d301aa03947bf81111ef203ac315845f0ad907760d38f950ad2009c010819501a603540728f7f02223de4075845b03ba3e24315856d8ada3dec0e288fa8adb035419dc00f141e3b2a0eec1dd0e7e069c7ca845b0ad206540d58f8501ca3dfc08a811301d600bc19d83f10c421c7c37f85ff1f26288434e886d249e3bec11c433b83ba1cfc0d38f9508b6009c010819501a603540728f7f00c204447bc808d022603ac26f91ad1f2207442b680bf107616b20eec1ab1f0a07740aa838683bb07747c481a71f2a116c2098569004e00840ca80d301aa06ac7c280e51efe04447bc811501d600bc1f88621145e42fc7c841dd834e3e540728f7f0c5631720d3c569004e00840ca80d301aa06ac7c280e51efe01840888f79011a045408980eb005e0cec6bb86691bd23e2c74a81dd0eb21bfc33c83871f020c940aa81f925921ecc927921f102a48ec15481a70e6907760d581dd1f093a56089811503563e146bb8de91f1618849c08c5d1f1137a633b81dd0dfd35de19d8569004e00840ca80d301aa06ac7c280e51efe045408980eb005e5d24363862127021b347c48c5d1f1610b42198499070e3e34192845108fe4c0c11e4c5d8ad2009c010819501a603540728f7f02223de4075845711f607147bd800f0eb63b2a517c08d03a226fe90d874b864a0e1a19dc569004e00840ca80d301aa06ac7c280e51efe01840888f79011a045408980eb005e00b439f874b0e9e1bfc7c881d106763e2c22c94670ada02fc3c387d31076206c2d684df0e6a0abc7c08f1f0c421b1436691bd06023e0a39ac6690bfe106c3df83991f1115a6013819501ca3dfc20bc86f1f250cee33b89be83bb1d2c19d8386832b03947bf8a4101ca3dfc0ee81951f02113403081111ef2023407584171f1211c423584731f223e2c7ca81d10ada4ed433587870ed6206c2b4441781ca3dfc0ee81951f02113403081111ef2023407581010e6a3e5423a846f1f223e2c0e8856d073202fc3c3879d1036105a39ac1f9089a04447bc80eb299618ac3dd8f1f1022074439a8f91073211b47c541dd83563e140728111022a039c1528f8d08ce118c2bf81dd1d96038406f8f8310330e347bd41dd9ef2039c7c684631f16119c7c8856d08ca3e54321800f1ef63dfc0738f8d08ca3e243158bf703ba) (ReplayFast.packedGroup 6 0xde47c1814704a60c9418e811b097a12e41be844d08be11740698f951f221d3cb86437d81ca3ddc0e6808d01d604046dd922d02d63d120a3c1a301ca02ac0a3837d1f1a068c12382e9056203947bb81cd011a02ac7c4805f01d60404010802708d25e5c7c980d31ef6289407b876b1d961e34435816908ba3cfc3a78f9086fb09741bc8f830346091c17482b101ca3ddc0e6808d01563e2402f80eb08a21e143ed8f930daa0c021bcc1a3048e0ba415880e51eee073404680ab1f1203ac01683791f1a0df4452888f0c6a0a2c7be8f9524d23b2a1bec08d01ca3ddc0e680eb0346091c17482b100be02ac7c483791f1a114405f919f1e6620621bcc1a301560394010802701fa482c0a342b1815603941528146848f091c7c9425f81ca3ddc04681cd01d6017c40b42479f0a068c0558f8901ca3ddc0108027028e0bac1528247089a11440698f8d2896289407e80f71ef61dac7c18ecb0f1a4b2c0b4832510b1091e07280ab0346051c17582a50c423ddc0e6808d1f12017c07581010f0a1e1c05f87fd1022467c02185a51f2211d41ed83991f16091c39f8ee8848f0df47a14147aeee033c31f86f9023502ae12f80ab00863e12055c0e51eee017c0a380ab06f23dfc2628f79039a03ac0468f930c763e5415882470c7a188412f83250042009c51084e68ad311947c644e7870e1cfc3a8869d08e2200406980d50f0d131608b811904150bce072832b1eed0ac612f80e51eee0ac417943ab85be0b947c18f811ece09a478f42b185623b2c0a380ab04be0c940728f7700be00b431d88a5121e094c7ca8f931f063e0417486d11ece0a0c7c281d328e61f6c49342b184be03947bb82b112590de60728f770656097a158c0e51eee003c7bd81c7028e02ac010802707d60fec8558f8d1f26034c07382ed05be0ba47ca8f8305623dfa0a3c25f01ca3ddc49681471d9611340728f770042009c85580d305da3e541fd90d2828f03947bb837902de051a1bcc44d04be0c94013802d06f203147c9828304e23e0c9268f7e86f309741298636828f051c05a9294828f113412f80e51eee051c7c6844f1f160eac1794147889a040405d80e51eee1dac3c6814709be01b4055825f07f23e3c7c984e71f2203847c1828306f212747e485c10b8e0664a0a918b098a14842938b1286f31dcc3ed876b242202d422680ab06f23dfc31d89b086f302ac310825f01ca3ddc010832f19b63e14a218f8081c303947bb8021004e1982055c0e51eee0404017837907e2137c2d48f8d07f20fec7658171015602ec05a8147240615a2055c02f06f216a47c683fb1d960fcc7c3803d07f203940b88f9307e2137c7bb81010042009c2eb8f9103aa051c055919f01aa03843b880d31f0601d416e82711efd175e2d48f8d06f2097c0728f770042009c2eb8f830cc34d4c07e8f85249a0cbc7bf45d786f216a47c683fb1d963e4c0728f770042009c7b382830156071c0e98f7b1f0a512c8c9883d1f2916a6017837907e203947bb8021004e19847c884fd0b523b2c0b8869f0176071c0e98f7b1f0a55947c18ecb1f1e039c7c984cd0daa1dd441385d709011a7e017837907e219847c884fd01ca16a4765817101ce137c7bb80eb0202051c0559447233e3e2c3b883ab252a18de82a8f7e8b5300bc1bc83f10cc23e4427e8f8f09be03947bb80eb0202009c00783f70b523dec7c98f87038e176c8c781471f2a1e5c91288271f0618dc42d466181ce11dc017837907e212e426f80e51eee017c07581010b2a075422980ab1d96003c1fe85a91ef63e4c7c785170bd6202c81192210ba61c6c4858651148902ae017837907e2137c0728f7701d6040433081470156202a330c0e514190de612f832501ca3ddc01680d104b60bce1958f7e84bf03947bb805f01d6040412f844d08e211ac23284731f223e2c7c68f9503aa024407387872492209c2738f8f07ea3e1c7c986cf0ad5097e07282f3233e1dc43308ecb0d3e3dfc1bc8f830d2e05c41fa825f1f0d1a5e7b384cd1f2515a61fc83f30d2d0eae072802d08aa114c7ca8f9128924a7418e8f050756046a1bcc027005a0de416e924d110a4a242b48f8c8d3f198476582f3233e1dc43ca91fd01d619e434f8f83016a0de2330c2f30f2e209c013800f07f60fdc1fe8f7b1f1a3e1c7c785db10b619847c18379244a3d7234fc0eb20aa15b234bc171212515b62b680728cf309a4066856d800a08da179c0e51eee00bc1798f850cf202c405d81d5038e07341bc8f911ef63de47c1800f022e0464765856d1efe09a434f83f10d2e4e04a258195832a3e5234fc0e51eee040426f84fd02e2052234bc3791f0603ac01783f10c424e0411e8f950f761b4c413880109021a742e58ed08adb02c4174856c8cf303947bb8101028a16a479e42f381ca3ddc0758101005e00840e982f3028a137c1f886210b523b2c0b8816907ea0fe47bd8f871f1a3e4c3e0803d01ce0de42ec8f831efe1b54141863b0f221b9449b8249135117661388945243516a600783fd20ea3dea1bcc0e51eee017c0758101005e16a417082dd05be0b6c7ca8f7f1f0a3e040e9808f06f248ec0738f8d07f23e4c312887323fa0fec3ca8ecb02e24e322d6c79310e516a60728f7701d60404010802701a6403406a80f91d963dec0b481c7028a36ec055d19f000202aa2b6c0e51eee))) (q (ReplayFast.packedGroup 6 0x2034408919f0eea06b4129832502de05220d6c0e51eee09740bac16f252905060798ecb01563e240108027005a095412e8a57041a474ca2f40bf80e2010c7c8814702363de40558f8901ca3ddc075802d09be13a47c78175028202fc7ca80f31d9605a47bd85e103a23e2c04887610c6a188412a40bf81ca3ddc0ba81410286010c7c8814702363de408c811701563e2402f80eb020200b4948824708ea096c05f919f1dd21d3c391834282eb01c40218f91028e046c7bc8119022e03947bb80eb020200b40ba8ecb001e3dec0e380f31f2a4a44123825b064a36ea079c0ab1f12039401680f304a63e4c0a58a5b1f0505d60558f8901ca3ddc26f807100863e440a380eb020200b40d6817505a3071c0e98ed4854b11d43a7947083a311b483041ad80863e4408d8f79005e02440008f8b250211b42b9842b0eea17042198827257505d602f8dbb0f0e1df41928811000e096c310887480e3010c7c8814702363de40558f8901ca3ddc02f80eb0042009c7c693a508ce3dec06981c701ee3b2c0b4807109be13a47c785df0b8215cc7c5809110d61dac5128f9280e302ac7c480eb00e1051e010802701aa039c06984671f19010e08d8f790232045c0558f8901ca3ddc01684f1035a3dfc02182e9028e0c9412d8253252209747ca81751ece3e0c447828b1efa3e4c765803b02de1ffa0bac11b1ef216540218147064a00b40d68f7f05d2096c08c8117252205d47c0808f1f2a188412980e51eee07540558f8909e2017c07581010042202c3c3863510223e344438f8b02d6239c7bd4175a1d64eea0a3c1ad1efe010c17480e51eee07540558f8909e2046c7bc8119022e03ac080802d0b4a1e5c40881472492023c048800d1f023e2c1f086212372096c33e83390dfd051e0558f89054a051a021c1ad1efe02ac7c48021004e3e1402181d101aa039c7b38f8d1f06482c16e81479f2a05d40a341d19f0a02ac7c4810101ca3ddc02185a50f2e204491181ad1efe0754278811b1ef2045c02f80eb005a4924521800d1f020f841718621048e096c7ca834328021c8c3a08a18835b0bcc0d68f8301563e240e88f950c560b440728f7703aa13c40758101028e417492442d181563e240728f7702020b6c16f8f811f0a0cbc2d685a483a306b47c180e51eee07540558f8909e203ac08082e1054a091c92481d1065e3d2c7bd4247805a023c0488fa91f0107460d68f8305c20a940728f7703aa02ac7c484f101d6040415841ad81ca3ddc0ea80ab1f1213c407581011ece06b4765800f1ef607447ca8247056305ac405425f9f5a3e3a123c02d011e02447c08f8b0cf627fa0e8cf6701ca3ddc0ea80ab1f1213c4075862b1e3a069a0d6cf6701ca3ddc07581d525d9069e9db88ed07c1046e0558f8901ca3ddc02f80eb011a07341588f83048e3d9c310811b25323e4208dc1ad1f0a009c1588f83034e00847b3825f01a607447ca811b1efe03940558f891eee1d3c1688451131a512c7658f7b0e9621fa168c1d11f2a06b47c2874f05623e0c0d3874b05623e0c7b3837c835b0ac47c1811b1efe03947bb832f03590ac60e88f9502363dfc0728f77039a03ac01382e1054a097c80692ed1d95097e0e88f9501ca3ddc0e6808d01563e2402f80eb089a11bc23a87871f163e44408839909e20f62123c0e51eee046c7bf832b1f06069c08d8f7f01563e240728f770042009c123844d08a22634069944b1d9621fc7bd42479f0606b47c28f6703a23e540728f77039a02340558f8901d6040492484df09e213a47c88f8f26623fac37441ad834e3d9c0e88f9502363dfc0728f77039a02340558f8900be03ac0108027005a06b43bf87851122097c40a87fd09be13c47c08f9105a20abc06986690cf63e2c1cc841b0aca5c3439f837a835b02ac7c480e51eee0084013844d08a2034c7c680f728963b2ca7a8f7a834f3d9c0e88f9502363dfc07281a32eee3ddc0e680ab1f12040401780d105da0b9c7c28f81065e0d9c0d3825f035a117422b84510aca3e447c58f8d08621aec2e492570972494a0e8c11b1efe03947bb81cd01563e24075862b08be0ac41bc8f831ece07441238ecb065e0eac7c24379856203440558f8902363dfc31580e51eee073408082db05be3e047c281f922460d9c197912109be13a444482471f223e3c3d980e70f363e34a8781ac856302ac7c4811b1efe18ac0728f7705620cac0a342b181ca3ddc08d8f7f0656091e0558f8908be03947bb81cd01d6023402f878710221e148fe811b1efe18ac11f414781563e240728f770202008401380d501ce034c7c6846708c63e449d18f8a823702ac7c480e51eee04040108027005a051c08d80d501ce3d9c7c68f8305ba493490592d304b6118c7ca8f91064a3e2c7c986232745046e0a3824701ca3ddc08d82e305d23e047c2832904bd046e1588f95011a03947bb81cd01d6017c0d18147048e02fc8cf80ab1f120404016825b04aa0c9418e86352492169408d8f8d09be13a47c884bd1f1e119c2ef85c0856302340728f77039a03ac02f81a3028e091c05f919f2eee02ac7c48101005a0bac12d8325063a16947c884751dd21d3c1a1424781563e240728f770042009c016844d08be11742288f951f223e34175979725a6096c06980f7250e3b2a0a3c1a301563e240728021004e00b412382e90562) (q (ReplayFast.packedGroup 6 0xf47c9808908ca01ac23b80d3110a4abc06a944b1f0657540398f7b0da219a43b5877310261f6c3b7889d1f0901661d2806b04ba3e4c04483f31f0e3b2c232804300e201647c193a10ed6484405f80d3255e127c21595d5290619ec7c08cdb2592188419287bf0d9212d439095cd23360c7a05fcecb1f260fcc7c3808900d601c47c193a10ed648449258f6704ba0bb41738f851f02023c66d92c90c420cbc7bb87d91f22519476580b507e63e1c01e825d00e61dc43f58f93011201ac021846108b23e547c5807100b20a5c7c9808900d609741fc8f8f05d618ec3619797064a3dec0c0929a80b30e94035807107e61194149805905d618ec01980d3255e1efc1048207093e3bccae686c88157017c7c8845d1f120fe47bd8ecb02d204ec7c781990ba62a5a038c0fd2415017e76580b5017602f4038901900be0b84969407180d242ba02fcf7b1d963e0c02f844d01a601c47bf80ab250e3b2c02f816910b23e4a055cf7b1d9601c47bf844d00be034c3a79177015654647c584571f1218ec24f9324815711343a785c709be017c0b480b5008651044408387233e0cc419c877104fe3ec2038c0b5017602f4976405f85d60bb47bf94f51f09010e01780ab1f12046c7bc81170232010c226845f08ba115c2288f951f223e2c7c68573086210ac33b86ff0e92123ca8c404382363de40728f7701d60404010802700863e4405f80e101e63e54123847501a6017c7c6944b25c603dc7bd8f831d9605a4a85405f81c2010c7c880f31f2a091c0a380bf01ca3ddc075810100be3dec0e382b080bf050407080f31f2a091c0218f91028e02fc0388f7f01563e240728f7700be03ac0108027001e3c2c7658f832656050c407881123fa1dd433c813f2529050e0558f8901e63e540218f910282003c76580e51eee03ac02f80bf01c2051c123932b0c5217747c5414181e63e540388f7f00863e44010802702823dec0078f0b1d9609a47c1414181c203cc7ca824700863e440a380bf00e23dfc0558f8901ca3ddc02f80eb0202071c4d2880b24763b2c0b6923904bd03ce0218f9101c2051c05f811b1ef202ac7c480e51eee03ac080801b0042009c0798f8325c63e340a0825d02863dec0e389a51d96403407a846d241e3e2c0b080911015050e07080431f2203cc7c180bf01ca3ddc0388f7f028e03ac0558f890c5644fc7a5414181c2010c7c880ab1f1201c47bf862b028e02fc0728f7701d6069c0e3833b1ef503ce0558f8900e23dfc31580431f2203840a380bf01ca3ddc0758021004e3c740d381c71ef6003c9d28ecb1e2a3e32070c0bf00e23dfc0558f8901ca3ddc07580f301c205047ca862b227e3e1416f82e51f063e0478e912f19b63e343dd881128da28447c5917f1f0d038606880bf00e23dfc0218f9101563e240728f77020202c40738f671f1a3e0c07082e105b605347ca8f810f2a18ac8a44141817e01c47bf80e51eee03ac08082ed05ce3e147c081d3065e4b42079c0bf00e23dfc0218f9102363de40728f7701d604042b98f8b012203cc0a08f9505da3e140e992b0828303cc08d8f7900863e442b98f8b0aca02fc0388f7f01563e240728f7701d618ac89f92c51f0a19ac1728f8081e7034405f80431f2203947bb81010162039c7b38f8d1f06038417082db029a3e547c0878f102a03ca05fc0711efe010c7c880ab1f1203947bb84df09d23e3c05f80e71ece051c7c68f8301a2177c07082e105b617047ca8f810c5621cc84b80f2817f02ac7c480e51eee13a47c784df00e23dfc0218f9101d602fc0e381d31ef63e1400782a51d963e541368a0e817f03947bb80711efe0cac0a18f8501563e240728f7709d23e3c26f80431f2203ac08080bf02823e5412382a51dee36ea0a1c0ab1f1203947bb84df00e23dfc19780bf02823e54123901101ca3ddc075805f2476493c91c80711efe02ac11f8f88828302fc0388f7f01563e240728f7700be03ac3158141247648e4927823e828302ac7c480711efe18ac34480431f22046c7bc802f0042009c047809112163e047c5846d0ae610c4069970d0cfa56ba05fc0711efe010c7c8811b1ef202ac7c4802f01a202fc04780911f023e2c173857308623e542e4867d0c5656bc48540bf817e3e0c06280711efe03947bb805f01d6040400d923b1b76493c0b081411f2a0b9c7c092c904ba09a49078eca828302ac7c480eb0c563c7411e40bf80e23dfc0558f8901ca3ddc02f80eb05c20b6c7ca8f810c56023c8fb887280e3010c7c8807105c63e041758f95011e03ac16e8f831ece03947bb805f05d23e140e98787103603cc43587a10f0a1ff40688101017e3dec15881d309be17042e485cb0e7e07940a1837a81e7046c7bc80ab1f1215942b988971f1502fe03882e31f02023c07582dd1f063d9c0728f7700be0ba47c281d30f0e206c1758f9501a2010c7c8811b1ef202ac7c480bf09be13a47c785e103a217047c58565112d02fe0078ecb00e20b747c18f6701ca3ddc1748f8503a60b8c7c0808f018a010c7c880eb0202202c0b092ef02e101c60218f9102363de408c811701ca3ddc07581010042009c0168147017e01c47ca9291048e11d412d80d3064a49240e381d31ef63e143a7851d03de171a038c0bf00e2010c7c8814701563e240728f77020200b40798ecb134a3dec0a0862107be) (ReplayFast.packedGroup 6 0x1847b38f93012202dc0058f8b074a11ac1fe8f8f02da3d244109023249e137c98d82388757003c7bd81c71f26172c2ea85db1f223e3c1d58091011a02dc7c58f7908da15cc2e084df09fa53ec7c443ab801e3dec2ed8f8f038e0b240308f930daa3d9c12e83fd06023e2497f87d287533d9c0f2438788de0b84806437d9ef6072c0e28a2686f73dec073847700860564281850d1f1e3e442f5818108a6233c465920886cb003c7bd80430baa176c7d18f9084b31144989414b801e3dec228847504b102ce7c48f7f0592039c2268f191f2a11bc23a8f8b1f2202cc80888fa8167010c0e581d51ef63ddc00780b31d9618a4407881123fa1dd494a856d02c2052a131c2ef1f2a11bc7c584751f220e6404881f300c6039c2268043045e07f41028f7d1f020b1c15a837b23961e1491d95090daa1f1491c943907b20f6c3368f6109de13ac27893b11eee0d94131437b81a20cec4d5431f9f061b547b3847308d63e547c5831f03fa08147be8f8104ee491a18fc46b1f1602442388f9108e63e547b3804304b6095412e833b063e3b2c0078f7b129626dc7bb433b83aa075c3b6431f80ba0244166844d22361e44a2a8035073a4672179c1ab1f22114c073820d1efa00ec179847308d63e547c58f9304fa1b3c03989a10eea3e1c41384810ba213e20d5c47103560bce80c826483570bcc7c7847100d201747c1831f07e214342828f7702e21a5c3b5924b0f1a0cec0d58f79012a034c1bcc2071f250cee07382e905c60bac7c28f811f2a074c0479226863f039c0188393073a0e947c38f8b089e0c7c12e94772e723e047ca86d312bd0c7e1ce8f87007a0e947c589a10daa3e4a179c47107ea13f47c383f1120600f40158f8b1f2609947c182830daa2682132c1e32499037e0be87ad01be0c9402e804304ca3e0c16e8fbb25120bcc7ca8f8d1f7201dc228844f08a63e3c7c48f8b1f2218ec27e890285e703f422690192499099617789e483b33e0caba817d0f5a07647b3806d00860cdc19c833104ca3ddc0cb82f31f6222c412488d685e70c943b5878d24fa0512172d3010fad099613f817d0f5a07641928f6700da010c19b833906623ddc0cb922b0fb61fb41b1826507523ec4158c76b0f1a484c7a742659ece249c12fc6511f25078e07c8f7b02fa08347be803b01f23dec07e8f8d00da0354021825f2a9a45b412e92691f0201bc7ca81e30eea09947bb882724424e247c8425f9f2603f47c680f91ef61eb4192820d1efa017406a804304fa4a543b8924b0f4e1fac12f8f77066e3e1494d83b520163e3c7c8922724ea3e5419992691486491212fc0d5041a3df413e929501f23dec01d81e31f0249b4123c20523763e1211fd1071f01081e7c18283040e1dc43f5806d018a060c4e783252535081e06a81b51efa08347c18183099907463d681e4836b00ec06a91f300e63dec13a80f91f0506b602184df09d23ddc19b815e829b09a41648f670086492c92792950cf205840b8814b864a055a0a4c47704d23d9c3188f92828f3ddc0e98ed8828717e430e414183064a5208dcee51d95046619b927b1f0902ce02184df09ca05640c68f8e816302247b38f8301ce3e340368117110a3e2405a80b31eee283405884f11f224b4c03482851efe189c19591f1047902c65068f7701123d9c7c180e71f1a01b408b88851f1202d405880b302323e44969846700d23dfc4378627208240f41ed4119941a3ddc0448f671f06039c7c6806d022e22147c480b5023203cc4ec80690c4e3dfa08cc80d1022467c3ba950500063ce2075c0891ece3e0c0738f8d00da045c4428f8901be3dec05a838d1f0a04640758f7e82330a1431391f11491045e7658f671f06039c7c680b500860b8416e82db1f2a3dfc7c0862504e2336c3dd8811022e3e24a1b946b23e20e5426f81611f0e05641ff8170822f3b2c7b38f8305ba3dfc13882e11f2a189416d8f8119b648443b587b710760b7c7c280e71f1a045c070816100ea00f442f40e1808605640ab84df0a1a0c947c88741112a48c42b280e0822f3ddc7b38f8305ba3dfc13882e11f2a189416d8f8119b648443b587b7233e0b7c7c2816f2722000c03a410181d63dfc0448f671f06039c7c680d504ba019c9058f950c4a29243dd8811060603ce06a80e71f1a02247b38f8324163e5444280d31f12118ca1b83991f1503ae0448f671f06039c7c680b301aa01a416e924d24164b4c44284631f2a3e447c48f8b0e82188c1cc9437101e20fc42986690cd63e0410282ae81cb0b7412983371eee05bc0728f8904aa18841ca80eb1f2a4a249ce80df103103ae31080691f2603ac04480711f1903ae07384510f15039616e8253066e3ddc19882550e4e0c94310806900864a7c1d3820b1f2a3e4c0a59289011228847658885006605bc1428f8d006a039c92192eb0ee61dd47bc885d104e4e1423f8f8f08660fd47c3843508d615d421540e1a3be3de202ccf93011201ac02c8f9500e20a5a02cc0591f1601ac7bf8fef07e63e1c7c9808907f211940708885052d03867c98f7f0c4a116c1cb825d1d9600f4062883d1f0a03847c082db052d03860fc8cdb0cd61ecc908921f102a1dac154956300ea0d9c2b28171036a3de202ccf7f04ba3b2c1f98f8700b23e5405f80e106063e0a070cf9304ba3b2c7b393a104361dca05fc3f31f0e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x34c16282eb05ce0bb47bf8f811f0a09ac0fc813d0c4208e492787d7113a1b54515413d801e3dec00a8f9505da3e140e482e71f02023c9128f831f260bac7bf826b00c20b147b383fb1f1a1b5444e87d70fa6493c43592c9089e114c1978f8b1f223ddc1d287d8802b002c7c9808900ca010c00a86210c4a188c7bf8f8928ee3e041fd8f8d01ce1154367813d1efa01240fe803307260e741d28f8712be3e2a09ecf93002a188c7c486251efe1884005813d018a31f412a413d9f26002c00a86210c463e241fd8f8d0d9e115407386251efe51dc7c082d30112003c7bd83f707fa3e1c7c785db0902207c412846b0fb649347c18277056a0bfa00ac16b1f1a00547c4845f1f26002c2008f87072a0f6c40791fd027a3dfc07b80651e2e3e0c0b68f8104de336a0b6d2c305b605b209ec13d121600547c4845f1f26002c0b58f8d08023e1c1ca83db102203dc0318089001e3deca3b8f8105a608743d687871ece07dc7c1421d801651dc7c08f932a9a552c7c18f7d04ee0ad4614413d802a3e2422f8f93001605ac7c684011f0e0e541ed923900c61a24044800f1ef601940218643027a01240fe80330c0218fca8a87271eee223c48791eb038e3e0c7c08f851ece290a09ec689002a190c7c4845f1f26002c0b58f8d08023e1c1ca83db247203dc031800f1ef601947be96a9027a198c48786491f0612347b386d104ee24dc3d682cd247504f67c9800b02d63e34200813d01ee022461381f7a49a0b740b6c48d062105ae0b58f8f002a3e247c98a5b1f061b3c073800f1ef6100c7c3825920a648e47c888211dc602d20b5c16b121600547c48f930d9e039c22f80630112003c7bd897b1042209c91c83db07be0e6427284e91f163e447bb837d08da45643c3416b802a3e247c98a5b1f0603d436780e708be1a24044800f1ef6190c926816b1f0e100c7c7897b104248e41ed83df073213943328f8a82d700547c486890c863e4c0448a5b1f0603d492686cf01ce003c7bd825920a648e47c8882108da02d62b58f8a802b00541f580151f2611947c686cf001e3dec2388f910baa02d475283fd0bd502d6344801508ca1b8200acf93002a39e400a8f93011203d49268a411efd00567c98089002a3dfc05a8f8301ea493205ac00b002a3dfc7ab800f1ef602d47c8816b1f0a07241fd8f8d08aa3e4c36882ef0d12002c7c686e5126e24d44b2416b9f261b441778689001602240078f7b05d21c541298f8d0dca1eb47d0845502d502d67c986d105de02248ac86890016003c7bd806508c2072c05a8f8505d2034c12980f71f423e34372816b926e259205ac4610e82227434e88130fa500567c9808922b2003c7bd80151f22072c0b58f8502da3e0c7b386d1016a22720b6c0151f22003c7bd81cb08c23e4c044915900ca03d49618f811e3e039c515416b88c23e4c044800f1ef63c347c182df201900567c9808922b2003c7bd8015017607240e28f851ef2288477a40159f2602248ac80151f063d9c368816d016b01847c9808900ca010c3eb87d3249e4ed411c94cd1f1607cc7be83a5009200ca00acf930112019407a92c3201a3e0416f8f85064e336c3d98815008647d47bc91df0aca15cc7c5845b1e5a2262005c01501ce3e341fd800b1f063e4c04480b50606403205acf8904ba002c7c1828d1efa0a2c7bf8f930112019400a80e71f1a01c47ca8625299a1eec40880b508c607da00ac00b1f060a347be828b1efe07d407a825d1f2602240078f7b00ca010c00a900d089a05ac05c8fef05ae0b541678f8d1f2a3e147c09225070e11d48a78f891f163e441cc85d507b62034407883b23fa08ec1928f610b561cfc9dd416b9f2602240058f83002a4034226828b1efe09740078f7b02d63e5491284751f123e4431381cb11f505ae7c9808900163e0c00a900d089a0a2c7bf8061051a3df412e800f1ef61894a66924f02d648ec0e58f9108ce3e9c2388f8d243a3e3a0b5cf931efe1894344809112163e2c2358642802b002c7c1828b1efe09747c9800f1ef60b1417082df05b63e547c28f810c4a072478f845508be3c0a005c00b1f1a0fec0058f8d01ee3d9c12e8f930112003c7bd806500863e2400a816b1f2a11a406982eb05ce0bb47bf8f811f0a023c0fc81c9299e115c22e8f8b1f2254343ea8f7882d73e240058f8d04ba3e4c368816b080208720b5c00b1f1a0a2478b8f7e802b03dc7c9808900ca189c3118f7f1f2a0bac92c400b84ba003c7bd800b1efe0dec7bb81c702d6091c00a8f88848f3e4c36a8f67001e3dec1da81e50f521f6c493889d048e3e021dac00f1ef6176c8a9401580163dfc0078f7b06f63ddc0b581c705123df47b38f930112019452d80151f2a3e141da85d51f22020c8c943b588a207943d58f4886f7003c7bd800b1efe3e4c36a825d00860d9404281570f5a0cdc7c282cb113a0dec3ee8f89104e11447a4400b9f261b5412e800f1ef6010c164800b1eee0d9405b8f8902da1f744138f4924423e4428683ab82be3bfc0ac416d9ece0c0205bc2c908a2189c7a488212472493c99f400b85923d9c12e8f93001e3dec0e3800b1f12114450b400b875609748a9800b001e3dec0e382c900c23e4c36a8f67011201948768f91213a0fdc05b8455089e3e547c5919309063e144c38824816f0b2403091868017003c7bd81c70592) (ReplayFast.packedGroup 6 0x3e541718f8105d23e1403980d11ece002c765807501621f4c7a040b1811e3d9c0058ecb00ba1ef4401881310d63f3c34d81d7039e3dec39f83751f223de42f185c5055254642b280132ac63e2a03ac2eb1f2a0b8c7c0800b1d963d9c22f8f8907e601d47c9407380163b2c7b386690cd63e2c4c88f87007a01cc3b987db03ba3d0204fc03b04ea0ad497d40759f0e4e843b987db1e81018e006800b1d96018c7c4827f00e9018e0318f8d00d2119480c80d280eb018c7c680691f2600347b3800b1d96022406984691f2a086c528406380d200347b382ef00163b2c02e8f9301120a0c36a80d3089a018c18f8f8914b63e54131847508de096c7c88f8b064a0cec04880751eee0cdc6d48f8480eb13c48d08629000603aa031cf9300c60fac7c440638c42002c765800d14b63e5423786b51f1648cc40787db1dce4972006cf83001a3e4a025c477086a26841cb88350d161dac4018418802b44647bd400f8ba24dac41a400d80163b2c044800d0c4200540078f7f00d209941068f7d00963e243118f9500e2018a025c00b1d960bcc2b4400f801a022431286271f2a3e2417096cc801b003403380691eee3dfc0079541001a002c765800f00d2019c7bb833f02de13d446a400f801a01ac034806703c2580c006800f00d2002c7658f7f00ce3ddc0b7832b09ea22e2007c00b1d9601a47bf806701623ddc7c282d5239900360058ecb050a00347ca808900163b2c02580751efe190c16b800f2586034c7c0811705be336c7c287b7242220ec3b5929502c203847bb817103a60cbc4fa85d880eb012c0068f950112002c7658043249a11341f58f89019e039c7c6846308ce1c5c7c58f91073250dc408877501e6223c7be803b013e01d4058816102ad03ce0058ecb073250dc40687fb01220c9419d875f023202c2073c00b1d96022402180e7013e3df444781fd0e4e3ecc7c38259007a03ae40887751069012e044800b1d96012c7bf826505ba08347be80eb013e3e2444282f31f1903ae0058ecb008602c407581611fea05640c183370e523e3c7c284fb020202ce8ea8254813f002c765803b27563e2c2318063897e3e32025c00d1f2a02240058ecb05ae003c96180d31f02045c16f8cdb1f0a1edc908883b0ed6012c7c4845f0eb5012e0058ecb252a01cc0b0803d01c23e1c1fa8170801f0b5c044800b1d960344226800f0eb63e244428f8d0d9e208c0fc8f8128b207d47be400f80163b2c02180b101e603ac407816123fa4cec0ab400d8112002c765807105c23e3406980e7089a11cc23784751f123e2c7c892330122203c91c881123fa1dd40078015275600ec7be820d001a3dfa00ac00b1d9609c413e8f7f041a3df2007c08900e23e340058ecb08de3e2c2398f89246620443ba880f23fa48e404884751f221134073800d1efe18e40078fb900e5003e0058ecb0086000c01e803b1f0e3df444781fd1f660c9419a9296801b002c765804304e2519434892951f0a0c9488c8818801705b4310800b001a07947c1400d801605b4310813d1f1200547ca8f930112003c7bd806500863d9c0068f8d08d210040698f87058a0bac17382ed072a3dfc7c08f85080a09ac04781f919b607247c792830f76199c4088f7707ba137c1d5400d801605b4310813d1f1200547ca8f930112019422886d501660bac069846f02963e2c4108399013d002e7c980f51f060a040b680151f2a08747bf86390c663e4c07a8f8301ee3e3436a813d1f121144310800f1ef6002c7bb83651e92208441292390fb60f7c44e84df223e3e12005c21d1efe3e4c07a8f8301ee3e3436a813d1f12114406a816d0c42018c0078f7b00ca010c0e3800b1e922084412881d24721f6c1ed825907be227400683991f0e3e144358f8b00961fdc7e8400b82da00547ca821d1efe18cc07b8f8d01ea3e0c06a80c70c4204f47c4800b1f26003c7bd85cb0baa3e4411d82c705963e047c2890f0e9e54cc19890a50b8d08ee0e3845100c608ec403886b001a0f6a11dc6d52481087609e8f891f2603dc7c6845101ea3e0c06a80c7018a05b43108089001e3dec43782c9047602da0b6c13d1f123e4c044800f1ef605b47bf8627043a031406380d501ea03dc4378f831f1a02dc164845104770d947db88fa843b04f47c48f9302da3dfc31380151f2a02240078f7b00ca08740598f8300e20b841c38f8d01a63e2c228847507323e441ed9189244102ce7bf813d002a3e547c9808900ca09ac11d80d308d202cc7c6423b9f2609ac09e8f890c4e00547ca800f1ef60b9c1768f811f0a336c8d3889c843b04f47c48f9302da3dfc31380151f2a0224007806503ca3e0c36a8f8d08d2034c176839083cb04f47c480151f2a002c7c98089001e3dec032807105c20e1c7c680d31f16039c228847507323e441ed81cb0baa203491c87a71042079423e816128aa07de025920e82db00547ca800b1f2602240078f7b00ca0bac3c194772e723c1c3d68f81003a3df40b680d3241e11a40b08f8d03ee1b3436a8c5283ef003c7bd80151f2a11a47c684751f221754073844d1ee612020b6c08f027a3e240318f9301aa03d407b8f831f1a0b1c15a827708a25bfa09ec0151f2a48947c1813d01ee3e3400790991ef505ae8788f76816b00cc1ce83a5016a3e1a09ec0151f2a48947c184731f2602240078f7b00ca)) (q (ReplayFast.packedGroup 6 0x2c765804302a6018c7c485030a1214442868f8f23aa1de47c8825b289209741f78f9500663e4c23080350da2003c0254063801a054c0b08f83000a0354062800b1d96018c3b584d31efa07f4129809f84ba4a52031c807001a054c26f80631f22002c00280c500e618844e7407388ba201c1ef4063801a137c00280c50016010c283850f27124754a25825b08a2440a006c00501aa030c060800b1d96010c0af8159064a0584199800d1f12018c7c180731efe0cdc19e83351f0a0b2c13f8fb10ee21dcc3f587db06c60c0404f8f7d03fa3ecc7c3825f2739027e0b0800b0cbe3b2a039c00d1f1240440318f830592002c7658269001a3e24021815f02b20ccc00280d50eb5018e0068f890086057c0ac833302c20c9400280d500163b2c0318f85066e3dfc13692950ed64844808884280c700347c4804302be0564199832500c63dfc808800501aa002c76582d501f23dec0e485d91f25018e00280f91ef607240068f8900163b2c07e8f8d0086057c0ac833302c2035402e81e30c424e748018f871f1640143fc924b1f2a402c913400d8086057c0ac833302c20c9400280d500163b2c02e800d019a0fd47c380631f1a03fc93f8ffd0ed6492c7c5921112060df43108f93050a01cc7c28a3120163dfc91387f91f2901ce0218159001a002c765815f0666058400283f5019a018c07f8ffd1f163e4c14289030c423e1c06a927f0ed6484419283371efe4b2482d8f8128b23df2031c3f9001b010c0ac800500160034025d44b034100360218159000a002c025800d1f05012e00584770086056400282ef03d203fa006c0f9034100160058ecb0086003404f8f8900e63e34075800508e211cc7c88f95039607547bd8f770096018c0668f8f0ba2282a031c0eb013e3e2400284711f2207540808f76809703ac04f8f89000a11c47c881d51eee002c765804302c2060c0ac85031f1d001607580731f1a027c7c4806b00c63dfc006800b1d9600147bb81d3039a07547c28f791f22510c04a91931f023e54369804b01c248d2025c09f1f12002c76580631efe03ac0028f7703a63e1403594431f0204643b592110e71001607980731f1a02c404f8f8900d600340318f7f0592002c76582690086057c0ac832502c204643b59211259208dc11e8f81000a188404b8903263e034c7c58f8705ce012c7ca411980163b2c00680631efe09a47b39294822f05047c740f381e63e1407580b1013e3e24035800b1d9600340318f7f04d204047bb81cd03aa3de47c8809523260652080c0731f1a02c404f8f8900c63dfc006800b1d96140c2868f8f1f2217440a688210a1503ce075809f1f12074c0eb816a81d703cc7c080970162027c7c4806b001a018c7bf82c900163b2c1348f6700ba03ac91d80911f1611ac06982e71f2a040431089448203018c7bf87c3121503ce058800d00c63dfc164800b1d963d9c02e808f247603ae0058ecb001a018c7bf826900e63e3492580e71f0e027c7c483f50299039e01e883480e702c404f8f8900d600340318f7f0592002c7658f6700ba11940758f930112034c1738f81011e01cc91d924b01cd01ce075809f1f1201ac2328f930112034c1768f8505ce3e040058ecb001a018c7bf826903ae073c0e480731f223de47bd92c924023b72075cf95013e3e2400680631efe002c76582691ece0fe40a68f930fae2402058c09f1f1201ac00680631efe0b240058ecb04d23d9c22680b101d6051c0b88f8528863e040798f8d02023e541f98f87007a01bc3b58f932422189466d40f381e63e4400680631efe0b247b3800b1d9609a405880eb028e3e1404f8f8900d611542278f951f1602648c9410181e63e4400680631efe0b247b3800b1d9609a405880eb028e3e1404f8f8900d640648c940f3801a018c7bf82c91ece002c7658269016203ac0a38f85013e3e24035845308c211647c68f951f160bb491440eb813e3e240758f9108a646ca075c09f1f1213f48d9800b1d9602ec04f8f89001a018c7bf844f1f16052448140b1813e3e24035800b1d9600340318f7f04d2010c058815702b20c942868f9108a6118422c8f8d1f2a3e2c7c9922905ce3e0496492110ed6039e9d0885e8163027c7c4806b00163b2c00680631efe09a47b3804302c20ccc0af850d1f22114c23084591f1a3e547c58f93203248a4266934505ce1dac7c2936f1f01027e02180e7017602c404f84df02b20ccc0af40e780c63dfc808800d0592002c76582691ece1d6a070c3250086058409f910c819b06340ac409f8162019c0668457013e3e2a066c00d00c63dfc164800b1d9609a47b380b5a022069a04fc09f1f1a48a400680631efe0b240058ecb04d23d9c5078f951f260b9c3138f8119b61eec90888110ed60f7400380cc816300340318f7f0016046a04fc00d00c63dfc164800b1d9609a47b3845120221d6a039c063064e3dfa031c06305d63e5400680731f1a1b4c22a82e31f02023c1748f85058a03240348f6700163b2c021809f1efa07f405880e11f1202d47c881ab0c420fb4128815f1eee074c34c40b580163b2c02e804303ae3bbc4358035103a02d2070c2ef00163b2c52b80e120f620d2070c1fd00d2002c7658043006a00f40198f8707724b7a058c00b1d9609fc006407583563e42039c063001a002c765827f05d63e540ee82c505d6) (q (ReplayFast.packedGroup 6 0x1d47c1800501aa134c11f87730fb601d47c18015000201747c4800501aa45e4531403d80ea3e0c000800b1d9600f452e4075800202ec0038f77000a03540058ecb01fa3e34039c073215d005600080bb000e3ddc00280d5018e0314060800b1d960c9400a8f7f00ea03e47bd8169082e481203ac001064a00547bf807508a63e4423b805d1f1202ec0038f77000a0354061800b1d963e0c07f82690f82481427e817080eb001c7bb800500163b2c7c6944b01fa3dec43f8f82802b00140058ecb002a3df40398f8d289603f47bd8f8304ea0762039c05d1f12002c765845308aa3e447ca863b0355005602e8f89000a002c765803d002a0a1c12480731ef6512c229807480e7002c0ec8eca80bf001406a8900802b0014062805d1f123e4c01e81fd000e002c7658255002a3e0c31d8f9508aa1b444fa8f8d289605c40cc849f153d01760038f77000a002c228845f08ba3e34a25804b9f2a017c7c8403d83fa0014062800b1d96097412a80151f060a0c7c94015800a031407e92891f1a3e54228863b1f11000e00280c503fa097412a8727018603040058ecb00860cc47d9827f1f0e03947c14001800a030c060800b1d96010c000800d1efe000c12e800906620ce413f82791f063df40fe800f802603947c3400984ba002c76591eb0c15000e0038f7700163b2c0b78003000e0b447bb4003801a3dfc02580091f06001c7bb800501aa002c765805d242a00d4001803d007636ec7c38f7d064a01da006c00b1d96001c7bb816f001a003c3b5400d94820032007c78d000e3ddc021932f1e9d003600280d500163742004c0071eee001407c8f7b038e03540058ecb00ba4a12000c0071eee001406a800b1d963e140e980011f0603e47bd816900123dfc82a86468013001c7bb800b1d9600140008f8301f23dec0b4800d1f0a03544478f7d0076003c90b806f00122552007c00b1d96223c7be803b000a001c7bb80f91ef605a407e8f8d03a6035402e825d121e3e04521924b24850006006800b1d96000413a826900e63df40fe8f7e8003001406a800b1d9601740038f771f0a074c000923b249e21ac3b5800f1efe0cbc33c400f801a001c7bb8f8503a6002c765805d000a0354000886b0ed6003c7c38015006a00ec7be807783fa001406280c30182002c765804304b618840198fd1073a3e2c7c492511f2500560038f771f0a074c0058ecb00ba001406a8001245d003e0058ecb007a0052000c00d1f0a001c7bb80050186002c7658043011e024400080091f023e2c0078f7d03fe23a47c38073002a1dac3c6816f272101ce00280c500163b2c12e826904a63dfa00ac00501aa002c765804301ce01bca258014801f3e140058ecb000e3ddc0b7800b1d9600240038f7703a6001406a832900e500367c2800d001e3dfa039c1452406134a007c00f009702347bc8043035d003e19280071eee074c00280d500163b2c02e923b2446003c0038f77000a002c765804328963dec9658f4e801f001c7bb81d300163b2c192800f245a3e0a009c1fd1f65003e002800b1d96001c7bb832501f2078c7bd824913390036003822f067d001e002800b1d96001c07c8f7b02fa012c7bf800b1d9609b40258f7f001e4844009832525923e040068729000a001c07c8f7b01fa3e34062800b1d965d9c0ef81f309f608dc7c780b900ed018e27d840e8097002c7658005000e03e47bd8013066e3e1406f8f8103c6093cbb34013800e0034002800b1d96004c7bf81e30e4a012a009c04302ae001400380f9001a002c009800f100e001400380fd1f1a003426f845120220f7a025c04302ae003c4038005000e003426f80c500163b2c0f1888f0c423df401d804b0ef2229428481f31f120be41ef404b800a002c765800703c6188407e8f8d01f2003426f825d274e004e0d085031f11003e002800701f23dec00680d500163b2c021876b001e3dfc0f1872500263e3c27d91d50096229488c809e8097001400380fd1f1a03e47bd800d00263e3c27f8f910baa003c7bf87a101aa002c765817d03a1004e006800500163b2c003800f1efe078c392876b01f23dec06a80c30182010c0bf81b524fe3df47c3888f03fa0cd47d9400f8ed6002c765826d000a001c07c8f7b01aa002c765817d2529001e00680071f1214347c885031f1e002c7658f83001e3dfc0a687a51042004c7c684530ba2142a009c00d000e3e242868f910a063e3c7c1800b1d96001407d8f7b02fe072c2e983a8800f3e0c0078f7f0592002c7658269001a137c003876b100e4844808823900260f72003c00b1d963e0c0078f7f04d2001406a8043000e4aac0ab400780163b2c7c1800f1efe09a400684df000a035419280071f2213fc08b40078592002c7658269000a117402581cb1ef6512c41a8679000e4dec3dd404b800a035405a400f9f06003426f800501aa03040058ecb00ba010c00781570e520cdc19a8f85059609fc0258f8900c61dac7d88faf02fa3e447bd845d0676512c99580011069018e0258f8900163b2c7c18043001e055c13f83371f0a0b2c00684df000a035402e88071f26018c1038f8f24ea3e4422e833b2a91018e0218157001a1ca426f800b1d9618841248073220249d47c8404b80163b2c021800f02ae0cd400680050a0614247c7820b06f1003e7c1800d000a035406280c30182) (ReplayFast.packedGroup 6 0x9a41298d67056a017c32b82f11aae323cb3942b584b22b241ae8c3f06aa33b41418d6b04d2165412982b51acd0aee2d7827c84b30abc0f68258856b226c8ba836f0d1e0cfc1248d5e85630edc26a42598aa62e4c2f682590b0e3502154c94f0e650a9612282490d890a0e13485b304fb35042c38b9284ef153c98b427588ea1b1a134c27d04d2344c2c7828c84d309f4157853d295e0aa461f827504a6359c1348d6b054a147c1418d691f4a22343f896af1abe09dc5648b930b0e3504a9084af2166242415882f12b810ac60d1897712f233fc069925b06fe33b2157c2711a490aa61418d6904ee0d7456442a584d235ac1298d67050635a413a827d0a3e5abc6af86570a9e355c69295a70b1e344a146c54f1a490a0e2ad827c84ff0fb439284ad0a2509f65c985910b0e17946a08d2504f350744c893de84ef07b4a19427584e24f3469242718b222e4a134c26904e2156c6b4427184e23f5c676427184d20d542ae8ac884d325dc4bc89eb0bce17940f68fd7159233b413892f52be609a2138d56f04d30d546b441e383c61352132c38f0bd1094e129855d159246346b4930b0616564a129c49b04a6179212cd41d282a12bc4c880a484a7126c12c8d6904ca17843748253061630fa129c35d04a509964bb897903e617b2131c1ef0bd9097e1e68a6084b3156c12c918b1ad509668c8873f09361b8423a927684a75c3c5644247a84a124448683c30bfa088c027844a847f1bf418d81af2ee508f630794a303b908ee1a78dbc847308e476086931d8908e6346868f1d7d08de7618ec90d163b1a117c5f50d2618ba10ed3830af5086e2de9368841717e4a1242079c6e14c459241f98d1a568483941f58d0a19fc17386c883e73fb437441e5a76654b20f1c5e52306179a0eec317064502ce1a1834505d202ca0ecc28f05d2096a0e9c58d16e907460a98769017a5cec3c441cd8632220a0e4c5952b3d071e2dd84b527e506d6b9891d92e7106b610c88490fbe1bbc30741ab8bde1baca568680834f005437c88508247002c320411b8246046a0cec4ff02b9066637d831d0636576a0cac4af084a029426d40118bf200540a18f9903fe013c008418b8e3e16e40bfc6bd0ea105ee498817b02420494563417b961a047c69140ed81da02b20bcc68d2dad05d6351955082e3062c19f416d8e3e1d520b5c36712c105a614f9698829b043cadc414b83d247420a4c24506fe5cc20a3c671291e0da20a2c61726ce17ecadf414187ca1ca425683c907ee5cec87a91cf23aa00ca09fc54b25b904f67358eb4824709bc49f411b927e09b41308f288233181c00a4117adaa183a080c4790dad03e62a596e881e73c6c2ea8f7081d71a8c3a940e7860a3fca072d79d2c864f8450096a681c31a9c9a440df879e136a066c5f72d71030e1f680bf8492190a05ec0530092067205dc049045502e61f694d6816b00bc00f812e816302c40908123172902c65f0811f1a4d023ea88808f0a6214cc71540ab813201a417595e4800b00147e98fc1056a3f3204fcc7f06ae34da047d511011e39d2048c48f0895023ea88852f1c69023604691610da244ca046c6cf0da644e203bc07716762c4c2908b2280ef01dcace8b0880ef14b4ab6407586b22b2a039c6f50dfa0d0a037cb1306ae31e202fcd5f0ca2359a009c0690025017627e84710b8d01662578703282a136c28f804b875e42d2021c31704323cdc14f955903760c8a01ec4ad1e4900ee37993e8806b0a7c6484015884a1a12008c0a9018a03c48da82ae801f301c2c8858d1c990036735874280171bec3798340801305e40b9818302f5001e17680d2800b001488b82b921c1001615d82b721b5000e36086c908de1a12000c0071eee003c496800f064a00347bf80071eee00040028003111e3df43cc8f810612243a001c00f064a00347bf8009000e3ddc0058ecb00063dec0b48001017a001406a8f8301fe0b3416380151f2a3e047c48f9322da1cec31086391f164e74a698f0e801f001c7bb800b1d96000c7bd8169000a0354021800f1f063e4c15884cc801f00347bf8001000e3ddc00280c30182002c765804303c600447c280351f021e641698f7d1f2a223c0fe82870c720cc40074035801a3dfc00480071eee002c76580031ef605a400280d5008608140d78f7925d600d401d8f7d050e088a008c00501fa3e340068f7f0012001c7bb800b1d96000c7bd8169000202f405c80d505b248dc7ca806f0ed600449d44009801628f2001c001000a002c76580f91f060b241658f7f1f0a00f4004827500063df201ec001000a03e47c182cb1f0a0b1c7c082cd1f2a0b247bf80bd0172001c7bb800b1d9600547c4803d0ed6441426f81ad09e23e3c1528f90807b00140058ecb000e3ddc06a8174802b00041658f85058e3e041668f9505923dfc05e80b9000e3ddc00280d5018e03040058ecb008618ec8bc833106725b240b784df1f6244143b54001800e3ddc00280d500163b2c00080bb007a0054039944a807b01d47c1800b1d9609a401e8f7e802b00040058075000a03fc0258f8b1ef601747c480071eee031476580151efe016424e80bf01563e52025c0071eee002c22d8459009500560038f7700163b2c0b480751f060054000805d1f12001406a80771efa07f4a248f931f2a0b9402f4077800e3ddc0058ecb02d2)))) (q (q (ReplayFast.packedGroup 6 0x4f9a324c0171401191e00b92c28c7b005c9d2463b802e464a31cc017237918de00b919481a7005c0694635802e45da019c017006518c600b916e8c5f005c8b8457b8b6620e4b95857a8c5317c438891fe8c4b17bc8a14623802e1c7c0c5979e8c430dbc4cf460b80a202a400f91988ae715cca4442ff84920bfa2b9c573109d03ae00b86a30dc20cb47ff928f0cfe4d4c37980ea8c0b00b4b65454981420694a4d451992c60eb41afc01725e50c4e35990ea820351440804235884a4fcc2bd84bd035d01ae2d985e680d30eec26a4067849e5c4202dcc9306b630ea012c0fd2499008e88e8158804304bc26b4017802e08d439e4017802e0084012812f06be1524012806b00d2019c02d88b513ee535416488a90e52008c28f851880b7005c0108025025e0d6c012805b00d2019c3108ef10626255a2a4c0170042009409786050c46005c0108025025e01a4033862529aa0b2445480230a3e135c2a4402380d2019c011833f06de016c185802500d654ac305462593ee22d2311c01700420094097835f9302009446f805b00d2019c778838d067e0d7a302c05b071e3bc2276c5b30ea10c4e1c6833e8047008c012862312750196b25861280b7008c02d84ed1239016e312802306b60d3c2768628804b1814189802500b60192314c921115e535430280248c4b008c276893a8c4724741ad88ae8c430d541a788b48c17237c46d88e32b4a2352032c0670a9625aa011c25d00d2019400b80230446046a303c55b239118162ae806700ca07b40cf45498a92231c29188c28c03047411e45e1825e1bf426b405b8a7e4442012c02500d6019c02d854b29be553a2a4c5310a56277a11ac5610a92156c11a4481890243e22eec68b0dad176e8a186f927e517662f8864b0c19175e257940c8bab211c42787ef0fa21f9402140cf8df61bdc37e86452d8a033a0efc67f0d0a0b9c0ef45d3879a53fa2e8c4132c4517162ab8a3a89a35cb426882ca8b5b17f40fe86188b574f64bc693928b53331c667852319951696a0c9712836f06dc4b945758d9e1b5489b41b7926607040db8f9c898f34b42638d3a8ae71f4415e43b38142000219ac33502a613141d9456d8ade11b4bab456b9222244c346891a811f1ca428c94e30dfa023a278c4f1234115a62a784dc896f45bc26d408f896e3c8a03bc08f00ed136619484d8898b1bfc25dc4bd097600ca1f3c3e7098a00ca2b2c03f0382406a292c5230a5a31ea28ec39f078616642164511830e142e08481588a0b4344864862b21791406087952c87bb17e41ee81f489f7126c20344f98eaa179c18f85e489eb162c2c9905689df07ac07f44eb9c663ac473f85211cc5139e1ad8d5889cb0d6cb8f44d39d523aaa1ccc399179e163470844cd812e55720ced27505ae0672263cd530b4234ba25fc6050c0e0ca2241d5ab277e5a62240c32b20fd11fe25a851688fb164c57842b7800240bc15b903488d757842c8858f17a111562138454816302c454181251595118681590330da640b222fc45f08c22b942918ad688c314942988da288bf2b546c6852b1b310a86150800088b759e46574459a2be1b448984457997a32b41a68ab288ab16c42bd44518ea63c2c3aa4237847208da217c4950dd2111c0778050836306c44f84051888e0144221427984f24f7c2ab842d016a10ba226c55d09365c3c0f985e4884710949cf441b896604ba20ccf250df24fea20bc3c103290ff62ab942287bf155ca0f410d8a96054c0cd862d07be021401684b9021a04fcba643f98d4255aa1f7c1530a010f96200862c87c300bc00f813687bf054c0cd862d008e04da1eec6b7273d06ee064973b07b906a60dd81a887bb1ca48fd89b487b710040cf43d9895a13521dac3b52002048408f8d28876b2c4c542812515990eae1ad8b3c8753373c2c68bb0874b379c2c68bbe8733162c2c98c04872b2f942c68e4e872716245c64387870e430436890cc870f1b5436790c686fb1bec18e95da86f30de4446436586ca017a1bdc15129c50de63f8836a86eb16bcafd4365977a04946ed4363896a16eca97872128fd0cf69c38138867716fca26433389561684279432f9cd63a5a194c12b025a00ca18fc0fb25e908be385822e827f1c9409f40b784d602da182c70d2c150bee21190f281b7036c17d41cf83da269a0d4c1cf035109c62ab827085fb18ec17e43018e9e323a17fc5ff1df9080e101896685f3150476f42f38e4a131a172c53f27ad0b5639682d485c71c8480b42db895a384a16cc06513450b5e18e9744854f018415342d58e0639f2169c34f2e4d0b462e596da859f0c6cb2e42cb80a6471a02ac12f02660154a0e42c98dea54fa163c48d0d560facaf542c5891e5ad2123ca23048d0aee12a820d21bd0ad61878f9e855f1aa4aa8428d8b7a4dca141c411263e103a13ec4a52b1201ca138c12d0792136202fc05f1a9a16345c942698bee535c31f82eb04e9017e02f918d1ad109662f7860c84a726649a384d680bf09a412985e104b2017c138818504fa50541574271857609a212cc2591592094c0f7826906aa33b44bb89790a5614c46998d250b6a527c2569555076e034c709837f1c3e26d2129c2591592094c02f873102e6060482f425384b209a4129827d0b5e05641388109282a3492129c2710519017e12c8ac906ba30fc1aa8ced0506) (q (ReplayFast.packedGroup 6 0x17432d8657094e075439682ff0cb6195c0f6970b16d6164c63444a780ba195c3cd8d350f36180c02e86570e4e0924565852b0f3e07543d687951a8613cc6b78381094e2874a0547ad8b22349a3cdc35b0f35129eb7782490e4e02241c084a7143a33cc165419d84921c9c1c08fd705e2002c0ce479b8c06017432b879f0e4e07542c88b110f2a161c59644f389561c9c3cd85a10df613ca3cfc05d0cae2e54301805d0cae1e761ad8a828c07075430180890f6e1e72272c4e516911e2e1ad8b4883ab0174326865703aa3a9402e86570c9a163460a46b59fae11d4aa845a787023f5caa883910f6611d417080d285ff1eb454f41d580ba195c0ea87850b1a0bfa101c35b1621075617f81d500ba196c32b858d1915075604487270492021414a89bb03aa1ad437d82030b4e0fac05f807108150bfe02e865b0cae2dac02e865705fe2a0c1ad8b948f0b353c1ad8b3889e71c0c393952b0c820f5c34484f3105e4532273c4e71ce614ac59c44e78a66149c59044a784920224273829485ff0924393805d0cae02243c98c0517da075460e86b50df21bec366800b068a09c41b7813b1d6e2f820eac2ff0f150176396805d0f3e07543c28695094e1eae2a187c0800f07ac00347858f5607560ea87c30ca21e123e1c79f00ba1cb40ea85430d2a1f0604281ed0c59023e0aa808e8f7b16dc27c427587da1ca404482492dde1e3c06196fb0bfe5dfcad4803304ea01f4170840d0527015c14947bb8b5e58023dcc153011204fc1f686f92b6e54ac2da825101a618d404089928f3f1e7c253872d0f721a541f1805c8d3f02140448793052a1a7c01983a708191ee63cf87ab8f56129a3dbc18b0e951eae3d5805c8f3f19440ea872d0d2a01743c283e3811207b42ae86030c6a4fc4b0b938f26e20f8c98f460386fe0c0c06b41d58cba017439680890f3e062c0ea838101a607bc3a586030f670c241c8474b8aba18d43a5479f8cba0174396879f0f56180a3d6c35b28611eae044812383da157409187a18c6a17b2091c37f04a2048c1c8479f80ba1e7c3d587a10f5a161c69e47ad86b6161c59447ab8e4e1e543d4c7a10f52164469047a98b221e9e1ad8b0a8f4b14ac2918b0a8f432e3c1ad8a7c8f3f01743cec72704921e4c0f680892dde1ad42ae80850df20a5416581a08f3716842558341068a0dbc09d8eb88f330edc19447978b22160c5fa41238e4e048a3cac54f283e505402a810b2e5a17fc1d6412385be0b840914793863a5dea35ec6bf0d7a034a301d43106b62a62179c24905e61c9c044878f07da030c37d85ff0c06002c180853708d2500c8ce807d052a1a7c205478d96360d6c698477dac5e4c6235ac08513760c0c12486b50f05139e3c396ef04921c9c03e80830cc60d041a2838526c10176273865d00ba1df42c68c868f0f0fac35e80be80bb1e1c12484e700ba1e345dd8c0d0f16304c5c7868d06b60c5c53e808513760c0c5bd8783053e17bc005836f028d1e362c68d4906b62ccc70685910b0e39141ef8e828f071c9c32087832a551e2eb7782490e4e02241c08fd72aa24d947aa82f1068228746798475234a198c06990d5014e57523c3c4e70ca23a64328878a8f0b2cfc1ad8d5489cf139c607478387d61b1a273c58d1d39129e2738b4080bb1e1402e858d0ef901763c386510f0a1cbc398878d0f06302c60987270bfe09243c786412a562fac34483d70b360c14450882d066613cc2c58bf5094a129c5e493f317b60174a0f479185ae5d4a3c7c2492c291e3632882ff0f17163460547838b1a1e1235ac727049226ec32083030d6a1e0a3c4c24522fa000e00186808f0f1e142c68c0e8f0702243c182968f0b022474e865d0ca2321c74c82490e4e17fc32086b50d6e35241ad8b33010a26ec3c1c30901a51dfe746859117fd1df6607865d16cd078e25681e287b314f41ec41e3a93e14f40f1447f8b5e11fa3bcc4950bd91dd614f958486d70dc48b987ef238a16541b581a32a411dc614f81788edf1a34b89476d8d6a1adc069467d861e4702146c723051a18e433e4065875e01923b5c7210b761d523b0c29b00291d7e184830301a51d761c0955100e20e423adca090ea51d6642388612dad1d2e7ad80d289f313e43a84741895e505439dd38710711ce6a0a85b30e6b299402a471b8dfa168a38bc023067d1c4606f80328def037c33146ef8b7e034a228c38d08a11b561c086870ced05fe39085bf02fd13c67b6816f210d07561c293648207075408184f08b570b8c2d546d181de02b219ad6cf0889005e00b833489a3005c26844b7802e12da266c0170999023e00b808e898b005c26243e7802e0f9a25dc017097513e600b84f889b3005c26c44bf802e12fa165c0170595114600b84508653005c194444d802e11320ddc01703750df600b837c83a3005c0e8423f802e08fa18fc017063d07ce00b81f28d9f005cafb4141802e05020ccc0170331053600b814c8d9b005ca8f46ad802e5bf2070c01701c116ae00b85aa8d4f005c914469f802e3eca34ec01711d101c600b8070800f005c003469b802e26d234cc0171d651a5e00b93e08d23005c434467d802e3b8233dc0172f3d19e600b86ac8cef005cbc64671802e5e6a336c0172f2d19a600b93dc8ccf005c9ec40e5802e0392332c0172e11198e00b973a8cc3005c957465f802e) (ReplayFast.packedGroup 6 0x63c3cd80e30276022413483cb0772198c2fb87270f2201740c7879b01c61cb409d8563081e2654ad387270bee09a41e580890772198c12784c50a364fd42658699006604542e1972d02ca0f9c19280390012486209dc18f00ba1e6c07184cb04d217dc393813b10361862265ce330cba1494279413b80ba17dc39386df0c82204c35b8269031e1e6c1e580890772198ca6b9381094a1a241fa83eb07ae0ebc07195a7068a287409d93610e5e0dbc0f4838903423cbc08e84cb0e8a3852409c05d031e09a41e580890772198c36f872729ae17dc32083eb0a6e56b236fc05d04d20f2c12782230c07539402e426994c20172071c5f70e4e02241f694d7049e038c324882d04d2500a071c6030c3500e62e180090dbe3d3485b90851ed6456c01c80e306b24baa3dfc5f70e4e16b4033847329ad1e6e02e85f70e4e539430b81070796535c1278222831f063c24d930b2bce0ad43cd826588ea09923cdd26f0112034a1e9c3292f310bce00d83d310260b1ebba80890c2e1be437982f2850f002c30b418f80ba063c16383c70112039400d96430c620a1c0a7881509b50a1e02e818f27d21bcc1e3861f01120b1c072966d005e0664aaa879b068a0a1c93586e50f7e102a3cdc18f00ba02240cc93e90de61e6c1a1482d8bf25cca414c0890c92209e34b86169043208427248258e5217e49b386ff07965cf49388ef308de1a02411c089033202ca410c7bf0dc1207e0aa80b289b30f1c2ab84d88f8b187c30c83cb10190b1e163805d0f8a0f1c0c7c05d0e5a063caf1480d811220340a786968f8b0ad404481990c2e187c37c86f30bfa20343bb88110f360dfc9b086e108e6102a163c05d058e0ad43e2481d9baa149c6ec481b87ee49aca6b48199c9e149c71b42d99fbe2f620c7ca23031e509437986f90786124448695a701120664059881905b21ddc20842d985b2158a40cc8150ba50b66a1285fb0de61be40aa850305b2560a0c7d4250bf61bcc37c83c309222434044818f082249ac3c982d8831f509448695a7011220342a594250bfa17ec24895a70786053c0c780332b06013c40bc90308892056084812f00a6204a26cd7750112185c37c85fd09b1203637d880c9027022430f861907a61a5a408c34104aa5ce418386e2901f0f34a108f24901b1bcc404480baba21b82404c345068616b4ba54807ad46171a401c0892eea0f342e986170bfa0ca2244c4990912034a3f5d5f90fd610ba3d2c7a51fd238b2400c9c1008a10423ffc7ff1c5e14ac58647ff8a62148c58e47fd8b1e2f2a3fdc5810b1238ea3fcc5890b1637d23fbd2e907821fb6481966308951fae344934e8f33155ca0a879928391f76599852d16151f0e02a94148f831fac706433186b62d320c2c5931be501760c2805d087a01740c287c106620224226433983da5c3a0c2c05d030a0ce418586e901121e6a0c2c18500ba0ce418583910dd203ec0f846df898e411a336c63d07210ce63e081850663016c326865b063f30f41ad8a9a830b1f0c02e8331030a0dfc19c830b063e1e7c23983378aae585a18fc08908d20c7c06980f713de0a5c19b8241032e04b41154339830a0cc43e187c100ba02243cd879f08ea11bc97493df0fda38320c2c3310f861f0402e80890ff206d42ab81850dd20c3c333805d0f860cc43e087f9036a155c0c286e9011218e423792e90fb9061636f83910cda0bac50e833f030a135a198c7c30f82017404487fb0f361e7c063847308de1fdc1858a23010a0a5c205829906620ce44fe80128ff71f0c02e87c101121fe43fd86e9061e18e423787f78fee014470647fb8922578a3fcc30b072219b47f882eb02e119b604486e90cda0e42236c46d2a411fde326865b2dc21fbe2c48c748fdb193432d96e10b02320a3e1c05d0f861b823f5c64d0cb65b842c58c668fbb3834326865b09ea319a3eccd4906b2321a3e1c08900ba1b8c183849e8f831f0c3e0805c8faf154ca08479f81121e7a236c46d0fab12bc05247d3a70e54823e2c0890c723d9406947c380ba022493786e90dc20c3c355c6ab01a51f062468089093e18e47b244c79e9a0d6c26347b989ca0fac2e447b78d421b82128c72704a11e6e1bf849e84a30d041a182512621016e396879b06ba016a3cfc6390dd1016e02d8a988f3741645624787870a127a3becb650cb62ffa356c6310d3113de1e48411008e1372265c89f114220a441684cb09ee31b2301d26b0815127e246849f01a513ce636852718e105968b38f6f2112412c0b28f4c89cb103cae9920e8777139426b84d507760ca2272c4b10c620ca41e784dc80430bfc01044a78b0616246f143938b2616145eb42ff9b42135a0f9c089092a57ec0f9877885e70b2c26d429385262af42958d1a8527148c2988abe840f081c291852b16290756257877c827f16441c9405d80ba193432b813f03aa1cb434a84e504eb02240a9854b010a05240a5862d01a60fa4adb863d2c2d06761208296827f017432b819d0cb604fc0ea872d0f720bfa0f0c3b7006504fe02e86570cb606740ea872d05fe0fb439481530a9604fcadb94e3096a01cca99863e833b07540f082f30a9606720f0c78f0df209241f681e10186022413a977f0f0e1afc35680d300fa574c20680fd0525075602e872d03aa129c34a83e32e3e193432b878a84c718d413180d2894f))) (q (ReplayFast.packedGroup 6 0x1e6a031c0070702022402e806305c6022402e81b507960ee434d41b580c601740038381011206d4171c15501c906d639180890c3e087c07ac37d0685018e003948501ea01740da83c301120f2c1dc86630dbe018c1fa80070e460e047eb82e30eb6143427f80c501c61392171c72307024e4c3ad82eb069106d607a806307ea001c02e93670e460e047eb93930eb60314175861f036a0d2428684ff28b610320dac6fb0c2d03d61fa80f5000d02ce37d80b281eb0e040da939280c70fd4003872300ba022417180670332034c24f8f9f061a03d425083cb101202240aa86972b9a142403144a18c2e104420586f90a06208a1fac0070e46017404485f707da5ccca6b824f0c922982058c6cf09421ba2033c3850d621dea003c05d031e001c03380b1078e4d9c13a83f50ca20a2429bcd4b0b1a2e42144c3c70a9e0a221fac05d00ce063c0588b951d9e0f8e2c68d4e81630d6c05842898112187c1f184d4816302c4144865100ce001c0c7805d078e4d9c13a839d07ea29fa222c59315f50fd63288ecf0b1a2cd2144c05d05124d9c1e3806685130d6c14443e7a7fa187c1f1c4b1074312cc01c428980ba001c033818f074202c41ce8a83073a164c57f8b4916aa0a242c68b38873b0f1c0428557210217ec30b40b187ce019e003818f01620fd40338d270ca21114691406780ba0fd49b380b107c619441ce800700ba019c1fa444580ce01721fac0b1000e063c02e83f50ca2111413a8d22888b0fd432880b1074216445c843f58162063c69383e3831e02c42c88b94873b0f0c2c78d1081630d6c0584345853e3cdc9bc8672816320341a286510162001c02e844526ce0e741f18b0c873b4f0c11096430bf24d9c04487270492535c1fa839d0cc61a7c26295a7160e16145784445901a0d1432883a1161a001c058805d088a0f8e1e18df50b160f8c72344458ca22c34328808500ba02241f18e470ff2243430b85372c860df411086f306fe1112406c345101a205402e93670ca20f0c2c785911795205602e800700cf17e49b387270492535c1ce82d700cd20361a283a10162001c406865107c6164453f48138a4639ba406c345074219443e2c5890b22300229bc0890c2e03940a7965a84eb59cc393824929ae11cc29b8274868b01741a29367031e1f141e187ef9bf2164c5f047c5868a01749b3818f07861efe2c78591179d0d161ad818f074202c400383450f7e0f8c58847bf831e001c3df83e316a91efe3df818f000e0174144858f07c62bfa144c90d058a0f0c24784131206185c205808505122d3c005836f2c551efe0c7800707c62d221a2c18f068a1cbe725858d17c10d160c783450b122ce21a2c18f01620e841a2872e8f17022437d831d0c92186a1a2c007010a0174044890d0786590c1be80e50442185c0a786f3068a0914222c6610816240cb648445018e02a21d0c007031e017439382492ce6535c2398537000e0174393824904eb022479340b1874201740038511016209d43288d228743017400383a10f7e02c42a1878b0f8a588213ac18f0162349c02e818f000e0e843df858f0b06150c3c587c51c1102c61ad805d031e001c28883a1016219443df82750d822d345a3868d0a861cc4099817b20951e2e39480890d6f1adc072815508fd02c6003805d031e0e843df82750a221b043c5873101611f169c595d50f7502c61ad8b1116aa2d3c3498543026602c482547bf80ba001c0c785110f7e1f143288d4b0b12348a3e2cd270b12353a3dfc00700ba09d428887bf0ca20d6c586858916691efe0c7827506b62ce42c48b108f071fe4707858f1c8d1cbe3978e4b0b1637e2397c5892d6d1a767fd8e4b0a662c421d0c729011217e49e19367105a590c0efc0390d3a0e840ef427584ea001a288c5f70f1d019e04494e50073590c1108032800f017401c800707ce019c52c83c70a9e4ff430f803b0dfa12c4840926b0a220d12292c63107a50f9e51c805c800f063c292865d0caa001c1f346df904a4f0a35bc3c3091e0b149b3813ba352101a003c525031e001c09d4525831e019c3cd85250d6e019c01c805d0aba1cbc36f85fb0c2a1e0c840807b10191e0e02e85fd2e991b7e02e861700721e0c2ae81ed0dbd1e0e0f2872f80ce1f1402e46df924a068235bc05d011206622b7c37f067d05960f681a080cf180c02e8a6100ae063c0038223011229841dc80570cc6569c2fb87270b5a05941a288250045001e301803900ba063c0448a610772015c33195a70bee1c9c11185ad00ce1efc0b294d706825cf41f99381000e10ac2b7938e8a3731842c98b608997163c5af41658e4e093c033878305da0d0201cc18f0072132c39786df02ca00e402e86b700920f1c28d452586b614923cdcc3d0ca23102397c6df00ba063c01c81650e5e04ec35bc05d0072063c1e38a390f36149435b940906b6595235bc03900ba1adc30b479b8c2e1adc2e9472f878e02242ab81d10ed2420236fc05d1156059235bc6f30df61be428580b28a4b2a6c3288a9e8a37203430b44f38cc2205c2054165831e00e40b244cb8cba19541f3c3591ac105960b2865d0caa395c2c48ea482cb059432887ef19110596645858918ed04ee32e835d00e9038e06280d1094500e602e966d0e4e063c02e8269079604ec01c920f07ee206c06280c72a4e4f0c363403980ba) (q (ReplayFast.packedGroup 6 0x9e49fe8a392acd217eaeb80b905d61e7a421c52d0a4634ba138c00704e2195c421848f10bb21745c7858d1a9121761a7885b9b5a16345d2484384e2195cb188007069e20ee6c08593174909c6073872d107609c442194309077039c003848f0ad315a441d96ea8ad320ec6d7427190b6039c1cc84d90a9e15a4257941504e2029242dc0e710b6123c397485b90ba0d3c42d8d1490bb001c5d585931b0d216e2c98b9490b35a346204853ae3e3562421c0e7069e001c6db865b18ad20fe1a78c508d7f195cb27466d811218d435f936505d219b432186f907e64ff241ec48f0b6609e241dc58d17560d3c5ca472f8e5e16242c88c0490534db49ea92d690331c1c3848d9c8f830684084819e8f1729f42c98af88ad3021403e840127fa106c2b44279a7be118c13c41858f16061432b87ee8f171efc32b878a8f3f11a4363466d8c8655c432083f32e39186e1e4805309b912de31882b1025e00cc1db84b68563155c26b855705620ca227cc7090e0a36d2246c52d0a4e38c2132c8190a5a5be209dc9cf052d039e414861b04ca0224185848d02764fa415a86e901ce1bcc33b866d0cf5123624686af0dc904ee003813b09f2186e132861b2d561e7a30dc8290f824fa41e385fd0c36187a3e0c13b10521df43e0482984ca5aac3cf88288a6b14d4313883592b628fc4cb9090905f1e2c0c248139026391a3cfc49b0f3d14e638285389053578c13284912d561e7a412cadb0a623642138d5d513221032132c13b04e2126c37495e704ca49da0c2c18517b5202e38c8bdc84e320bc13844f98d8613e23fbc35b15f513e6003964f0c9a1fdc1a784f88fef001cb27864d21f60d6c675477d89224d343fb42718efa20941e3861f27d217f437c813b04e1186e179822284e3001c11182712af2186c4148c2c8efb04ec412877d0922202c97447dd93ce1f72361c0850d8520be185800702760ad49ff86e908d25d2418586c3072202140f846c386160a6414b86c305d61b8a412c8252bc520a6003865506b233aa412c13b09224c143709277061e208e237805087470e8c616481bad66347c2c78d0c901b20342c685931afd205e40b8be50b1e2f4a40bc5910b2637f240acad50b2229ba009c0131b2216345ce477d9c1a196c3be88018b1a162c5af477d9c1a196c3be859318c91e2e2c8858f17911dfe28d86ab86a6132a0f0d19715a504ee09d877f10021e2c355963281f302140448725095a0fb487a827101f25bec0f0480d9736162c5d1478b82761dfc400880d04ba001c355878b09ea5762406c8010efe04ec1a785930b1a001c6bf86ab8616022424d87812ef21b940f786aa9013155ca0e48018efe1dea3fcc34f0a351e6e185894c8f171aa450d808906160e0c3c3c49f0dc91dfe511813b827659b4ad3877b800e1bfe28d86ff0ef60d3c5c3477b8b260d3c68346ff8b22163c1a78b848a37146c6bd85931739146e2c8858f1735132e28d85910995180e1a78c2281731c9405c413b8276196c1a986028d3f3a343bf8e448c07001c5d285910b1a161c2c986031b5a369c0f98d80827704ec34f41f38a9e507a09dc1f302760d3c36fcb5b0b2630c20f9c34f16b616442c68c330a9e30e209dc1f30276017602e88c118e11a7e0038b5d0b2216342c98603189e311c2a7813b89220f04974941f02751a6e10c80a11f7d19cea9c88008c370d3c1a983a28c07001c6c9865b189116de5b4859318cd169e2c996408a731c1c3848d9e83c716bc0f1450986b62b7a27fc34f1b2913e61aa8ac689b313645e7858517f113662c985871c111286250834f2de51286677842b86b62b8a1fac05f1956340401a8d6e877b164c2c38d7c84d309a41a783a386aa2a2a134cc2d06b62a320fecbf50b0a2f220efc5871c0d04c6381874481eb04cc00040b1a6da16dca57867680c70494000405d8b2216245b240178b22162460440138b22581a003c05d002e4fac02e8007002e018c0448013051202c410f822104d217dcb7786ac8163017400b83c700260a2400380632d5209a2031c01709b2017200bc0070e4601740448013002e17e49e193672c86018c18e86ff022a04c2031c5f903bd005e0098063000e017400b83a3016207f410f87230d6a0e04aa880f5054a0d220fec00700260e8c05881fd07021c8c3aa87530eb616e415285388747005c0fe801304d2001a1a4c00b004503d6391808901e909a6391808907023f5c134875b06160b4633686e884d303140f885a6841b0b44b14858319a102c6391808900ce25d405880d2802f004c0fe800700ba005c110821f041a1c8c04486b50702554413482a50f261922106c72301120664414814f0f260d0c10687870dd1005e0098063000e1c8c02e80170692053c1c0965a869302240724017810a0a54120878b129a022430d86ff0796005c1d18073097640fc1c69576850f0ef430b41fd8c06001c009805d0e4609242fb808905ae5bbc01c418f8b324cd435c842a8027001c1c080130692063c003872301121da4111866303fa0d020c7c057031e001c02e8269a6ce1c8caa8875b05d60a1a009c089000e0d24134805700ba0ee433187232766004a1a4c00707020d221bec74b0b7213e21a4c05d031e180c003861f079602241dc866327861c8caa8875b061b0bac1a0401380260d02171c13f170e163468f41b5ad12) (ReplayFast.packedGroup 6 0x24b64928390837306e42b546839ee209b488742e785ce0ab21afc6810d0602641af492783de199a06cc0d92411249606281f08b4b1694a444921a2d644a4335915682533c6c0948eda923b11648b491350da6457248dc29f199924462c8858317f503ee07d84a2921f0b84362490b8e52151c0a9847e87cf0f1c1f349039bfe161c5e140f181e22ee21c9c58b0b0a164c5f940f1879a4364adf804f0152031c0788431236d0bce1c982f3178124065ba8593197d13ee26a84e123ba13ea45ccbb50b0e377a437c8b90b2621ba2bdc57b0b2616145bb457b96e6161c66044ed8e4616cc276821d08de10b42bd802f035d23ee5cc85871a8d23c64788b8b0b062e1a478c5910b0e3472476cb990b2234aa474cb630b062d82473c84910c641cc9e9971291c738b42c88bea91030f0444048df8b0e16145e348db98ca164c5b248d79802161c74248d596ca161c64048cf85f6198a466cba30b0e3692465c8dd17724fec454c12b025a1a5a41fc83f0b121644601460b823a22a21bac5470ef212541ba95fb03d6182c20e48c792c6278a461ce830b0e2ffa460c55d2b4e0f0c162848f0122240c3d8840891732e142c28b8a916b2fa42c58bc29087210c68d85271a3d22be5ca85871a851b3e36786e691530ebca0448a5920610220cdc55d033522861b89586913b12bcba395209133161c57a489794f21614539489590ea29b2448ca750a4629da447c58d0b222c22444ca7b0a4e29da443cabd0a5a2b0a442c29f0d265b5a3b2c68d28a6561cb3d87650dad096e16e825a83c316440f04883893e1ba2440c48f27fa110c79a93ca90ff0ef45cd8585174121d62c38ac090db21b45e247bd8e421ef2199c70d0665197e143865e8f33258c3cc433b8e420cea143c5fb050d21ce25896f6889f113c4af423f863a08fa15dc2dd05751ffe88a89f08cab1ffc51a41fb8caa07ea437c5871a150b6616c852d0a4e2f5242ecafd0b262a0242cc7d5085a4e1c2364853af0224a227ec4fd0ea11c9639283ed095a14fcb90483f9c9216345ef483d9d5e162473048379ca61624750482597fa16042c38c0890172f542c38e28900716042c68bf48f8b1f142c8858317411f166c78587173910ae2158e9a8f3b2dc42c68cb4894f147c2f68076841b08343ce8e87053e129a3cec79d053e375c2c08dd88f3b38f4724466d975216446cb45bf996616445b8427186a609c22bad3930b7e19da22cc57508b119761ad8ad28ba72b6c2b4c35b19cd1426b81970689ff39b42c68bea89ef2ccc2c68a7c8857163460643a3977616346f242fd97d6164c70142898a86142213fcaf10a5637b2138d5c519dd080e2ae848f0ba507f64c48ae282b7056c41b84b309ad06d62a7941d283e12bc3788f51076e10b2073c53f04fd02be05781fd000e06d407386512d25039e05780e7000e5a420fec0e7015e07f400381b510b219741d141b5836a09c40ef41fd836a07f405795a7051221a20fec0af036a09c400381fd0cae33a40ef961e83fb02bc07381b504e2001c67796f303bf1574a08418583fa05de2c981de815f001c0c286510cba05dc4788177030a195c32880af036a001c144907682ef061432b80af036a153c13884f7000e080cb288a590bee00ec0bb4185869e001c0c28203815e06d42a78271282102be00380af0406194427f8591174d0616073842a815f039c0c295a7015e1efc32e84ca83c3163c53940af830a569c06680af000e0bf4b23813306b641bc1a781e100010bf604281b50aba061406681ed02ca1f0409b40cd844203320c2c0070406195cb2781b501ce0b1c0c24203836a039c17e82030f39142625a85af2be9080e2c8820285fb1efc163c1ed2e1506d617e8271058e14241e385690ca2039c003866d036a33ac1aa84d9158d19b6163966d0a130bf416385690cae09c407380070e5a3524674943106aa2b1426c83c1066f162c68742fd858e15a432e865104e2001c19b82fd11e20f1c26c8508866f0b1cb3682fd800e0b1c2b486570cba09c417e83c12c9e136441f42fd800e15a432b865d107e1cc400382c70ad2195c138957306b60bf418480ad069e36b465b8d8115ba028423c85571fb90bf632b80e7000e0d3c6d68d8115ba11e42ab8337010a116417e82968ba70f0c9f845b7904a14b42998ad48ad3039c003856889b3155c9f8423b8476214a138c0e704e2174c401848f107a19b426c86510cba1f1414485b69007174c07380070ad2194432e865710ba200cb1995a70a6d200e003880b0b4e0d6c4378803069e2b7a437ca390b6e0e7457d480b800e569c3fec34f10191f1632b865104e2174c336883d01ce123c3968e170b0a3a3a11dc00704761934ade45d3800e0b1c24786fe85e7161c6f742c781ce578c3e2872f2b4e195c34f4279800e36dc3268dbc84e3039c003827104f2123c24995a7121a0f0c30b8dc10bde17ec3e285d310060b1c17980a92b7e112453284130b2a15a432887fd00be3594acc8fb48ffb001c284c34f0a111f1639786510ef71f14723858d17b909e613880e70ef609e426c865d0ffa202c5af8bc5051221b62c08bc6901716142c58bf305122d8a3fec5930b0e1634702828918c51c6640587190ff921a64348b870b1e2e12434c5910b26341a3f7c7ef17be163c5e647ef8b22164c6fb47bf8f7e1fba13cc3c7095e))))) (q (q (q (ReplayFast.packedGroup 6 0xe4c43643978b02237a034c4b100d1094618e82508283050417c432d872e113a068c0d107b90c3e39a9414860f1c84b7240eb81d60cb43518307061e1a9c37045a5853e33ea20ac05f0e82105410a8c310b0a30da20ac7590b4a0a7c67a841519f11d066508585194901ae28f874100d51fe61c789f08f7f193447a47af8b1a2e3a3b1cb6f0b26328227dd41d09f513be24e808109dd1a6687f94ba8cff151caf744ed893641f225cc963095e1a620aac72902aa12e4b6344738b62109c9ef443f895a15049e744379a12164c5c443d5823a27321d6d3310ada19fa166c54f0f4102ce37c80b2808322ac02042b98eb6243c49640418082578a0b5c1370341010645594e502d60e24020427f90621e82020c7f927860ae428f816b06fe0e0413f8133086e1b044db8609045a07ec12e82910ce6001495e843f1fee413c0009031204e40dc0b982cd00821ebc3b18ab486432a7402f427f83da0434a0885e70f42122c04a85c9075a18620b5c9ef29ca0ae49e187f90e5a11cc0b58a170e5a1fe49e182b908e61b0428f83d5026626dc434881712ca413c19090e882d70ae49e187f901ae05aca4284ed162e161413f416b8ff2035c09982b90a3e4f0c4db87bf04ba0a6433982912372186430f80052cb6100421f8571000240dc81890452012409c81c80dd02d51efe15c87f90e5a4f0c0fd84738a3e186498582b5061610dc2fd83d5290a208215cc9ef05720e2415c93c30ff211cc3df95510d6a0b84a7286c48f7f0ae49e189b705de1efa239c2b90ff2539430c90df06161bec3798810886f539421b82b50936579c239927687ab07b4a08861f080228040b242b98572157426583d505310ae69e189b705724f0c3fc8859045a0dfc0f689ab0f423f2c4a4858f128d216606b89b727860ae626582910ce646e415c410d83da04321cfcf51282a50741cf88588fff12bc3ff47bf8fde1efca298816942f1c8caa882e10eb5285630c82bb00150ae6099912521ce3f8c82482b9087d284e2be88570af128462f485ed0a7a5c32265d78509960d740f04a0f89960d644344801ac660d644004a0d8aa65e2c3eb8f51256d282e25685410e52054cb63417182e20a3a0acccf302b20cfa504c5bb1fad27de8dc975906810e1637986fb07020e143ad496f83da0a3c499c96f032d05c60b883908fff1ffc2f5427f84fe24cc2918af280eb01d454f42c187220cfc0f681af0272056215fc2bf058111ce24d847308ea13940f6960e84e309c44fb4a018f8225724ffd065240e30e24fec35319bd27de62b834f188127d62e485e693e31b9c2f680e183de03824f7c3c72ea24ff24f5c0b510b101ae28f909f00d61ef40f682928ff327ac45587f893d722ac43449e78b9e1b5a4f2c34f19f5278e1a78d8693bf21fc4ecc34f10dd273e6d98d5293831cb4b3b95c2937f1a3c5e544698daa0e420fac425228607d4364846900a126de9e180ae857f09cc15f49b58d42579a410c51f00ee126c41043a9a1620ea20fdc719102e132c3df81fb0fdd14be6468aa10a5e31e2154c5a5107d095638382a88413082434b80c904a926c6330840e935703b4a9c85ec8eb31d64a4446b98d761ae4069436d86320db219dcea70ca63ac2176c38326c9071e0e38721096a16ec853875505da1b1419d846f163126a61a88b52934f269c5fd858517a1269e2c985871c15236e5ac858d184922264448533134d200640088da934f14ac5f449a589565b720cdc1ed033503c6a0380f0934739c472449a1934214cc2938aac93432ac42958cce91d316045b148c391d2161c2c88c6e9007200c461499d9832163475649978b0e36aa244c4890dd1265625a95cc9323397c2c88c18931b2df42c68cd29313305c2c98e20917b0294b5888bc88a70ab4068845286fb15741be49878e461db60ac83428a2f1bd4a05414d806605340848516888756fc02692b30152110c06395b485e7426c17943858e460e1493246418bde0b9a2eec5dd23c257221cac76d0c81005e00b839493034acc22145838b0616442c38cc8914b229422148b99172161c537852b173d22e656c852b1b35207645c852b15d6161c538452d903a148c2968de092f7475414a453f8a7e0d8a4bcc71f0d661a024bbcaaf0b0e29aa2c1cb750b062dda4bac5b3046925ce558858d14d525ae14d81a3034d259e542858d1675259638c868f0f7d176e2ca86890bb5258602680908d0317fc340917d0c811b3e3d88403012107ae0f585b501c21b3a4afd5f113de02b24adc55d1ebd255e2c1859117cd0e9e1d3919d2d9124de5a5868f16ad134e488858909a63aa449b883c9237397c48d8ddc92232444acd8e5c8f3f1e7c20546c9818a031c36449119cca56447304685922239042c38be284b70a6412d829485cf1a14173867e92ab1644542494f8b1229d24a5c5870b1a3812214c02f085243524a2c7210d725b9249dc2fb108200ca49bc68f1d4524d6751852d1ca9148649189f9148e148450a42ad855a000a499c53104fd24c6a9485910b0629e2203c4a3080d18de42495608bd75a842bc45978806112a197d17b285a2d1a09ece6b027a0cbc2cb8e8088bb18dc2f5412781a2031c1884105820a049a0d4d1352172449489d904903523f8a229d4c503e910ee22e84531eb110d621a843b207514a62ff852889e313c40c181731e01) (q (ReplayFast.packedGroup 6 0x29ea198c58b073d07e615782ed0d521b94343849e83632b142998d4882eb00940208e0d03621cc40ba41138a3e139c25694a10e4a044c294417582ea0094b1b41cf8756354a0bac24b039e00940d8834f02ea07e419884050996092440644058e060e642e6858d137d0cc6012839e82eb092c0e781b10a3e05d41a7802503f2384466183491afe08641988e0109c608fc707433193aa052473d82f902a6090e238814b01a5073e01281cf03f21e6c1cf41f984ba009427a41cf836207e418581b10a66073c4a68aa4839f073c0d841f9804a329c0e7c30b0a3e19cc0e78290836312fc05780070cae19340d881f91b9602bc3cd94a9066107e66b794a91ac906c625f864d0cae001c05781b103f2278c057879b29521fda0fccd15295234420d8c4bf0c9a195c00381750082090c1a781b10f361cd45d58cbb015a155c34d41b1800e02bc0d881f8848702bc0038175004a010420281f920d2353c5ca8cab0aae03e426580a10ce634d4121859b0f32170c7f04405861652a437482910532257c654916d080a3f2a25fc0252c6e092c0ba825d004a3e9444684f509730e5c42484b90b1a0f742148b72897321246618e05085306b430590fc873f0d242c6835b14e50d261ad8af684970094b1941298a9604a211fc2490995073e8be800483634ffc350872d069e0d6c4e14175abc6009601281750362073c11f83812aa2035c170895b062108fe0ba81ed004a0d243eb978b0aa6119c1f289f5041f154c2578963139a50741cf842907a60bfc11f84bf0f42092c155820e87cb154c1f283d8869306c450741cf867205d20d8c175004a001c020843d069206c41c08fd70b6606ccaa886b501ae0e1434482ef0606034c4948085039e0474437818509721b642bd81ad10f112e64a889db138a244c2a48a28836305d401287ab0362067e0f680850aba067c3e081a1026e006425c92bd09950d263688348836307b43eb978b0aa606c42338085033e073c3e0812d141a172404c856d0a324ce425c44cb810a0a5225cc55d03da035c18187a086933cac022896e82eb05d41a4447f90de0d641ad847d94d2161c54a43498c06143c1ae86de82eb05d4012847d0691093612680d288fb0e041c286b51fae16cca42886f06b60934069905111590e160f787b286930e141ad8349150e164c5814349870a0d6c02083490f151056b37959f08ee16549e54349870a0d6c1fd834902ea009400384370432105428f847d088a1c9c12489f30f2a0bbc14a881d0ae601f442e85ff0b460b5c2f0447d88fa164c57984e315fd11f654184e314ed105610c80071f4a2234424942d088a1c9c1248414886f29ac2c98aa8882b001c7d2888d1092086487e81ad0c1e0ebc08e85ef0e36136a1c2c3851a32164c5cc43858a1e01040128007069258c41fd886f086e12bc295854f281606d417f8385016a17fc25c43fb90d20d6c0f04349804a05342a1886906b61ca44988139827215c423f41e183c211f453a4175804a001c02083491fae16ccaa881750d1210f402d841506b20d6c54a8585151d0d260128041087a001c02d834909962a8c3c0854f03de13841fd860386b20d6c547859314d113862a784e109361c9c3ca87b887f70e1428783b786ba14ac61a43859f4a21bc067888d283a17c442493e286fb5e1414985230a622a4a1a4c14d099509361c08723040a554435d8245070a1c5a102c24903770d24178414d8a9e1ca41ec82db13ae0edc097802d004e04240a681bb0b6a098a0ecc30b13e5033e68885931721009606786a3008200943bf865704e1009606780890d4601040ec81f90fae5e2c2338085052a009414c41d9819e1a8c02081f903da07642ae8129039107e635f84a0839307b4042855d2a7504a604289ed140252aa067c6a3008204a40e4860303da1d642a987d72f1609c423380cf2a76100426a83fb0dea1be4317856d0c7e1914014824d040a0df49a840cf83da1f5c0fe84770efe4f1c1ec83af019e21bc1ac834f18b607e462a40cf8fae0f641f980cf0a511ef661a835319c51dfeb2696188eb307243bf474193fa30c2301c26903931bfc30181ed0aa602140e4953a8e570dbc17780d68c07180c3a0834f15a6164c53746038e82143e55d859314d9141e480858f0b222dca12cc51f0f7a117a094c12904d2010437f8553135609641ac834f0c06311c6288b5d04b708640508fc084b304a413481ed0dfe1f5c43781fd8aa6078ca0e84012a7504a635180410dfe04a428f81fd03da5e2c042819f2a76143c283897b04b507f628f81fd278e1ce43ac41fdac9e147c39689c10e8207f40e4872b088a09643acc9d91171096618782590b2a211c8b9959e84b35054a0e8055075e0964b9641c983c6277a094c6ff04ba1a8c2a789ab039205840f680852a761f041ec81e323be04a485c8fe32682433a0e4c1c913821ce43a7c741112e164c44c41c99f4a277c4458741088a0c3c8b981c903f911162228a7e8e830d541ad8b810b26337a22fc72d05260d3c22f41d983da02142ae81d88e6b01fc18482988dc30e2c3ab41d982ca1f040cf813712ba007400c95ef2a76143420486350606076406b46af86120c0c34380d2889f07b422746a786161a1c493844f889e0e42351c43d067209a6abc826906ba55ea227c6af0e9e1a1c36a867127b510a6257842887bb) (ReplayFast.packedGroup 6 0x348a1dec04b069e04942df82e3077a113c13445d380960d3c17181250b7e012c1a7897511e116fe025834f04b634ac2df8589139d16fe092825b058e27022d2c4251ea114fe28f971a8097012c1a485a5024a0f7c29f45a58096004a29fc04b024a174c29f85330b7e16da29fc04b0692049400985d304b6270420b925f0a7e45ec2c6879d04322e0229fc53f0bc1012e02585a502491786383969706b62b5a227c1ed092a5254afe85b90c72113c33443bd892a1a9caff4259a96a0b1c12c89c081d719dc35780d68097096c09280eb077a178422889c10e72147c02544518aa61f5cae78f508097049425790b312c6096c4e085b3295e19ec380804b08a117862d3881506b62e042edc59119c1169e163812481d704944ba940f01d607244e041eb892a1de40f595fa84b7176c1a7825b0b4e594a2edc5a704b60d222dfc527269a2b5a2d3c12504b6169c294c34f06aa14a22d3c12504b6169616385a50b0e591427045a5acd633922d1cc370b0e2d6a2bdc58715b115c64788359118514a616388948a2b1f141a788f088bf0c2c24a86e713e21a24070851f2d2a4792214c26724e505e67d288930ece2234431870322f61a34a2981790dae09cc4dc43f58f5a2e5212dc429069e0d4c1fa825b0a9227fa214c3f5085107f60f681fd0fad0fd612d8125058e09a212dc529024a0fd4214834f0a2a017c22f84af00b20294209857104b5145609284250a2a117e1a782e28853049422f8013085215c628f941e885314a47d2888d08521e7222fc125084a145400943f58a52049422f834f0af622041fa425b9f4a223444588630ede096a1fac3f50a3e15cc2b843f580be1cfc7d2888d0ada1fc445083f48af7117c1a78125084a1454a07856d06e214642b8c2c7052515b65c1859119ed117e12e8529024a15c422f8fa5111a224c445876722e615b42148cb91976250c4a087648853218c424842919de017c3b88cdc8adb3e9444687030cda16fc8bd856d0432338222fc51f0ae6507c22f45738b5e56ca2b8c125084a1454092940f08be15c42df445f858e117a2b8c1251f4a1464446836f0f9615b46708b9d06b608640d688150386262c06b456d909216445c090fd099206b2294c1250a5209a42b889ff0ada27fc2c695c7170115c624a83ab03da504434485e90a3e420a29bd57d0a6d15b61a9834f0a9316345ad45299446049228cd1e50bb6226a28acf51032a147caee44fb9f8618ac7ec44e7a83e153c1d444e19702161c67243f987f21df2265c125092a02bc32d81250f6e288c3df44bf8b4a329a238cb83053e2dba228c4af0e765022217c68911cd1016293934d1a710f664a280b0832b12bc212819521aa0ebc01686410c190f565c18b8117162e445c4831913490ef628a8dc687571254a4a867d0dce014420f8638869323342c68348875310949a683c1100e4f7a1cfc8d50b1a23a21c9c3930b02161c60243939d1216345fc436b86d616042c38b7886d733442c68b76869316045d04313884a10ba12dcd0106d622ba092c609024904a62a784fa824b04a41a7880d024a195c094834913c6196c32680af069e360ca548c46824b04a41a4802504220e4c12d812906920094092834f1b0e0c4c6c5839985da46bc59b4313869e0c4c6588b9b0e060e6443c889f0dfe1f5cbc584770b2a1b74395874687330d3c0d686ff07aa0ef212dc12906920094108825b07270d3c5cd8d85196235cc19ec5d52911096e012812529520892092c129069200941088313069e360c6b987050be250b411e8847023a096c0924129ac660d2466f817506aa2aec19e886881f307b40e480f902510d262c9839306920e7c1a7835b06b22ebc5378b5d073220321cfc34f0b1e2e721c9c34917322e041aa8a6d07260d4c5ad96330733404c1cbc1ed0aa60214a9d434986920d3c37f835b14de0d645ae873f09ea07b42a9808510fe078ca9d43938b1e2e1a1b1c7c12a590d265c0835514da0d4c5ad873f10d213d419ec1ed0aa602140d0953b067a21ba198c53d121616bc18742798482473a0a0c14107b1096e40284a52f31092e0509558824b2e6c0928d7a83f3419caaa87bc82ff17c442588552b6250b20bac74106b20d3c62340eb98b60d64622402581d6009440040eb804a01040758e0c82270d6c57c40eb82ea03ac089824909960e04124800b0e3e0d22089c17501d6092c28f81130d0e1c7c042894d08a254ec0bf86ae822700940ba824b01d607e412d80af0cae044c34e425b849603ac0ba80252c66147c33996650a66149cb4195311342222412d8af281d705d40208331015e195c32680eb04f20d3c6b0433182ea092c19885270a3e00941c983970b1a22d41b18bc48727162c198c24b0a3e0094b1983311986383c6e782190be208f408e83972bc650547024331804a58cc198859316f10cc6125851f004a0864af185a707260ea42f8860128290c4e1a7865c849705d4020824b015e001c32b80eb04760c4c38e84710d5e2534250423b8cae08ea125c175004a0cc412595e30b16163425c83dd111a0d3c399880d0e0e282445a4331866200941258399047e1ff21ccc24b004a0e7c1cc8e111c1e56ac44684b92bc50e661cf824b004a169c1cc859321522de444682190c6d0e7e3cd833083f30c2c0fc43498f1e0812198c24b004a0cc41a4859306b6))) (q (ReplayFast.packedGroup 6 0xf542c3888d166212bc228406580860f4c032965300860d6c59385810b1a29e20e1cac306ba30e2053cc3706ba2b02032c0430c1212bc03287232aa20e0450481d5004a175c28580a506860cfc46780a7015505c60b88aa506ba30820b8c35906b62a22032c4af00ca147c17f9415008618240a5c055005a08aca0f8024822f0924b014065895e010c003860900ca089455187031f4a22344248025032a0c840b896df08a2152461c40658086001c03281171f4a22344248195038625cc1ad814a8387001c7d2888d10c61c0c257845100be01648bd80a50422104c29b93bd2e26076414f868d1a01045e0218065000e116c9a683d5111a12bc228840480cb010c0038609004a08440ea962f0e0208ac016812f00ca5022021c6090086045c11281ab858e009208bc0430356045c28f81eb03da179ca0884670552052438a862c822f06ac02181eb0326001c16c8fa5111a224c2c188f110921d9c87e83af05e6070ca3d836505de045a1b2c1ed000e035c1b7837f0cca479c44d41178dba562c08b41eb87021ad43af80d6838707b40f5830b092a57f4b8680d70c7657fa0d5c043032607b40d5851f0bce50442d8875f01ae0dfc3328715037b00941b181648357010ca3c819305b206ac16388688357064c0d582c70a0d06ae0038fa5111645cc44687f110921c0c0c98219035a43f48bd860f285a0ebc26485ef03560b9c1b28bdf037a070c4cf872b022d0b9e21291b51f320b9c00e92b28357009438c87ef0e4e09243c981af08aa1d7c06b836f278a06aa16cc04303260b0e1638816855307b44fa4193af161f5c233875f01ae0dfc3a5404380860fe4021819304f30e7c1ac965283271824021822506d505c646d835902972dbc2c68ca680f3052415440438326010c28f80790e7e09e40b8872902a605240a59787010a5b1c0aa80d30a0225741f480250cc2102213cc51f01f205c603c85a9108608640b842438e4e09241ca4171810a0b6428f95e30b1a16445118e2b1c66138c3bd89bb06061d7c1f589b080f3370c03c851f01f3054c0a484b51d76090c4d64079800e16a413282d9108614b410c955107021ad43af839103d21ae435e81250baa03e2021c19302e2370c0038fa5111a2124381825d008609e417182c30432074c03c85911995074e2c481d28587578c8bd860f107e17bc21282e68087001c12e8fa5111a1fc43ef87cb10920b8caf18bb3058601e42c88ccb043206b4021860f037a20fc2f7876127810b0eaf18fa5111645cc44688490e0616242c68bd516ea0c1410c868922f6183c312883e85530e047eb86ef051b07a43d941718326370c0c98007002e1c8c146955107021ad4344875f072207a435c82a519e628740b890d50422104c15441938c1202f41618193091a1cfc28f825d09ea0f741dd824123ae0f0450e837f0cc2136224bc58d0b02149c5f343dd92960f72246c73f0a3e1ffa1b5c3df0049064e30480bd091a147c05e81930ffd0b0e30480bd0586125cb298255800e3e9444687f110921cfc12e836b176e086422881ad285a129437e825520ae235c0de862124c509560038fa5111645cc2c6858117ce09545fb44978586125c1ef9632892f001c7d2888d0e7e097427a83df09710b0e30480bd0586123641284718d6a23f2161c609017a064c16184059aa60bee2c68b9883271c8c1c086b503aa00943af82fb032605c412083ba85870b0c5bf858d19a90b0e257800708a22234399870717e2163473b411784320b0c08b87cd0dd6211212ac24904a90b6e16d949f025e00b4115840488a321240d6963d21f90dd639385ff05620b9a0f5c54703d60dd2227cd530b1234aa13cc31b04f102f69a684ad0a82054c3948025017a4c6212ac00724c2166c1b796f104a9106e399888d109242d487e805e880f566402f4405a69a009218fc31f06ba0d6456341938722064c0c680730dee0d0a03ac07506ba0d6c62043f980ba0d6417142298052006411443d58e66563438390708377092439381ba865312bc17d82cf06521c421e9c2e306b6223c4a78a7a877b0dfc06943a792620d6c4784393af0242cc06942b1805a0c6c120975284b7475c20d9422847718c415841f989aa1bd437e84b3096218c41d3919d0182101a0e6c22b03fe4c82092c48d134504662de979081f350b4a44893481d70d3c035c8870a6214cc68f404b80d6049402580af0cae0fe425082c707be0e4a035c0eb069e01ac17140eb802601ae02586570c1201ac13884a101f208ea035c4cb009703ac025834f04b604940e681190d0e01ac29f81f9077a0f7c1e0934d09b2124c24285c10cf50ef69a6968e83f313044ff8527078207e2155ca2304d101ae092834f00d614a212cc979110104660928119080a273a0e6c0eb00960d3c092825b04b20b8a08cc5a7138103ae025834f0e1204940e680eb0e66223442488632ca612bc0ca805f216a0ebca0480a508264ef4238858d097d03ae0e681251102012c1a78125023225d40e683550e120d4c399888d0b4625d49e3868712f20f542c38ac12f161f5c2dc849701d504660e6804b069e096c09289c10d0e2e6447d858d05f612bc4e783d30fae114408c82ab0cc90736025834f05c616fc025834f0ba6017c1de81250d0e17cc3848733216a223447883f50ada218c2d981cd295e188c2618ca302d2) (q (ReplayFast.packedGroup 6 0x4ac0218255076a04cc235824d0c1202ec0dd81cd06fe5d2433280d303de19f42f682370d9e08b4819901f1dda246c0be8954839b0e140dd80d30ebe0914160802d00365c620ddc5b1083e087205dc25508d606ec1bf8665039a1c9c158860913e602ec4dd41cd871a42843af41b59d6a162473341ab921217aa032c05500ca09f402181b51102269a032d4290086596402a81ab0086175cb1d899d00ca263202ac12b0086015412682550256093402194292cb2105cb1c40558086182402a825528520732146c0c70842121c02841cd88d61a14212848f236a087422383c50b621d7c3d881cd05310956a14800e80ab095402a827d8aa2472202ac12b0086015406fc54f01bd01564d384af08e6153ca0580550212098c1bf960484ab010ca149659075258e2128c5c3027a4592073c2490f1e030c07385ff0602002a121c2490e4e006c03e83c92ea60a5437e962c84832cec2c48b1284230c740848116825704ac04c8093004e0064014809500861824120855f03da245c29d822b042206da120d42f025605560218154842304dc3ea948a82ab291c2c08a2d12c6476a095c12b02aa07b40f580850aba067e0cf83630341081610c833c82f335b43258d6282ab04aca148178829302140a4978707de152c0f480f902aa034c4ae83e92b6e18f420441798086003a05fc0850e4e26ec11f820506160c24181875f02f20facb7d80bf0ace1e7a102d55107020a3435e41d9809e4aca0ced23f0bb104ae0c9812a82e30c2c042879b033a08aa095c20500860764095812d02e24d342ab808523ae0f0425b88a50dea1bf4120848509260ef41a04171825605c41949658840b0ff40ecc1710357010cb1c41798bfe090a0b8c5592391052e4c0844880cb17cc10c84af014a0e942098317053e1844ac74015a7e6450c00a96c10999010e02180650c120064014822b296a0092032c06507a6010c032896302960d6c464858111a1052e4b6858112d101960218019005218240328227035601941fc80650086258c13c406580ca182402180190052033e11581aa80cb010c00c802700ca033c02c8922819f01940218019004e04dcbc380950132009c00c8029019e27842c48a04819f18241158025000e1c1c399888b1056370c2be821d127616541c0827c80cb010c3048019005208ac4b18025269a019406784971409033e2938a1f0b0e2412032c963019617047eb965304aa209202cc1372f0d010e03280430c1201640a5851f019e08941be8025091e17942d783a6819f016402183a70296147c02c8065008604e4149835b00b2052c02180cf00c904e63948138819f093428f81e1019e05c40d682190ae6078428f872d11221644511848f160a2c4425385e509c607bc2d8865501a61c9c1bf82048297016402183a7000e010c0a5806528f22a8c7d2888d10921c0c02c8609044a0094bc285912a2e45ec309860f06420ebc2f782e68297016402183a700b20194021800728f205e40a5835b11da21a41288fa5281e223402f856d10c608420a5c1e1019e05c40d6940f029505e60328059008605e41ad8251000e51e4ac6888d10c621a4476856d03b2084402f425196de1644651421190d20a7c3b896d707ea1a241d541d9a8f2001c1898519084a0dd41b781f52cb61be4484885082f351e40f080cf02e205e40d6ca6d0b222af20bcc0071f4a2234424814b043206b42128375285a05ea0b8ca6b0b222aaa0a5cfa5111a1c0c10c81ad22f647a2067ca870b222c5202cc0430c12016428f80cf044a00940a5934d05b20d6c1db414b80ca18241128025008651e419884af0de25074a0a8f510b4a2a8c1d7844100aa104c19085ed283607bc1c58251063d033e021806500b2182428f80cf01bf0f0412d89612845033e16d851f004a186c115802d056204bc28b40a7895e505417f814a80b3182402c82250086019401280df06b60d745ad8171000e161c053947906622a8cac68c2f111a218c27382a880b3010c032824d01be0d6c02c8b6f0ec6161c65284e7036901660218065049a037c1ad860905b60cbc003958d111a218c02c886f019e017c0bc88af0616125421786e682f31dc40bc40cf90de001c126860905b65634445882b22e6224c3b3845f115e033c2c384151a7e0dd40dd842106fe0e2c06986651421033e5c48b8b0b420cccb38959f07ae1a2405f8b9080b3001c126860905b656344468863109212bc02c82112c5e08aca44942d059e017c27380ce80b30934003802509ce017c02c87d5082655f49de9713053e33f434681d91a010cbe00380df06b656344468863008634e447d845b17321c1c2c98d1909ce341402f841b0be60a7c1d786752812104c3ea40df8086001c30480df02e206541978aa30e063e948bd888d0642212430786130bde0ebc112802505ce0b62197c04300ca51e416cc47d06b222520cac2192da5037e06f804300ca001c7d2888d10920b6421b8977032a06d216cc0071f4a22344248703049a182416d82d9112a0864228942d0dea1be437e8791048a45f4124832f088a117c00142d99f4a22344318849095e114455c8a6d0b262aec0ca82a980be17cc02c829f2e2e1f5206fc04300ca0934154404d895e58bc0128495079e037c026844a849b5214aa883810d6a0e14333824c8553019402180070c12116c56782db150e) (ReplayFast.packedGroup 6 0x1c0c399888b22e601946ac8d312d7a166c1828d550d121c9c340967b00bd0196010835b16822c6cb5e8589167e0194585400d801a019c0069429004202ec74f81b5029314441288148836b0034a1480bb0042045c74f400d82fa50a405d8eb519a635440108e9f1d62003428882511d4e08e47568de70bea1c2c18b81692922219443381a310e2228c51c84a509524fdcacf400d817650a40108e9f001a033400741ab82d25a6414e8376801b3ad473a870d1d62354466981ab1d5a379c18b800d1d4e569cb368dfa801b1a342fa81692922219443381a310e2228c252959f27ee003205dc0bb02fb0ad4185817d072207c418580851fe2220a0bec30b02f902ee0da823f04ea01e4a1480211ab6144412880ba84eb08fca1481b50042356c2888d6304a235c46b6825d0e16017c3458cad12fe260c19283612e7e340c3f3969910ce218c45188792c3651842ce859f06e621ac17b8274847f06d4a1482cf04a2144411f814980f202ee39480ba81f3152c0a480f9141508fea1481b5059e08fc2c48a391cc508fe12885891472397c6ee8e67199a08fc72c427588f61b6a128d367278620b41dc8038847f17d4385868f062e05a4a4888670346228cb2b976f0e8506d60da82d1022f1c8caa883810d6a039423881992c86006c67984c50bf20a9208ac117068200e408a9338836b0b44a148251036a1c9c11f96ef04921e4c01c41b5819a09d411b8589036a398c6668e351cb2377472f830523f205a213ad367278617e41dc821f0072053c3c4856f055903361ce88ab2dde03342fb821f0d59094616c80770ac606ac12882370d8216246fd891b121a0acc89342518e4e0334b4082750bee0ac4262825083574d9c9e185f907960f0c10f80e503561c9c12482d683571e2422982ad09760dfc0d5833e85b30f1c9b3966d0b0216345fd9409182e2fbc2c68c1f133a1f542cd85d085a350a4167c0210583163460841c383860d641ad8a96857f31cc1ac8d20850f590cb4282870065000e2fc8002857b163427b835b171d05060a08d5c83eb17e40fa42b78e4e085ca7242af876a04cc15b406780ce0c2c1c082d11fad0aa665683571565085e25782168503356c1ab8b4284973e9444688630fe2092a13dc12909a5098e59a835b1a95092eb43868d0b2a0d12114c7070e0a39ba10bd62f2ccd02f601080bd00b506de034841907423c920aac0211821044e0898e1a82832d141ad8ebc825317e48a14055a3625afa00ac2870bf24f0c00a84bd0071010e0db826110690086a1480550086182401080950032009c049893d130a08a41ab821711c204a40f68917036e04dc4b1948a825350a40aa8021804204a41078140847b3cac0d0420f83da1d740ef41418252008410781410219083e02a80212852010c3048129044a0b1c23582c703da1f5cbc5848b041e17220e6c10d07ca1f5a04dc09b001d05fe3d888a48253010ca14800f008650a4010809bacb20f7cb1c4021a8520154021802102fe310c0e6809b0c9e09ec1408cad1ac60abc4da805f2e7e340c2f982bd0f9a1f24425886128ae19d41d784130252292c1d8409b82fe026ca148043037508162c38d44813750a4021817f172e0734656805518860084102805f2e7e17cc3768847109e21843e88675057e104c04d80a12926345a102c23d039b05fc02194292c7505fe01080552852010c160817f039a0d5c10b864f05022acc5a582af136a2d4457782bd0f9a1f8442581dd28ae0ebc09483b4839b2a840e695e726161a9431c41cd9932317c615829f0be608645b6811f03ba1f8c3e7886704961fac635417f858250a4010804302fe0d5c10b81cd04c60ed41028aee84c70b0411ec021042b126c2a787f90f0107360e68ab2840b08f42f889b5169505fea14805500862db46158aa1023e05fc615821918be08f42f889b5192d07360e68aee82ff32641028c5e804350a4021802102fe04cc1da8043285201546218609286208946568215204d05fe13194290086008402a8b9718861824a188225195a08540bf8d7128f235140d98d03034a428a0bfc043285235b402a8c43172e05fc6b187270b0e1e546a24263808650a4b1d802185520d5ca148043150a008412ac59116250086a1482a906ae010c160824304aa00841678b570e461ad4aa88381061a098a167c3572852010c542817f1696161c3938795165d0b0615483572852010c4b342a9a8520154021829500aa010ca14825516da164c2c38c6b283e321212ad4290552010c12a81bb837634a2154c2550552010ca1483570573255458942a980aa50a40218255052b31e42c88b6c84ab153c12a427d8b0e2e5a139cc790b12323212ac255008650a4b1d835712cd0956a14805500860916646858d16d9090e6b6835716a508b66a88357167505fe32c870b0d1e05fc43d86d904e610a20e9c1d3199616445bc4211aea621f43b640218dfa0c740104195832a2a2410b8aa4825700b418d898680ab010c304812b00aa0064013942911c226144e48917025e047c0498019012e00a404a853b12a608ac0db90211ff20a841b3838d204907365a88205150906ee2c88b96816b02d4439417d86fe220a05dd55107021ad415c4065adde1c9c1588249048618c4019822b04220a5426b840309b5015602a80652852010c342804304aa02ec2a181388177)))) (q (q (ReplayFast.packedGroup 6 0x5343c640778f4e3482039c4df074e01be24793cb11020a342e44009801a01bc03b8009290a55441c0820f00471c8c09581592e7218cc011861912560d0a004c00d0012048c004806f00ee003403985432b4e0fb43dd808f0936217c245973d298a4d9a047c0b9049e0fb4b7695d3011e1922039c0090e4e01bc03b94e514c24ecc0cc97550c9100ee1c58072801301bc0068009007610fc086403b8012003419c800d001207b40378077001600ec2ae809f01220274093918506224934323837f143a16640ef94330b9201ec1f088bc80f715740cd8165029e01ec34b84010c2d02762ae81ed01ae0dfc3d040918aba031413f84ee8077003403788c100110056054801b009e197a005c7d72f16119c4de85c88013003406680090016150c24d82b508b9002e006814d0266030c1da8077017601bc0f7824701da00ec000800b06ae582468b4009801a03340a680c3001252dc235400b96da0284635400980ee030c00680bb019a0534037809103de00ec07681ef00160dfc1c780088017403c06940098a8607bc0a68133076a002431a848b0bc6002ca2e809c801704cc1da80e5020e17f42fc800b2e7208dc06d801481cb04cc1da87290a2628cc779947705d60344157823701b7060c77640098a861ca42f285af0012517490786190542007400f83cb0df617e41cd843513ee1b042308e248013002428684e48123150c24782c5078602442b985e525e216d400f804f028610c2066c0770186033415c829506ae06ea066c0cd001a01dc03780db06fe0b3206dc391142a0aec9d9892b068d033600681ef00de01dc066837f01a60f1c52c854f0c6a4ff40c8938708da4f2c8ee8408819b0f1c52c93fd0a1601ca061c607001902f60f681cc8167150c39486b6807b14f401e4077801a01dc2a280b30a860f9c09c86848167003403b85450042304405985911ca102ce0c9814c80ef0034037942907ce11ac02bd5a700ad01be00680212852019e60885910b0e164c7288e9103e6386a032d5f1053100ee01d8ab280af123c16283c30fd901560f6855d010a07ac0c9819e802b08dc360904a801b0154033858900ae005400680212f0a019415f4067802a003401087d9038601962a580b303a2010202bc015001a28e405e405580aa0054006805707f226f413c405780ae015600a800d0042016c0e1819900ce1624bc2403b960204cc1da80ad07662a1200ac03b001a50a401080151d3e01dc02a80c2802b00ec006942900421624032801500de28e469440c3816637ea037c015147201ba05dc2a9185502ce1e195a70e52054c2a580b303a2187204fc7b101da08f201dd429013600ec0069429004200540cc809f00ce37ea04fc4912b4e0f0c4869425260a49bc37c86f3247a1ddc2794079a7d222a42e24067acda22ac9f493b30de6084201dc03b00cb50a4010806700ca3a7a033c58d02aa01960078055937a596201dc00d285201dc2c4803b04e609041ab8d28807750a40068021002a00ec39395a71da6085cb2f403b804250a4006801500ee019c01d8065048a090c154805506ae58ea02ac93716960c14329805480ef08b464640678e4655441c0812b02b25ce453094e527661922032c09f164500ee64e8d7106ae2d5a00ac281192500360be8065002a00340338a3907a5005600a800d00ca02ec114800704ba50a419281170076033403b86c109a6030c399826509d616a4092807910f221ec43b886310aa45cc098874303ae204c117969903561ed496440c3819a02ec08b807709a61b0444987670e5e01e604280071eea033403b816104ba1b6436b82ef01d211dc4a68297252a088410f91b90ee644ac3ed820d01b612ec2f58fd525e24e1c4994077a6ce0f0caf1403b822e08a400381cf04c61e1403c851f00ee00ec0db88ab078e0ac411081f880f31ccc44591732b3e165426380e514ca0f4c1e3940880cf01e407c4065802a00840068d4906b62ccc02bc0211c1a015c4014015802a019c00a806502920054032800d004201e415e4065802a045c01087af001a00841ad8e0d100613dc02bc3df0d3d00560be8057001a001c00a80bb04a203e451c80650b1a113c1ad8a8680cb1c0c032840700d61ccc8ba88930ece279c2c48d2680cb1c0c1ad858915d224445558b11161e2c3414f85cd0905005603282fb001a015c05d82d500ca001c1ad858d0b122a1c0668e651c865cdc72d8015078620f413280bf8e66224c3b385dc80cb003402b80bb000e01942c680bf26ce101cb348b88817f0f0c1e3881a81771c9cb7795a72d0209242fb811500810196006835b00ae16342c4806514ee03345ea40658b1616242c6800d00ae001c293859b22ea019454180cd1c7e37e40fa84d280cb149c003859b22ea1a242c585812d0e1a3c03280cd0ff609ec3c14065968e2cac00a8afa80af0194a1480211446015c19b80f91446008405d405780420194511830b285202fc0b880850f36007c02b8ff1052e127c3c387e9081502fe05d833680cb003400394290042019407c8141017e0924073878f01861f74bb1800a817f008400380bf1ab206c46aa868f2d5e173c8ba40bf86b61624585934d0177162c0894065801a019405f80210176160470e883707be3a4a05dc0210b1a13fc60580070042149c2cd91750d1e303a032c00d000e50a401081410a12) (q (ReplayFast.packedGroup 6 0x4c344800f002e578c6e1868f0d1a1dec211883e8027001c01a869f001e005c00980dd107e074c5d9870f06e21dd206ec007001e005c6e180132bc62ecc38783710e8a227c3f88c9112d6496a01ac0070026003c00b870f1b86578c0e98bb306e203743a2889f0fe2324492d80350536068c0d3883e81bb578c6e182e3001e005c00380130d1204a441f868d0e5e4ffc1a5805c81b7001c1a58012801f0b8c0038013069e536c00740d1982e03442c68ea681a326240038dbf1ac60d341638b4a807f001c1a68d98806f00dc01f8eea819f001cb2740cd86b2338a065c34b06a634da064cc7f069e30d2061c1791ab5007600e81e6817f280c24040bd9b92012c6db40bb923202ec3d19715195902ee64987a319b102ce62c97251885029e68b834b1b11028e86190cf04d642ea04fc26f050a3cc204ec16314dd0266003804a811f16446cc407b833a567a03acdc5011a36240478db90ee201ec432858b0b0a212c6d880751b5502360468bac81234cd406891ae811f162c6d8858f1d9e3662046c0731b5616442c68d9903e636c203dc21919e101de10c935c80eb541ca2b8d99075e554a039c587175901661a58db080ab147c01d8055000e16da02ac51f01d600ee2d785e6805718148cd402394d2164454840219772010200cd00715650036016801b0455001e003800d00460084419800d0046001c06580c901824b9400c8153017a5cc416483810d224fba00cc007001a008485680230126006404b8029007650a4111802b292a01044ee89c9130a297c49e891712a6028414f82131f7900ae01180210056001a01dc007001a008485680230196032404c86c52aa200ec2af81ed141a016416281fa8077001c0068021004600aea14805511ba231a010c023000e00844b8892f06b250ac52940238056008c2fb80070076009c00c80850aba05949f481368077008c01585110056008c1248007012a42b4b3980cb0192026404289bb06161b1c1c08471143a15f2015c02311e6001a011c007005600ec85680730f56008a039c0cb019255441c086c50616035a011c007007642b401581ed2852032c06480990d9628349ff802300b3009c00c8137019603243658093012a261453389f9047222cc48b403b8056001ca148019005200840678a528057001c06580c9005642b401d815300b255441c090950d8a596c18586e90c2e0fcc17c8dc280b3009c00c807300b100ee003802b215a50a404a80890196032404c8093004e006404b80752aa20e0423886c512c60c2c2908137072206a40c6803b0af901d61ce88410f8e37c2015d429000e00845268a53005601d484a880280eb001c0108a3700e616244f4407392c6282a015c007004228dc0448a070a4e42a4445917300562954238890712c616444f4402b804e006404b83050d261a241af8a4e801b001c00694290056001c039851104921c9ca6b96730bee42b406580c901824c4417883810d8e0c2c08386e8801b001c0069429005700ac03a835d06b222da03ac8e106ae2612015c91f11620d6c49e400d800e01cc85680890196032404c80270032025ca14802b0d9600349ff8075029a04bc4628543209e40c48219049046e244433588be80eb001c0138019025e00ac0398007019642b406486cb27fe0b9404480c1012602540f888c5203a000482781b9201100ae0038073215a032c06480c12aa20e047eb86c506161ba49a18390801b001c0138019025e001c03990ad01960324365802b0dfa50a404c800c8057001c013801900ea04bc0154075800e009c1c08986805701cca148007215a032c06480990d9600ac37a800d801a29641628852801b032406080cb2622022404c8097012a171c2bf800d21164134490816711b100ae0398007019642b406486cb27fe00ac1f894290112024c0138095064a5d4c03a8a59118a413c0009009037e15aa03ac0c90182032c98880890132171c03a85210ac641248a59155210e040c8b240758112032c06080990126025c46e8963078e128c006840b1fca45ac8ab9161225244f414580dd011a0cb2039c021000e234c4b8835b0145016e1c390cb21a21b4c862404d8df217ec026405587f2003a026c7290cc6207c019400d898e04f2005c90d008100262a985250c620efc26a4007800e003405e804d000e002400682c7004a0894107800b03ca01ec0ef404d801a0154003402383da0b1c2ae80850379001e00680070012008412694852aa20e04011805a800f003403a809109da00340488021001201cc02d807500ee00949d98aa3000e023c7d2888d07f6218c15b84af009a0c7c86a9271082657a4190835f01c21e02048c00900e611fc03bc021001201cc02d824700eb0024039800d00ea01dc010805b04ee0fea047c51f0f860df203bc073001211fc03ac00d00ee01d42a1857280eb01dc010800900e6016c006807515461c0c003808f06fa569c1e1831f03ea02fc190408f879a554a03bc00d00420024039805b00ee00f42b84077801a0024039806f0ae101ce004807307f600340048073011e0f9c0108077105d023e00483a7001a01cc1f38021030901ce00680730166003402b8073804200243d4800900e6003403bc54f014d01ce039800d00ae0034059807380e600843cb4073801a01cc059807300ae0032039c009001a008403b802100e6) (ReplayFast.packedGroup 6 0x1c59d96651585001639e8555002600141a6800116120d2ca6d8018800b000456180130e7a0d44a6d80050033164482b40138002001c00c8035007e004c6d8403f800e15a201ec555001d00162aa80048077001c025964e806b000400780192cc216340484019800e000456d858d14dd004eb30800f0003001c00080130032463457240198026000400c918d150900668c68001002600d45a18593160201345118b53159a0c5400c803b007a4f1c591803f165e12ac314825901a100fe4ba8880807b001c2c38b2f03c6019201dc0130002095201ac0070002004c2c98b01009a288c5668315006a2b9c5a98ab3007a2d4401d836f26da015a01ec8e1007d00ee009800115de5d943f9859110ce2c4c0b4825f01a100d65778b5315661cfc38783710b0e2cbc01a8b512eca499ca1340138e5a001c0258001009a033c009834f117600ec0128ad32be2465c1f38a6f0266018c56a403b80260004003834f14de012c067872d009a288c01d8ae70af62b445538ae3006a2b84057824b0a3e15cc02b403b800e0004009834f11761cb4026804b019e0a1c00d964300762b6425d90b30162015a01dc001000e004c1a7858714dd004e003804b019e1cb4000804d14da22dc55b803b050e590c009803d10e900fe1ec8056807b006c00384bb0b6625d485994af015e02c436a815d072602fc17587568027001c55b8ab906322a940218acb0e5a2b9c1b88587158200d402f829f002500ee287800180761514048800106b60d5400385db00fa000601d85450122001c000803d03c6081201ec03b0a8a00fc0484001800e00ec2a284570d0e01bc048811f069a35e402287b10002028401e8d888003001c6bc80910002022470c81e30a7a06cc6d581a51f5605cc7cb4045800e00ec2a2845700de024403a808f011a02840f78309072201148f693c7011101d6003803b0a8a0d346bc8091023e115c343806f007b288c6e480751b7200f401fc591007d01d6003821903ba1f8c426956101a2024c6e68075281e265a049c18b016100fe01f8d28811b001c22b8091015a023c0508089011a527c0b98183261a3b32047c0072c92345a046c0070112527c29e930d1dae05bc7cd4089876a03d2037c00704d25d840038269016501962a7941f00dd00ee044803b231a0d34048809501be4634044834d0076024c0484045808a0192044c03b231a02440038593011a362201dc03b231a0244003804b06b60d5403e8ce902660224a7295a7193e337caf883b280fb0d541ad8007009609a4674895907cd00ee003803b012e01f4025835b19d2256404783e719c1023e8c68591012101f68c6800700760244047918d0122025c003803b135e03442a783e7087a056c6dc80bd0c9613c403e825b0b26362204bc03b231a001c134951318b100ee8c6834d06aa0d44621918d06aa0d34048803b012b1644694403b86aa0d348c689850122001c2a783e7087a056c01d84f100fa096c049c5931a2d0246048834d06aa2e5a048c007175a0d6c5c040898242047c670404d800e09a456682d315c9004600883f4808f001c138401180223454023858b1a9d011e026801112fa0104003804704e2087c110800880230044026c0991ab100461e680891a9e013400885811a85022601e88c1008d0136044804d079a50742a9804681130134023808781e20f342a9812d00d2016eadf80a92b96052a026c3e31729011e00384a08087001c55b8047237e010c5638ac5260a0c2c0ca82251516193c1198026808f001c1558acc80871cdc018c6f32849007e018801f045500ee83480c2804f3c4486b40059a3e00140038d91069a50bc58440059c9a001cb098d908007470c001890d0082009c01d80890126025c418800512a500ee001861f08060f1c1e583f70802001c0138003121a01049e191c309be1864a7280430d2e56a4a7180d10212044442b891502a24bdc0fb80c5018e0ed405b86c50076410a021c61929ca16b40268256804f000c30f861907ee0f2c20194e3004e1a5c0a882b5241d009e001861f0796100c30c83f729c6021c45594e5121a01048e18095004e024c49e8209008e010c48b400380924d5c00193b300921a5c9f482b5241e0ce400740599aa2016464640558aea4c3a01dc0b701c2039427d84391c4a1a2c711400380760f1c00184010a965044007403b807601249ab403ba76601244134003a766012490780c10d2e185c9d98049241e030434b80f7018e0314a2e91ab24d602e48e183f707860f1c1dc8649080608040ff8e8b00aa1b24001851d00b60344057803b02f6410c8ef817b209e40c481b901d205240240e282a680b7483c36480f725ee137c4e5800704d2024202ac995031e1b14414955100aa09a402d4055863e034201dc03b00aa24747528c95182a2d240ed80a280b7037402d891d01b6060484680e081bb37244d48c9a81b7194c2978458816f14d460d865316d9024611b80e50122036c06e82a30872172c7ed80b71f89039628280e122a2413c2b28fe681c344248b1862b2289036e06d809101ba11e421c8dc92bda326a06ed10b0c4e451a06dc33b1919024663586531c49011e0848047030e04d202ec133025e043c26a4035a78610940484017800e012c3bf40138d1a0da40a387f50dd6229ca13400f801e1cbc009868905c6036c9ff805c801f))) (q (ReplayFast.packedGroup 6 0x9b41378f1b00c60d440098eeb006e07040238f13038a0412023c01104de09b47b48f1b00c60cac780823100c20d44003943502225d749c481a10d0603cc28181cb0876022a022c25d13f6046c87182df23c500d603880d080230974031835106a60044036893f008e00b414280bf008a004c003806b2766057c2a6803481034ecc0af4047802201b41c48f2e8023018c1a8801300d6025479d8353285e020402380d1004e004c008806306a6097465682f521de0c4416f82e1008a444c3478d70808f025412e80470136089486b40a18a9638e41f6837b0d99026e0318351002601aca17825d06a602ec023c06306a2004c035942f008d025601380630026097401f80952862011e12e806306a617dca12804700260282038c99307da01c43214035806a35c2013c01300c60d4c01391bf130a0d44035844d013502862c98b96804f018c1a8801300d602841a9825d000e50bc6ad80d10c9e08cc11280bb004d02860318351002601ac0318353002650bc4c280791a52004c032813e80c7004c003803d00d6018ca178cf080c7001c0098b8104ba018c04bc59302e9018e0038013170200f403582c700b31634002403f802600f401f401386b201641a5801280b3001c1a5835715ca097403180590b02003c050809680c70d2c00380631b320d5c57282c70b1e3622031c25d0696001c5d6835715ca02842c3806281430d2c00381fd07be203204bc007002636ac1ac8ce4802750bc009407d80965c12000c01300fa0002039c5bd20da1d5a034c5bd0c71018e0318c84808b536c049804500d2001c031827d069601ca049c045011f001c047835306b21382047c0070b460d3c626858716b901a6642858716d9018e00380631b550116a6d8045000e1a1c15a86670eae015e2de808e808f001c02b40458ed6024c00d800700d21c7c3a986890d66011400b802f008e02bc01c87072b4e1ccc0808174808b011400d809a80d31dac0498045003600f4050800f003226f4a0f8809095e135c34a8017263e02ec11290e7012e103c03480fb0721025e70c809720c502561a9834b275d024e04a8092814316f43aa87570dea41b204ac0cb0191024e00380951895023e31c86e2810f00f4000c00112cd00fe39e856100d500f6043803f0e7a172c01e4087810e0d3401f918d0009021e0b0801280d3049ca378282808701a40218c3280d3001c1ac835319c1016e03480f1079a04b4a0e805a8073026401c80a10a3e021c04780a317ce2fac2c280931205028e04785930b0e37fc0498e68811f255c40540878072028428f852b0a46021c2c98587011e2c5c1638dee811f161c0478093058e2ca2047c5870b2605dc4e980a6810f028c47f8a7917ea2f5c1f3808717160d6404740a38b0a028c49882c71781028e2c280a3030a23dc053c3e7011e0d6443740a381260b1c53e4093810e024a01cc51f00725074a0f83c7013258c41a78007107500e6050801b00720b0c1034039807214ac050809901460784003851b03921aaa051c523014614ac050851f091e029ca088b0d2b4e1e92053c0a1091e147c34985f5058e17943d28595058a104cb1240a38142147c3f79413163d00e628f80a30072026447140398072028428f80a7091e569c0bf844a814f147c0518869069e001c28d40398142147c05183c30772029c054803911f2164c4e84039804a00e450740a9878612f4509811129720002053c0a70216043c50940a7aa5a0092051d41d283e0f1c04c82fc8143028428f800f283a507c1e380991c19028624b800706920d3c002409f816a110a04bc4e907ee439204ac007019a368a049c3cd01e21064029805d09b9024620c8040811f023c5af858516c5023e2c3859318c5008e011966100ea2a82046c8dd036d00460088d6c8117022c06c405f8df20eb2021c0072d4900b604f8f5304da43e2002c02d000a3542016c08f194e0234057805f000e339c1aa8ac313fe352c01686c31a9d00b6021802c811b02640468d48811f0244047408d811a4d9a048c08d14c1023e04c8d48811b2e341e185931a1900be00389fe800b50bc002402d99f600bc6f3942f005900be00389e51ae900b65768007069a35d200dd09f0b66023404781ed0ce207bc10e80d32ade1d543ab80ab0d760b8437a8839035e00b400d802f015210b404885e501260f0c22540938456165c1478044812302342d9808f043a427c338875703de034c35d87550dea20e40d7802f091e10b2047c08d0b665e240478757093a1b52047d789093a023c0468468811f5e2484f8070811b16cc046978908c60872046c5b3043a11bc3704019803215542a7855712cd02269fd80408033153c2aa85570032155c2c6806b000e0d3c537407d869e01aa03ac72d008901ae03e8acb01122b3403a8ac500d6143a044d661035901f60328ac30b1a29b203ac609007501be1e38a590a9e014c02e406b80de569c563870500d61ccc449876707864d9c2ee805e80d722dc03a934d000201aa03ac51f0786569cb478293091e112c1f392f7114901be3288657158e569c562404d800e3264026805e80cb24e4b87800080c70d2c6a24057814e31aa026c34b1b890116026816100dd010e14f83190e2617d434581692c6a051a01fc1610002004c1a683552c7500d61b88d02800b004c000800500320d341aa8d508033) (q (ReplayFast.packedGroup 6 0x7e0108593003d00ce01a8017805a0b1c009c00f002600ca002c005002d00e600280d0806f00144d34035800a11aa019c0052c7100c60028cc4805f001468b402b800a3892014c00516d9009e0028c1a804b00145be4023800a389a010c0051ba5007e0028bbe803b001460f4011800a31aa006c005172d002e0028bac801300140038009002a01340068c190b0e002a006c0051339002600280091321002e008802703910026002802d14be01e2002c00b00120d3c04c963100120d3c005801d004a00f40358007001a001404b855d03da021411081c91472007a006c58d0039002e004834f007a01ac163802080130264003800910b6001c04c80090076007416385931b01002600680070e5a008c01680850052002400983c70aae4fac26c840d08ca002c51c81c880170214071946f01f61b1c09d95d72a75002600380230e5a00b4042800b0442087c015898f001100ae2c8801c8053001c011872d005a021400582210d860194a5893ff14c259b41ff801f0cf226cc4cd4023803a008c2c880428047001c0118013137a21fa00ec007003a23bc01b8099174a000c5ae800b043e08840428009805207b42ae8009003d00a611d800e803b00f41a7806b000602645ad8b8f003a2e1410180218026003a00ec34f01322e3c0018b5b0016088410f803d00d623ac11d843310d100661d785852aa6004200bc2c100ce3a7a009d661002600644074013803a00ec2ab8017002600740108029011a00ba014c0991005008600985810021007600b80132cb1005e16380de802b00ec04340138032507a008c0070026004404380110026005470582c72cb1005600880130b262fea009c51500260d241a780591715004e03e8a59078e28e42a780910c3601740e4808e80231cf42aa855b001d0036003800d0062005424984850daa024a006c0130062003401a801d002e0044b5a40178062005c0638823060d00560098031002e1a1c0108035003a00a400a80c5018e0f0cad380830d8a104427e840a802b00a40098031002e1a1c0068035003a01541e194250df6005419a4029802600c400683c3001607640a24021a96212642d54017806a004c018800d0056005c2fd80210c2a003c22180f08043008400740178026001c01585f70d0e00a401a8031001a005c1c18389071619942f4841d0f6204ea00bc01300ca001c01585f7006a00a401885fb0df21a1c006801d0eaa005c3ad91990ebe031402880d70bbe3c9401c402b8066004a014c00700260034018803500521454010c089119600841e6809e805300d40098031003a4ecc01580f100a604bc01484cf00b500ae3b48035002600c400e800d0056088c1e8804f2b7d00e601e8930806f00f404e40358062082c0094033a84a00c6006800713bd007e3e0816a803b1c8c0198031003e007439086f5001a0bcc3eb855309aa094c1ed4033803e1c8c006874e8063004c00f80410062088410f801d03da1c84391815d0de6003430b806f077204cc34381b32eee00ca018c01d03da01d200fc03100250076391800d06920d3cb2940178eaa11d43a940138026001c006804b030a0b1c01d4013800e0034025880280231a64218400d803a004c006801112c601a400b87490d6207542448024802f0034009801112c6015a006c01d002e004c2de85bb003a006c01a802500721d7c01b95f1003e003401f8399008a1ae4aa8804b1c19011603f81e901fe0e443ae874d02be017c1658196807f007401a8025001a06bc00f889d002100e601a8025003a271a01ac03700360f7c00740139fae007400980350eaa086c11a8025044a00340ea86d52a5a06bc01d807f03d215e4a978999032d00d600986f527e6009400e804711c9004e7eb804b003a006c70680350072004c34487570ea219f437a81190da900e600d80450af1004e01a90f71fae1a1c025801d0036068c00980af007213e4399888d10c61fc4022857710b610ac1d18413009100d67eb804b003a02bc00d80450af2068c2bb8413007e1a2401a82ed038e14e401c8733111a216c21583a30fe2218c024c36d19ae19ba01fcfd70096007400d80af261e1d5c40c803906de1ccc42d8379074500d600d801d008a15e401a821d083e1b1401f8047801a06ba022c4af001d00fe00e857927920e249488291002d00de00e803a806b05b43aa86c50dea01ca00ec01b003a003a016c03d0001007600e801901210076b1789bd12c612bc00d8019282a507479283bf0c2a134400e80a513d60c3c11184270e921d343af8599072224948d74019807a0062011c003007a008a014c0532ccd004e15a85aa8007018c1a98013007e58ec016806306a2004c03585530e7a00b40318351002601ac0018353130a07b43eb80290c6900b60318351002601ac0018353285e261400781ed0aba1e84014c2e905ba0e42013c5af0cfd004600d800e8007009c031835304ba001c008826f04ce09841198327008a000c05f802d225a01248d58831285e034405080808007009c008826f04c2018c193804504ba4ecc008826f04ce018c195803520f2009c1308327008a3cbc024823306a60974003815702be15340688003014200a41134035804e00441378063065608cc136835304ba001c16f812710620e34188900d01aa03bc07e8f011db600dc9868189268e1cf401a40378022) (ReplayFast.packedGroup 3 0x3001e46340004003acc2000600380170002164c00280130066000c01683970021000600d80050066004c003803d072e0002002c033269a00140098289006d00160198017006e12bc00993d10066005c01b84af0072004c00280090b260094006801900160474bcc80148037000c0144009802e00c400f801d007200142f88033006e12bc4b1801b002600bc18b82190c22219444282150011002e10c8077109e1f941918007062a002a00ec017003a00140198037095e006c01c801328164ff41d7807b0b2a1f4a00ec0270b2600aa00dc013006e006c00e85930045)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41679 : (runProg 6 (evenMask 217) (s41679,get4 s41679 0) p41679).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H4_R1_H3_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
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
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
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
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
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
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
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
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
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
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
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
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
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
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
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
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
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
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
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
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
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
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2687 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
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
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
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
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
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
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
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
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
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
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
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
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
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
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4021 := (m.poolC true [11, 47] [2] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4066 := (m.poolC true [13, 28] [2] 1 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4093 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4193 := (m.poolC true [21, 26] [2] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4541 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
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
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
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
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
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
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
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
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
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
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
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
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 20, 30] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 34, 46] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h46 h64 h79 h94 h96 h100 h116
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u30 := (R u94 Z1500 94)
  have u32 := (R u96 Z1606 96)
  have u36 := (R u100 Z1818 100)
  have u110 := (R u46 Z2348 46)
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
  have good : Claims4 f s41679 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3613,Z7061,(R u1 Z4 1)⟩,⟨(R u65 Z845 65),Z4592,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u100 Z1857 100),(R Z5037 u78 78),(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨(R u121 Z2547 121),Z5718,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u100 Z185 100),Z3833,Z7264,(R u100 Z185 100)⟩,⟨(R u28 Z988 28),(R Z4747 u78 78),(R u28 Z988 28),(R u28 Z988 28)⟩,⟨(R Z2055 u36 36),Z5165,(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨(R (R Z2767 u118 118) u125 125),Z5816,(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩⟩,⟨⟨Z387,(R Z4093 u78 78),Z7615,Z387⟩,⟨(R Z1207 u32 32),Z4857,(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2223,(R (R Z5337 u90 90) u93 93),Z2223,Z2223⟩,⟨Z3018,(R Z6762 u116 116),Z3018,Z3018⟩⟩,⟨⟨(R u28 Z565 28),(R Z4306 u90 90),(R u28 Z565 28),(R u28 Z565 28)⟩,⟨(R u96 Z1586 96),(R (R Z4937 u78 78) u90 90),(R u96 Z1586 96),(R u96 Z1586 96)⟩,⟨(R u62 (R u46 Z2351 46) 62),Z5458,(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,⟨Z3385,Z6889,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3691,Z7083,(R u65 Z25 65)⟩,⟨Z906,Z4628,Z906,Z906⟩,⟨Z1900,(R (R Z5057 u86 86) u90 90),Z1900,Z1900⟩,⟨Z2613,Z5745,Z2613,Z2613⟩⟩,⟨⟨Z267,Z3883,Z7316,Z267⟩,⟨Z1038,Z4766,Z1038,Z1038⟩,⟨Z2076,(R (R Z5197 u86 86) u90 90),Z2076,Z2076⟩,⟨Z2852,Z5842,Z2852,Z2852⟩⟩,⟨⟨Z453,Z4130,Z7677,Z453⟩,⟨(R u28 Z1302 28),Z4873,(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨Z2243,(R Z5376 u90 90),Z2243,Z2243⟩,⟨(R u121 Z3056 121),Z6797,(R u121 Z3056 121),(R u121 Z3056 121)⟩⟩,⟨⟨(R Z598 u92 92),Z4352,(R Z598 u92 92),(R Z598 u92 92)⟩,⟨(R u65 Z1694 65),(R Z4958 u78 78),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2413,Z5477,Z2413,Z2413⟩,⟨Z3469,Z6920,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3757,Z7158,(R u1 Z41 1)⟩,⟨Z945,Z4664,Z945,Z945⟩,⟨Z1951,(R Z5085 u90 90),Z1951,Z1951⟩,⟨(R Z2661 u116 116),Z5766,(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨(R u71 Z318 71),Z4008,Z7439,(R u71 Z318 71)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z4791 u90 90),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z2136,(R Z5260 u86 86),Z2136,Z2136⟩,⟨Z2872,Z5866,Z2872,Z2872⟩⟩,⟨⟨Z500,(R Z4193 u86 86),Z7822,Z500⟩,⟨(R Z1389 u92 92),Z4891,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2272,(R Z5393 u90 90),Z2272,Z2272⟩,⟨Z3231,Z6822,Z3231,Z3231⟩⟩,⟨⟨Z663,(R Z4404 u93 93),Z663,Z663⟩,⟨(R u100 Z1749 100),(R Z5002 u78 78),(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨(R Z2449 u79 79),Z5502,(R Z2449 u79 79),(R Z2449 u79 79)⟩,⟨Z3521,(R Z6957 u116 116),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3801,Z7208,(R u7 (R u1 Z100 1) 7)⟩,⟨(R u28 Z972 28),Z4720,(R u28 Z972 28),(R u28 Z972 28)⟩,⟨(R u7 Z1997 7),Z5138,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R Z2689 u36 36),Z5785,(R Z2689 u36 36),(R Z2689 u36 36)⟩⟩,⟨⟨(R u7 Z340 7),Z4044,(R Z7520 u116 116),(R u7 Z340 7)⟩,⟨(R u71 Z1165 71),Z4809,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2190,(R Z5317 u90 90),Z2190,Z2190⟩,⟨(R (R (R Z2925 u116 116) u118 118) u128 128),Z6732,(R (R (R Z2925 u116 116) u118 118) u128 128),(R (R (R Z2925 u116 116) u118 118) u128 128)⟩⟩,⟨⟨Z546,(R Z4274 u90 90),(R Z7846 u116 116),Z546⟩,⟨(R (R u28 Z1416 28) u32 32),(R Z4911 u78 78),(R (R u28 Z1416 28) u32 32),(R (R u28 Z1416 28) u32 32)⟩,⟨(R u100 Z2288 100),(R Z5409 u90 90),(R u100 Z2288 100),(R u100 Z2288 100)⟩,⟨Z3326,Z6868,Z3326,Z3326⟩⟩,⟨⟨Z780,Z4556,Z780,Z780⟩,⟨Z1791,(R Z5018 u78 78),Z1791,Z1791⟩,⟨Z2487,(R Z5552 u93 93),Z2487,Z2487⟩,⟨Z3566,Z7031,Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3644,(R Z7066 u116 116),(R u1 Z12 1)⟩,⟨(R u65 Z853 65),Z4602,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u100 Z1866 100),(R Z5041 u78 78),(R u100 Z1866 100),(R u100 Z1866 100)⟩,⟨Z2560,Z5729,Z2560,Z2560⟩⟩,⟨⟨Z194,Z3854,Z7289,Z194⟩,⟨Z999,(R Z4751 u86 86),Z999,Z999⟩,⟨Z2059,Z5173,Z2059,Z2059⟩,⟨Z2825,Z5820,Z2825,Z2825⟩⟩,⟨⟨(R u65 Z415 65),(R Z4102 u78 78),(R Z7625 u116 116),(R u65 Z415 65)⟩,⟨(R u96 Z1225 96),Z4861,(R u96 Z1225 96),(R u96 Z1225 96)⟩,⟨Z2230,(R Z5364 u90 90),Z2230,Z2230⟩,⟨(R u57 Z3022 57),Z6768,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z576,(R Z4316 u93 93),Z576,Z576⟩,⟨(R u96 (R u94 Z1634 94) 96),(R (R Z4943 u78 78) u90 90),(R u96 (R u94 Z1634 94) 96),(R u96 (R u94 Z1634 94) 96)⟩,⟨(R u62 (R u46 Z2360 46) 62),Z5462,(R u62 (R u46 Z2360 46) 62),(R u62 (R u46 Z2360 46) 62)⟩,⟨Z3413,Z6894,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3708,(R Z7105 u116 116),(R u65 Z29 65)⟩,⟨(R Z914 u90 90),Z4640,(R Z914 u90 90),(R Z914 u90 90)⟩,⟨Z1914,(R Z5068 u86 86),Z1914,Z1914⟩,⟨Z2629,Z5753,Z2629,Z2629⟩⟩,⟨⟨(R (R Z294 u78 78) u86 86),Z3947,Z7334,(R (R Z294 u78 78) u86 86)⟩,⟨Z1049,(R Z4773 u86 86),Z1049,Z1049⟩,⟨(R u57 Z2089 57),(R (R Z5203 u86 86) u90 90),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z2856,Z5846,Z2856,Z2856⟩⟩,⟨⟨Z462,Z4156,(R Z7685 u116 116),Z462⟩,⟨(R u28 Z1347 28),Z4877,(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨Z2249,(R Z5380 u90 90),Z2249,Z2249⟩,⟨(R u121 Z3060 121),(R Z6804 u116 116),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z620,Z4359,Z620,Z620⟩,⟨(R u65 Z1701 65),(R Z4962 u78 78),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2425,Z5484,Z2425,Z2425⟩,⟨Z3473,Z6926,Z3473,Z3473⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3776,(R Z7168 u116 116),(R u65 Z64 65)⟩,⟨Z952,Z4670,Z952,Z952⟩,⟨(R (R Z1975 u110 110) u118 118),Z5092,(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,⟨Z2665,Z5770,Z2665,Z2665⟩⟩,⟨⟨(R u71 Z325 71),Z4020,(R Z7472 u116 116),(R u71 Z325 71)⟩,⟨(R u7 Z1135 7),(R Z4795 u90 90),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u46 Z2154 46),(R Z5269 u86 86),(R u46 Z2154 46),(R u46 Z2154 46)⟩,⟨Z2876,Z5872,Z2876,Z2876⟩⟩,⟨⟨Z517,(R Z4216 u86 86),Z7827,Z517⟩,⟨Z1393,Z4895,Z1393,Z1393⟩,⟨(R u100 Z2276 100),(R Z5397 u90 90),(R u100 Z2276 100),(R u100 Z2276 100)⟩,⟨Z3254,Z6828,Z3254,Z3254⟩⟩,⟨⟨(R u7 Z713 7),(R Z4416 u93 93),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u100 Z1753 100),(R Z5006 u78 78),(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R Z2453 u79 79),Z5506,(R Z2453 u79 79),(R Z2453 u79 79)⟩,⟨Z3527,Z6976,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3809,Z7222,(R u71 (R u65 Z126 65) 71)⟩,⟨Z976,(R Z4733 u78 78),Z976,Z976⟩,⟨(R u71 Z2013 71),Z5145,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z2719,Z5790,Z2719,Z2719⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4058 u78 78) u90 90),(R Z7566 u116 116),(R u7 Z344 7)⟩,⟨(R u71 Z1172 71),(R Z4816 u93 93),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2198,(R Z5321 u90 90),Z2198,Z2198⟩,⟨(R (R (R Z2930 u116 116) u118 118) u128 128),Z6744,(R (R (R Z2930 u116 116) u118 118) u128 128),(R (R (R Z2930 u116 116) u118 118) u128 128)⟩⟩,⟨⟨Z551,(R Z4284 u90 90),(R Z7851 u116 116),Z551⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z4916 u78 78),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u46 Z2304 46),(R Z5413 u90 90),(R u46 Z2304 46),(R u46 Z2304 46)⟩,⟨Z3341,(R Z6876 u116 116),Z3341,Z3341⟩⟩,⟨⟨(R u96 Z801 96),Z4568,(R u96 Z801 96),(R u96 Z801 96)⟩,⟨(R u100 Z1796 100),(R Z5022 u78 78),(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R (R Z2504 u110 110) u128 128),(R Z5576 u93 93),(R (R Z2504 u110 110) u128 128),(R (R Z2504 u110 110) u128 128)⟩,⟨Z3583,Z7037,Z3583,Z3583⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3651,Z7070,(R u1 Z16 1)⟩,⟨Z864,Z4612,Z864,Z864⟩,⟨(R (R u100 Z1870 100) u116 116),(R Z5045 u78 78),(R (R u100 Z1870 100) u116 116),(R (R u100 Z1870 100) u116 116)⟩,⟨(R (R Z2585 u54 54) u58 58),Z5735,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3861,Z7294,(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R Z1018 u92 92) u116 116),Z4758,(R (R Z1018 u92 92) u116 116),(R (R Z1018 u92 92) u116 116)⟩,⟨(R u100 Z2068 100),Z5180,(R u100 Z2068 100),(R u100 Z2068 100)⟩,⟨Z2833,Z5826,Z2833,Z2833⟩⟩,⟨⟨(R u65 Z424 65),(R Z4108 u78 78),Z7631,(R u65 Z424 65)⟩,⟨(R Z1231 u86 86),Z4865,(R Z1231 u86 86),(R Z1231 u86 86)⟩,⟨Z2235,(R Z5368 u90 90),Z2235,Z2235⟩,⟨(R u57 Z3032 57),Z6775,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z583,Z4334,Z583,Z583⟩,⟨(R (R u96 (R Z1657 u92 92) 96) u128 128),(R (R Z4947 u78 78) u90 90),(R (R u96 (R Z1657 u92 92) 96) u128 128),(R (R u96 (R Z1657 u92 92) 96) u128 128)⟩,⟨(R u62 (R u46 Z2367 46) 62),Z5466,(R u62 (R u46 Z2367 46) 62),(R u62 (R u46 Z2367 46) 62)⟩,⟨Z3425,Z6898,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3725,(R Z7116 u116 116),(R u65 Z33 65)⟩,⟨Z922,Z4646,Z922,Z922⟩,⟨Z1923,(R Z5077 u90 90),Z1923,Z1923⟩,⟨Z2651,Z5757,Z2651,Z2651⟩⟩,⟨⟨(R u7 Z304 7),Z3980,Z7349,(R u7 Z304 7)⟩,⟨(R (R Z1073 u86 86) u93 93),(R Z4777 u86 86),(R (R Z1073 u86 86) u93 93),(R (R Z1073 u86 86) u93 93)⟩,⟨(R u121 Z2117 121),(R Z5211 u86 86),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z2860,Z5850,Z2860,Z2860⟩⟩,⟨⟨(R Z488 u78 78),Z4172,Z7723,(R Z488 u78 78)⟩,⟨Z1378,Z4882,Z1378,Z1378⟩,⟨Z2258,(R Z5384 u90 90),Z2258,Z2258⟩,⟨(R u28 Z3091 28),Z6809,(R u28 Z3091 28),(R u28 Z3091 28)⟩⟩,⟨⟨(R (R Z647 u78 78) u79 79),Z4366,(R (R Z647 u78 78) u79 79),(R (R Z647 u78 78) u79 79)⟩,⟨Z1729,(R (R Z4968 u78 78) u93 93),Z1729,Z1729⟩,⟨Z2429,Z5492,Z2429,Z2429⟩,⟨Z3498,Z6933,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3784,Z7173,(R u65 Z68 65)⟩,⟨Z961,Z4684,Z961,Z961⟩,⟨(R u7 Z1984 7),Z5096,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2671,Z5777,Z2671,Z2671⟩⟩,⟨⟨(R u71 Z332 71),Z4024,(R Z7488 u116 116),(R u71 Z332 71)⟩,⟨(R u7 Z1143 7),(R Z4799 u93 93),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2171,(R Z5285 u86 86),Z2171,Z2171⟩,⟨Z2885,Z6719,Z2885,Z2885⟩⟩,⟨⟨Z523,(R Z4244 u86 86),(R Z7832 u116 116),Z523⟩,⟨(R u28 Z1402 28),Z4899,(R u28 Z1402 28),(R u28 Z1402 28)⟩,⟨Z2280,(R Z5401 u90 90),Z2280,Z2280⟩,⟨(R (R Z3258 u125 125) u128 128),Z6852,(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨(R u7 Z720 7),Z4520,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1757,(R Z5010 u78 78),Z1757,Z1757⟩,⟨Z2459,(R Z5539 u93 93),Z2459,Z2459⟩,⟨Z3534,Z6988,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3823,Z7226,(R Z163 u36 36)⟩,⟨Z980,(R (R Z4737 u78 78) u93 93),Z980,Z980⟩,⟨(R u71 Z2021 71),Z5150,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R (R Z2741 u54 54) u61 61),Z5798,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z4066 u78 78) u93 93),Z7587,(R u71 Z364 71)⟩,⟨Z1189,Z4849,Z1189,Z1189⟩,⟨Z2207,(R Z5325 u90 90),Z2207,Z2207⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6749,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z555,(R Z4292 u90 90),Z555,Z555⟩,⟨Z1566,(R (R Z4922 u78 78) u86 86),Z1566,Z1566⟩,⟨Z2334,(R Z5417 u90 90),Z2334,Z2334⟩,⟨Z3355,(R Z6881 u116 116),Z3355,Z3355⟩⟩,⟨⟨(R (R Z806 u78 78) u79 79),Z4576,(R (R Z806 u78 78) u79 79),(R (R Z806 u78 78) u79 79)⟩,⟨Z1817,(R Z5028 u78 78),Z1817,Z1817⟩,⟨(R u57 Z2509 57),Z5710,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3591,Z7046,Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3666,Z7077,(R u65 Z20 65)⟩,⟨Z882,Z4619,Z882,Z882⟩,⟨Z1894,(R Z5052 u78 78),Z1894,Z1894⟩,⟨(R (R (R Z2608 u116 116) u118 118) u122 122),Z5740,(R (R (R Z2608 u116 116) u118 118) u122 122),(R (R (R Z2608 u116 116) u118 118) u122 122)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3875,Z7301,(R u71 (R u65 Z233 65) 71)⟩,⟨(R (R Z1022 u92 92) u116 116),Z4762,(R (R Z1022 u92 92) u116 116),(R (R Z1022 u92 92) u116 116)⟩,⟨Z2072,Z5188,Z2072,Z2072⟩,⟨Z2848,Z5838,Z2848,Z2848⟩⟩,⟨⟨(R u65 Z431 65),(R Z4118 u78 78),Z7642,(R u65 Z431 65)⟩,⟨(R u57 Z1248 57),Z4869,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2239,(R Z5372 u90 90),Z2239,Z2239⟩,⟨(R u121 Z3046 121),Z6789,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z594,Z4342,Z594,Z594⟩,⟨(R u1 Z1672 1),(R (R Z4951 u78 78) u90 90),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2404,Z5471,Z2404,Z2404⟩,⟨Z3441,Z6905,Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3753,(R Z7143 u116 116),(R u1 Z37 1)⟩,⟨Z940,Z4654,Z940,Z940⟩,⟨Z1928,(R Z5081 u90 90),Z1928,Z1928⟩,⟨Z2657,Z5761,Z2657,Z2657⟩⟩,⟨⟨(R u7 Z314 7),Z3990,(R Z7393 u116 116),(R u7 Z314 7)⟩,⟨Z1082,(R (R Z4785 u90 90) u93 93),Z1082,Z1082⟩,⟨(R u121 Z2125 121),(R Z5218 u86 86),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z2865,Z5855,Z2865,Z2865⟩⟩,⟨⟨(R (R Z492 u78 78) u90 90),Z4180,(R Z7730 u116 116),(R (R Z492 u78 78) u90 90)⟩,⟨Z1385,Z4886,Z1385,Z1385⟩,⟨(R Z2267 u36 36),(R Z5389 u90 90),(R Z2267 u36 36),(R Z2267 u36 36)⟩,⟨(R (R (R Z3120 u92 92) u122 122) u128 128),Z6815,(R (R (R Z3120 u92 92) u122 122) u128 128),(R (R (R Z3120 u92 92) u122 122) u128 128)⟩⟩,⟨⟨Z654,(R Z4388 u93 93),Z654,Z654⟩,⟨(R u100 Z1741 100),(R (R Z4972 u78 78) u93 93),(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨Z2435,Z5497,Z2435,Z2435⟩,⟨Z3505,Z6940,Z3505,Z3505⟩⟩⟩,⟨⟨⟨Z87,Z3793,Z7189,Z87⟩,⟨Z968,Z4700,Z968,Z968⟩,⟨(R u7 Z1992 7),Z5100,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2679,Z5781,Z2679,Z2679⟩⟩,⟨⟨(R u7 Z336 7),Z4036,Z7508,(R u7 Z336 7)⟩,⟨(R u7 Z1149 7),Z4805,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z2186 u122 122),(R Z5301 u86 86),(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨(R (R Z2900 u54 54) u64 64),Z6728,(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩⟩,⟨⟨(R Z541 u79 79),(R Z4256 u90 90),(R Z7842 u116 116),(R Z541 u79 79)⟩,⟨(R u28 Z1409 28),(R (R Z4904 u78 78) u86 86),(R u28 Z1409 28),(R u28 Z1409 28)⟩,⟨Z2284,(R Z5405 u90 90),Z2284,Z2284⟩,⟨(R Z3263 u125 125),Z6864,(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨Z758,Z4541,Z758,Z758⟩,⟨(R Z1787 u36 36),(R Z5014 u78 78),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u46 Z2469 46),(R Z5544 u93 93),(R u46 Z2469 46),(R u46 Z2469 46)⟩,⟨Z3548,(R Z7020 u116 116),Z3548,Z3548⟩⟩⟩,⟨⟨⟨Z181,Z3827,(R Z7246 u116 116),Z181⟩,⟨(R u28 Z984 28),(R Z4743 u78 78),(R u28 Z984 28),(R u28 Z984 28)⟩,⟨Z2044,Z5155,Z2044,Z2044⟩,⟨Z2758,Z5805,Z2758,Z2758⟩⟩,⟨⟨(R u71 Z368 71),(R Z4084 u78 78),(R Z7603 u116 116),(R u71 Z368 71)⟩,⟨Z1201,Z4853,Z1201,Z1201⟩,⟨Z2217,(R (R Z5332 u90 90) u93 93),Z2217,Z2217⟩,⟨(R u121 Z2961 121),Z6757,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u28 Z560 28),(R Z4300 u90 90),(R u28 Z560 28),(R u28 Z560 28)⟩,⟨(R Z1577 u32 32),(R (R Z4930 u78 78) u86 86),(R Z1577 u32 32),(R Z1577 u32 32)⟩,⟨(R (R Z2344 u110 110) u125 125),(R Z5429 u93 93),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3376,Z6885,Z3376,Z3376⟩⟩,⟨⟨(R u1 Z823 1),Z4584,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u100 Z1849 100),(R Z5033 u78 78),(R u100 Z1849 100),(R u100 Z1849 100)⟩,⟨(R u121 Z2538 121),Z5714,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3609,Z7054,Z3609,Z3609⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3620,Z7062,(R u1 Z5 1)⟩,⟨(R u65 Z847 65),Z4594,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u100 Z1859 100),(R Z5038 u78 78),(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R u121 Z2548 121),Z5719,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u100 Z186 100),Z3835,Z7275,(R u100 Z186 100)⟩,⟨Z989,(R Z4748 u78 78),Z989,Z989⟩,⟨(R Z2056 u36 36),Z5167,(R Z2056 u36 36),(R Z2056 u36 36)⟩,⟨(R (R Z2769 u118 118) u125 125),Z5817,(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4095 u78 78),(R Z7621 u116 116),(R u1 Z389 1)⟩,⟨(R u96 Z1213 96),Z4858,(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z2224,(R (R Z5338 u90 90) u93 93),Z2224,Z2224⟩,⟨(R u57 Z3019 57),Z6765,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u28 Z566 28),(R Z4307 u90 90),(R u28 Z566 28),(R u28 Z566 28)⟩,⟨(R u96 Z1588 96),(R (R (R Z4938 u78 78) u90 90) u93 93),(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨(R u62 (R u46 Z2354 46) 62),Z5459,(R u62 (R u46 Z2354 46) 62),(R u62 (R u46 Z2354 46) 62)⟩,⟨Z3386,Z6890,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3692,Z7084,(R u65 Z26 65)⟩,⟨(R (R Z911 u86 86) u90 90),Z4631,(R (R Z911 u86 86) u90 90),(R (R Z911 u86 86) u90 90)⟩,⟨Z1902,(R Z5058 u86 86),Z1902,Z1902⟩,⟨Z2619,Z5748,Z2619,Z2619⟩⟩,⟨⟨Z268,Z3884,(R Z7318 u116 116),Z268⟩,⟨Z1041,Z4767,Z1041,Z1041⟩,⟨Z2080,(R (R Z5198 u86 86) u90 90),Z2080,Z2080⟩,⟨Z2853,Z5843,Z2853,Z2853⟩⟩,⟨⟨Z456,(R Z4136 u93 93),Z7682,Z456⟩,⟨(R (R Z1313 u30 30) u58 58),Z4874,(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨Z2245,(R Z5377 u90 90),Z2245,Z2245⟩,⟨(R u121 Z3057 121),Z6799,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨Z599,Z4354,Z599,Z599⟩,⟨(R u65 Z1695 65),(R Z4959 u78 78),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2418,Z5479,Z2418,Z2418⟩,⟨Z3470,Z6921,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3758,(R Z7161 u116 116),(R u1 Z45 1)⟩,⟨Z947,Z4666,Z947,Z947⟩,⟨(R (R Z1971 u110 110) u118 118),(R Z5086 u90 90),(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,⟨(R Z2662 u116 116),Z5767,(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨(R u71 Z319 71),Z4010,Z7440,(R u71 Z319 71)⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z4792 u90 90),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u46 Z2141 46),(R Z5261 u86 86),(R u46 Z2141 46),(R u46 Z2141 46)⟩,⟨Z2873,Z5868,Z2873,Z2873⟩⟩,⟨⟨Z503,(R Z4195 u86 86),Z7824,Z503⟩,⟨(R Z1390 u92 92),Z4892,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R u100 Z2273 100),(R Z5394 u90 90),(R u100 Z2273 100),(R u100 Z2273 100)⟩,⟨(R (R Z3232 u61 61) u64 64),Z6823,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u46 Z670 46),(R Z4408 u93 93),(R u46 Z670 46),(R u46 Z670 46)⟩,⟨(R u100 Z1750 100),(R Z5003 u78 78),(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨(R Z2450 u79 79),Z5503,(R Z2450 u79 79),(R Z2450 u79 79)⟩,⟨Z3522,(R Z6969 u116 116),Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3803,(R Z7213 u116 116),(R u7 (R u1 Z101 1) 7)⟩,⟨Z973,Z4724,Z973,Z973⟩,⟨(R u71 Z2007 71),Z5140,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R Z2690 u36 36),Z5786,(R Z2690 u36 36),(R Z2690 u36 36)⟩⟩,⟨⟨(R u7 Z341 7),Z4046,(R Z7537 u116 116),(R u7 Z341 7)⟩,⟨(R u71 Z1167 71),Z4810,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2191,(R Z5318 u90 90),Z2191,Z2191⟩,⟨(R (R (R Z2926 u116 116) u118 118) u128 128),Z6733,(R (R (R Z2926 u116 116) u118 118) u128 128),(R (R (R Z2926 u116 116) u118 118) u128 128)⟩⟩,⟨⟨Z547,(R Z4276 u90 90),(R Z7848 u116 116),Z547⟩,⟨(R (R u28 Z1419 28) u32 32),(R Z4913 u78 78),(R (R u28 Z1419 28) u32 32),(R (R u28 Z1419 28) u32 32)⟩,⟨Z2291,(R Z5410 u90 90),Z2291,Z2291⟩,⟨Z3328,Z6869,Z3328,Z3328⟩⟩,⟨⟨(R Z782 u32 32),Z4560,(R Z782 u32 32),(R Z782 u32 32)⟩,⟨(R u100 Z1792 100),(R Z5019 u78 78),(R u100 Z1792 100),(R u100 Z1792 100)⟩,⟨Z2489,(R Z5559 u93 93),Z2489,Z2489⟩,⟨Z3568,(R Z7032 u116 116),Z3568,Z3568⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3645,Z7067,(R u1 Z13 1)⟩,⟨(R u65 Z854 65),Z4604,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R (R u100 Z1867 100) u116 116),(R Z5042 u78 78),(R (R u100 Z1867 100) u116 116),(R (R u100 Z1867 100) u116 116)⟩,⟨Z2576,Z5730,Z2576,Z2576⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3858,(R Z7290 u116 116),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1002,(R Z4752 u90 90),Z1002,Z1002⟩,⟨(R u100 Z2061 100),Z5175,(R u100 Z2061 100),(R u100 Z2061 100)⟩,⟨Z2826,Z5821,Z2826,Z2826⟩⟩,⟨⟨(R u65 Z418 65),(R Z4103 u78 78),Z7626,(R u65 Z418 65)⟩,⟨(R u96 Z1226 96),Z4862,(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨Z2232,(R Z5365 u90 90),Z2232,Z2232⟩,⟨(R u57 Z3029 57),Z6770,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z577,Z4328,Z577,Z577⟩,⟨(R u96 (R u94 Z1635 94) 96),(R (R Z4944 u78 78) u90 90),(R u96 (R u94 Z1635 94) 96),(R u96 (R u94 Z1635 94) 96)⟩,⟨(R u62 (R u46 Z2362 46) 62),Z5463,(R u62 (R u46 Z2362 46) 62),(R u62 (R u46 Z2362 46) 62)⟩,⟨Z3415,Z6895,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3716,Z7107,(R u65 Z30 65)⟩,⟨(R (R Z915 u86 86) u90 90),Z4642,(R (R Z915 u86 86) u90 90),(R (R Z915 u86 86) u90 90)⟩,⟨Z1919,(R Z5071 u86 86),Z1919,Z1919⟩,⟨Z2632,Z5754,Z2632,Z2632⟩⟩,⟨⟨(R Z295 u78 78),Z3966,Z7337,(R Z295 u78 78)⟩,⟨Z1062,(R Z4774 u86 86),Z1062,Z1062⟩,⟨(R u57 Z2095 57),(R (R Z5205 u86 86) u90 90),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z2857,Z5847,Z2857,Z2857⟩⟩,⟨⟨Z470,Z4160,(R Z7687 u116 116),Z470⟩,⟨(R u28 Z1349 28),Z4878,(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨Z2252,(R Z5381 u90 90),Z2252,Z2252⟩,⟨Z3069,Z6805,Z3069,Z3069⟩⟩,⟨⟨Z621,Z4360,Z621,Z621⟩,⟨(R u65 Z1703 65),(R Z4963 u78 78),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2426,Z5486,Z2426,Z2426⟩,⟨Z3475,Z6928,Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3778,Z7169,(R u65 Z65 65)⟩,⟨Z954,Z4672,Z954,Z954⟩,⟨(R (R Z1976 u110 110) u118 118),Z5093,(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,⟨Z2667,Z5771,Z2667,Z2667⟩⟩,⟨⟨(R u71 Z326 71),Z4021,(R Z7481 u116 116),(R u71 Z326 71)⟩,⟨(R u7 Z1137 7),(R Z4796 u90 90),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z2160 u58 58),(R Z5270 u86 86),(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨Z2877,Z6713,Z2877,Z2877⟩⟩,⟨⟨Z518,(R Z4224 u86 86),(R Z7828 u116 116),Z518⟩,⟨(R u28 Z1396 28),Z4896,(R u28 Z1396 28),(R u28 Z1396 28)⟩,⟨(R u100 Z2277 100),(R Z5398 u90 90),(R u100 Z2277 100),(R u100 Z2277 100)⟩,⟨Z3255,Z6833,Z3255,Z3255⟩⟩,⟨⟨(R u7 Z714 7),(R Z4418 u93 93),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u100 Z1754 100),(R Z5007 u78 78),(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨Z2454,Z5507,Z2454,Z2454⟩,⟨Z3528,Z6978,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3818,Z7223,(R u71 (R u65 Z127 65) 71)⟩,⟨Z977,(R (R Z4734 u78 78) u86 86),Z977,Z977⟩,⟨(R u71 Z2016 71),Z5146,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z2735,Z5794,Z2735,Z2735⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4060 u78 78) u90 90),Z7569,(R u71 Z361 71)⟩,⟨(R u71 Z1174 71),(R Z4818 u93 93),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2200,(R Z5322 u90 90),Z2200,Z2200⟩,⟨(R u57 Z2939 57),(R Z6746 u116 116),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u28 Z552 28),(R Z4286 u90 90),(R Z7852 u116 116),(R u28 Z552 28)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z4918 u78 78),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2306,(R Z5414 u90 90),Z2306,Z2306⟩,⟨Z3351,Z6878,Z3351,Z3351⟩⟩,⟨⟨Z802,Z4570,Z802,Z802⟩,⟨(R u100 Z1797 100),(R Z5023 u78 78),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R Z2505 u128 128),(R Z5580 u93 93),(R Z2505 u128 128),(R Z2505 u128 128)⟩,⟨Z3585,Z7038,Z3585,Z3585⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3661,Z7073,(R u1 Z17 1)⟩,⟨Z875,Z4614,Z875,Z875⟩,⟨Z1871,(R Z5046 u78 78),Z1871,Z1871⟩,⟨(R (R Z2586 u54 54) u58 58),Z5736,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3862,Z7295,(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1019 u116 116),Z4759,(R Z1019 u116 116),(R Z1019 u116 116)⟩,⟨(R u100 Z2069 100),Z5181,(R u100 Z2069 100),(R u100 Z2069 100)⟩,⟨Z2836,Z5827,Z2836,Z2836⟩⟩,⟨⟨(R u65 Z427 65),(R Z4112 u78 78),(R Z7632 u116 116),(R u65 Z427 65)⟩,⟨Z1235,Z4866,Z1235,Z1235⟩,⟨Z2236,(R Z5369 u90 90),Z2236,Z2236⟩,⟨(R u57 Z3033 57),(R Z6777 u116 116),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z585,Z4336,Z585,Z585⟩,⟨Z1659,(R (R Z4948 u78 78) u90 90),Z1659,Z1659⟩,⟨(R u62 (R u46 Z2368 46) 62),Z5467,(R u62 (R u46 Z2368 46) 62),(R u62 (R u46 Z2368 46) 62)⟩,⟨Z3427,(R Z6899 u116 116),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3727,Z7117,(R u65 Z34 65)⟩,⟨Z926,Z4648,Z926,Z926⟩,⟨Z1924,(R Z5078 u90 90),Z1924,Z1924⟩,⟨Z2652,Z5758,Z2652,Z2652⟩⟩,⟨⟨(R u7 Z305 7),(R Z3984 u86 86),Z7366,(R u7 Z305 7)⟩,⟨(R (R Z1074 u86 86) u93 93),(R Z4782 u86 86),(R (R Z1074 u86 86) u93 93),(R (R Z1074 u86 86) u93 93)⟩,⟨(R u121 Z2119 121),(R Z5212 u86 86),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z2862,Z5851,Z2862,Z2862⟩⟩,⟨⟨(R (R Z489 u78 78) u90 90),Z4176,Z7724,(R (R Z489 u78 78) u90 90)⟩,⟨Z1379,Z4883,Z1379,Z1379⟩,⟨Z2261,(R Z5386 u90 90),Z2261,Z2261⟩,⟨(R (R Z3092 u58 58) u64 64),Z6811,(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩,⟨⟨(R (R (R Z649 u78 78) u79 79) u93 93),Z4368,(R (R (R Z649 u78 78) u79 79) u93 93),(R (R (R Z649 u78 78) u79 79) u93 93)⟩,⟨(R Z1735 u36 36),(R (R Z4969 u78 78) u93 93),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨Z2430,Z5493,Z2430,Z2430⟩,⟨Z3500,Z6934,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3786,Z7184,(R u65 Z69 65)⟩,⟨Z964,Z4688,Z964,Z964⟩,⟨(R u7 Z1986 7),Z5097,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2673,Z5778,Z2673,Z2673⟩⟩,⟨⟨(R (R u71 Z333 71) u79 79),Z4028,Z7489,(R (R u71 Z333 71) u79 79)⟩,⟨(R u7 Z1145 7),Z4802,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2177,(R Z5296 u86 86),Z2177,Z2177⟩,⟨Z2888,Z6724,Z2888,Z2888⟩⟩,⟨⟨Z529,(R Z4248 u86 86),Z7837,Z529⟩,⟨(R u28 Z1403 28),Z4901,(R u28 Z1403 28),(R u28 Z1403 28)⟩,⟨Z2281,(R Z5402 u90 90),Z2281,Z2281⟩,⟨(R (R Z3259 u125 125) u128 128),(R Z6854 u116 116),(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨(R u7 Z722 7),Z4524,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1758,(R Z5011 u78 78),Z1758,Z1758⟩,⟨Z2461,(R Z5540 u93 93),Z2461,Z2461⟩,⟨Z3545,(R Z6990 u116 116),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3824,Z7229,(R Z164 u36 36)⟩,⟨(R u28 Z981 28),(R Z4740 u78 78),(R u28 Z981 28),(R u28 Z981 28)⟩,⟨(R u71 Z2022 71),Z5151,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R (R Z2743 u54 54) u61 61),Z5799,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z365 71),(R (R Z4068 u78 78) u93 93),Z7598,(R u71 Z365 71)⟩,⟨Z1194,Z4850,Z1194,Z1194⟩,⟨Z2210,(R Z5326 u90 90),Z2210,Z2210⟩,⟨(R u121 Z2955 121),Z6751,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u28 Z556 28),(R Z4294 u90 90),(R u28 Z556 28),(R u28 Z556 28)⟩,⟨Z1568,(R (R Z4926 u78 78) u86 86),Z1568,Z1568⟩,⟨Z2336,(R Z5420 u93 93),Z2336,Z2336⟩,⟨Z3357,Z6882,Z3357,Z3357⟩⟩,⟨⟨Z811,Z4578,Z811,Z811⟩,⟨(R u100 Z1845 100),(R Z5029 u78 78),(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨(R u57 Z2512 57),Z5711,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3594,Z7049,Z3594,Z3594⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3670,Z7078,(R u65 Z21 65)⟩,⟨Z887,Z4620,Z887,Z887⟩,⟨Z1897,(R Z5054 u78 78),Z1897,Z1897⟩,⟨(R (R Z2610 u116 116) u122 122),Z5741,(R (R Z2610 u116 116) u122 122),(R (R Z2610 u116 116) u122 122)⟩⟩,⟨⟨Z247,Z3880,Z7303,Z247⟩,⟨Z1023,Z4763,Z1023,Z1023⟩,⟨(R u100 Z2073 100),Z5190,(R u100 Z2073 100),(R u100 Z2073 100)⟩,⟨Z2849,Z5839,Z2849,Z2849⟩⟩,⟨⟨Z436,(R Z4120 u78 78),Z7666,Z436⟩,⟨(R u121 Z1276 121),Z4870,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2240,(R Z5373 u90 90),Z2240,Z2240⟩,⟨(R u121 Z3047 121),(R Z6791 u116 116),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R Z595 u92 92),Z4344,(R Z595 u92 92),(R Z595 u92 92)⟩,⟨(R u1 Z1677 1),(R Z4955 u78 78),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2407,Z5473,Z2407,Z2407⟩,⟨Z3443,Z6913,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3754,Z7146,(R u1 Z38 1)⟩,⟨Z941,Z4655,Z941,Z941⟩,⟨Z1931,(R Z5082 u90 90),Z1931,Z1931⟩,⟨Z2658,Z5763,Z2658,Z2658⟩⟩,⟨⟨(R u7 Z315 7),Z3992,Z7419,(R u7 Z315 7)⟩,⟨Z1088,(R Z4788 u90 90),Z1088,Z1088⟩,⟨(R u121 Z2126 121),(R Z5219 u86 86),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z2866,Z5860,Z2866,Z2866⟩⟩,⟨⟨Z493,Z4182,(R Z7792 u116 116),Z493⟩,⟨Z1386,Z4887,Z1386,Z1386⟩,⟨(R Z2268 u36 36),(R Z5390 u90 90),(R Z2268 u36 36),(R Z2268 u36 36)⟩,⟨(R (R (R Z3121 u92 92) u116 116) u122 122),(R Z6816 u116 116),(R (R (R Z3121 u92 92) u116 116) u122 122),(R (R (R Z3121 u92 92) u116 116) u122 122)⟩⟩,⟨⟨Z657,(R Z4392 u93 93),Z657,Z657⟩,⟨Z1743,(R (R Z4973 u78 78) u93 93),Z1743,Z1743⟩,⟨Z2439,Z5499,Z2439,Z2439⟩,⟨Z3506,Z6942,Z3506,Z3506⟩⟩⟩,⟨⟨⟨Z88,Z3795,Z7195,Z88⟩,⟨Z969,Z4704,Z969,Z969⟩,⟨(R u7 Z1993 7),Z5101,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2681,Z5782,Z2681,Z2681⟩⟩,⟨⟨(R u7 Z337 7),Z4038,(R Z7510 u116 116),(R u7 Z337 7)⟩,⟨(R u71 Z1158 71),Z4806,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R (R Z2187 u110 110) u122 122),(R Z5304 u86 86),(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,⟨(R (R Z2902 u54 54) u64 64),(R Z6729 u116 116),(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩⟩,⟨⟨Z543,(R (R Z4258 u90 90) u93 93),Z7843,Z543⟩,⟨(R u28 Z1410 28),(R (R Z4905 u78 78) u90 90),(R u28 Z1410 28),(R u28 Z1410 28)⟩,⟨(R u100 Z2285 100),(R Z5406 u90 90),(R u100 Z2285 100),(R u100 Z2285 100)⟩,⟨Z3318,Z6865,Z3318,Z3318⟩⟩,⟨⟨Z771,Z4544,Z771,Z771⟩,⟨(R Z1788 u36 36),(R Z5015 u78 78),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2472,(R Z5547 u93 93),Z2472,Z2472⟩,⟨Z3550,Z7021,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u100 Z182 100),Z3828,Z7258,(R u100 Z182 100)⟩,⟨(R u28 Z985 28),(R Z4744 u78 78),(R u28 Z985 28),(R u28 Z985 28)⟩,⟨Z2050,Z5158,Z2050,Z2050⟩,⟨Z2761,Z5809,Z2761,Z2761⟩⟩,⟨⟨(R u71 Z369 71),(R Z4086 u78 78),Z7604,(R u71 Z369 71)⟩,⟨(R Z1203 u32 32),Z4854,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2219,(R (R Z5333 u90 90) u93 93),Z2219,Z2219⟩,⟨(R u121 Z2962 121),Z6758,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u28 Z562 28),(R Z4302 u90 90),(R u28 Z562 28),(R u28 Z562 28)⟩,⟨(R Z1578 u32 32),(R (R Z4931 u78 78) u86 86),(R Z1578 u32 32),(R Z1578 u32 32)⟩,⟨(R (R Z2345 u110 110) u125 125),Z5454,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3378,Z6886,Z3378,Z3378⟩⟩,⟨⟨(R u1 Z828 1),Z4586,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R u100 Z1851 100),(R Z5034 u78 78),(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨(R u121 Z2541 121),Z5715,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3610,Z7055,Z3610,Z3610⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3633,Z7063,(R u1 Z6 1)⟩,⟨(R u65 Z849 65),Z4596,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u100 Z1862 100),(R Z5039 u78 78),(R u100 Z1862 100),(R u100 Z1862 100)⟩,⟨(R u121 Z2550 121),Z5725,(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨(R u100 Z187 100),Z3837,Z7287,(R u100 Z187 100)⟩,⟨(R u28 Z990 28),(R Z4749 u78 78),(R u28 Z990 28),(R u28 Z990 28)⟩,⟨(R u100 Z2057 100),Z5170,(R u100 Z2057 100),(R u100 Z2057 100)⟩,⟨(R (R Z2770 u118 118) u125 125),Z5818,(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4096 u78 78),Z7622,(R u1 Z392 1)⟩,⟨Z1215,Z4859,Z1215,Z1215⟩,⟨Z2226,(R (R Z5339 u90 90) u93 93),Z2226,Z2226⟩,⟨(R u57 Z3020 57),Z6766,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z573,(R Z4308 u90 90),Z573,Z573⟩,⟨Z1597,(R (R Z4941 u78 78) u90 90),Z1597,Z1597⟩,⟨(R u62 (R u46 Z2356 46) 62),Z5460,(R u62 (R u46 Z2356 46) 62),(R u62 (R u46 Z2356 46) 62)⟩,⟨Z3388,Z6892,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3694,Z7086,(R u65 Z27 65)⟩,⟨(R (R Z912 u86 86) u90 90),Z4632,(R (R Z912 u86 86) u90 90),(R (R Z912 u86 86) u90 90)⟩,⟨Z1905,(R Z5066 u86 86),Z1905,Z1905⟩,⟨Z2620,Z5750,Z2620,Z2620⟩⟩,⟨⟨Z269,Z3885,Z7320,Z269⟩,⟨Z1044,(R (R Z4768 u86 86) u90 90),Z1044,Z1044⟩,⟨Z2083,(R (R Z5200 u86 86) u90 90),Z2083,Z2083⟩,⟨Z2854,Z5844,Z2854,Z2854⟩⟩,⟨⟨Z459,Z4150,(R Z7683 u116 116),Z459⟩,⟨Z1341,Z4875,Z1341,Z1341⟩,⟨Z2246,(R Z5378 u90 90),Z2246,Z2246⟩,⟨(R u121 Z3058 121),Z6800,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z609,Z4356,Z609,Z609⟩,⟨(R u65 Z1698 65),(R Z4960 u78 78),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2420,Z5481,Z2420,Z2420⟩,⟨Z3471,Z6923,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3763,(R Z7165 u116 116),(R u65 Z62 65)⟩,⟨Z948,Z4667,Z948,Z948⟩,⟨(R Z1973 u118 118),(R Z5087 u90 90),(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R Z2663 u116 116),Z5768,(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨(R u71 Z321 71),Z4012,(R Z7442 u116 116),(R u71 Z321 71)⟩,⟨Z1129,(R Z4793 u90 90),Z1129,Z1129⟩,⟨(R u46 Z2147 46),(R Z5266 u86 86),(R u46 Z2147 46),(R u46 Z2147 46)⟩,⟨Z2874,Z5869,Z2874,Z2874⟩⟩,⟨⟨Z514,(R Z4196 u86 86),(R Z7825 u116 116),Z514⟩,⟨(R Z1391 u92 92),Z4893,(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨Z2274,(R Z5395 u90 90),Z2274,Z2274⟩,⟨(R (R Z3233 u61 61) u64 64),Z6825,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u7 Z707 7),(R Z4412 u93 93),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u100 Z1751 100),(R Z5004 u78 78),(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨(R Z2451 u79 79),Z5504,(R Z2451 u79 79),(R Z2451 u79 79)⟩,⟨Z3524,Z6970,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3805,Z7219,(R u71 (R u65 Z115 65) 71)⟩,⟨Z974,Z4730,Z974,Z974⟩,⟨(R u71 Z2010 71),Z5141,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R Z2691 u36 36),Z5787,(R Z2691 u36 36),(R Z2691 u36 36)⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4054 u78 78) u86 86),(R Z7550 u116 116),(R u7 Z342 7)⟩,⟨(R u71 Z1169 71),Z4811,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2194,(R Z5319 u90 90),Z2194,Z2194⟩,⟨(R (R Z2927 u116 116) u118 118),Z6736,(R (R Z2927 u116 116) u118 118),(R (R Z2927 u116 116) u118 118)⟩⟩,⟨⟨Z548,(R Z4278 u90 90),(R Z7849 u116 116),Z548⟩,⟨Z1458,(R Z4914 u78 78),Z1458,Z1458⟩,⟨Z2295,(R Z5411 u90 90),Z2295,Z2295⟩,⟨Z3333,Z6870,Z3333,Z3333⟩⟩,⟨⟨(R Z783 u32 32),Z4562,(R Z783 u32 32),(R Z783 u32 32)⟩,⟨(R u100 Z1793 100),(R Z5020 u78 78),(R u100 Z1793 100),(R u100 Z1793 100)⟩,⟨(R (R Z2501 u110 110) u128 128),(R Z5566 u93 93),(R (R Z2501 u110 110) u128 128),(R (R Z2501 u110 110) u128 128)⟩,⟨Z3570,(R Z7034 u116 116),Z3570,Z3570⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3647,Z7068,(R u1 Z14 1)⟩,⟨(R u65 Z856 65),Z4608,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R (R u100 Z1868 100) u116 116),(R Z5043 u78 78),(R (R u100 Z1868 100) u116 116),(R (R u100 Z1868 100) u116 116)⟩,⟨(R (R Z2581 u54 54) u58 58),Z5732,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3859,Z7291,(R u7 (R u1 Z205 1) 7)⟩,⟨Z1008,Z4753,Z1008,Z1008⟩,⟨(R u100 Z2062 100),Z5176,(R u100 Z2062 100),(R u100 Z2062 100)⟩,⟨Z2827,Z5822,Z2827,Z2827⟩⟩,⟨⟨(R u65 Z421 65),(R Z4104 u78 78),Z7627,(R u65 Z421 65)⟩,⟨Z1227,Z4863,Z1227,Z1227⟩,⟨Z2233,(R Z5366 u90 90),Z2233,Z2233⟩,⟨(R u57 Z3030 57),Z6772,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z579,Z4330,Z579,Z579⟩,⟨(R u96 Z1640 96),(R (R Z4945 u78 78) u90 90),(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨(R u62 (R u46 Z2364 46) 62),Z5464,(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,⟨Z3422,Z6896,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3719,Z7113,(R u65 Z31 65)⟩,⟨(R (R Z916 u86 86) u90 90),Z4644,(R (R Z916 u86 86) u90 90),(R (R Z916 u86 86) u90 90)⟩,⟨Z1920,(R Z5073 u90 90),Z1920,Z1920⟩,⟨Z2634,Z5755,Z2634,Z2634⟩⟩,⟨⟨(R (R Z297 u78 78) u86 86),(R Z3976 u78 78),Z7339,(R (R Z297 u78 78) u86 86)⟩,⟨(R (R Z1070 u86 86) u93 93),(R Z4775 u86 86),(R (R Z1070 u86 86) u93 93),(R (R Z1070 u86 86) u93 93)⟩,⟨(R u121 Z2112 121),(R (R Z5206 u86 86) u90 90),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z2858,Z5848,Z2858,Z2858⟩⟩,⟨⟨Z481,Z4162,(R Z7703 u116 116),Z481⟩,⟨Z1355,Z4880,Z1355,Z1355⟩,⟨Z2254,(R Z5382 u90 90),Z2254,Z2254⟩,⟨Z3071,Z6806,Z3071,Z3071⟩⟩,⟨⟨Z625,Z4362,Z625,Z625⟩,⟨(R u65 Z1704 65),(R Z4964 u78 78),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2427,Z5488,Z2427,Z2427⟩,⟨Z3489,Z6929,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3780,(R Z7170 u116 116),(R u65 Z66 65)⟩,⟨Z956,Z4676,Z956,Z956⟩,⟨Z1977,Z5094,Z1977,Z1977⟩,⟨Z2668,Z5772,Z2668,Z2668⟩⟩,⟨⟨(R u71 Z328 71),Z4022,Z7482,(R u71 Z328 71)⟩,⟨(R u7 Z1139 7),(R Z4797 u90 90),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2164,(R Z5275 u86 86),Z2164,Z2164⟩,⟨Z2878,Z6714,Z2878,Z2878⟩⟩,⟨⟨Z519,(R Z4236 u86 86),(R Z7830 u116 116),Z519⟩,⟨(R u28 Z1397 28),Z4897,(R u28 Z1397 28),(R u28 Z1397 28)⟩,⟨Z2278,(R Z5399 u90 90),Z2278,Z2278⟩,⟨Z3256,(R Z6837 u116 116),Z3256,Z3256⟩⟩,⟨⟨(R u7 Z716 7),(R Z4420 u93 93),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1755,(R Z5008 u78 78),Z1755,Z1755⟩,⟨(R u46 Z2455 46),Z5508,(R u46 Z2455 46),(R u46 Z2455 46)⟩,⟨Z3530,(R Z6980 u116 116),Z3530,Z3530⟩⟩⟩,⟨⟨⟨Z141,Z3821,Z7224,Z141⟩,⟨(R u28 Z978 28),(R (R Z4735 u78 78) u90 90),(R u28 Z978 28),(R u28 Z978 28)⟩,⟨(R u71 Z2018 71),Z5148,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2738,Z5796,Z2738,Z2738⟩⟩,⟨⟨(R u71 Z362 71),(R Z4062 u78 78),Z7577,(R u71 Z362 71)⟩,⟨(R u71 Z1175 71),(R Z4819 u93 93),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2204,(R Z5323 u90 90),Z2204,Z2204⟩,⟨(R u57 Z2941 57),Z6747,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z553,(R Z4288 u90 90),Z553,Z553⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z4919 u78 78),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2310,(R Z5415 u90 90),Z2310,Z2310⟩,⟨Z3352,(R Z6879 u116 116),Z3352,Z3352⟩⟩,⟨⟨(R u96 Z803 96),Z4571,(R u96 Z803 96),(R u96 Z803 96)⟩,⟨(R u100 Z1799 100),(R Z5026 u78 78),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R (R Z2506 u110 110) u128 128),Z5708,(R (R Z2506 u110 110) u128 128),(R (R Z2506 u110 110) u128 128)⟩,⟨Z3586,Z7040,Z3586,Z3586⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3663,Z7075,(R u1 Z18 1)⟩,⟨Z877,Z4616,Z877,Z877⟩,⟨Z1879,(R Z5048 u78 78),Z1879,Z1879⟩,⟨Z2596,Z5737,Z2596,Z2596⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3866,Z7298,(R u71 (R u65 Z231 65) 71)⟩,⟨(R (R Z1020 u92 92) u116 116),Z4760,(R (R Z1020 u92 92) u116 116),(R (R Z1020 u92 92) u116 116)⟩,⟨Z2070,Z5184,Z2070,Z2070⟩,⟨Z2838,Z5831,Z2838,Z2838⟩⟩,⟨⟨(R u65 Z428 65),(R Z4114 u78 78),Z7639,(R u65 Z428 65)⟩,⟨(R u57 Z1239 57),Z4867,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2237,(R Z5370 u90 90),Z2237,Z2237⟩,⟨(R u57 Z3034 57),Z6778,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z590,Z4338,Z590,Z590⟩,⟨(R u1 Z1663 1),(R (R Z4949 u78 78) u90 90),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2401,Z5468,Z2401,Z2401⟩,⟨Z3428,Z6900,Z3428,Z3428⟩⟩⟩,⟨⟨⟨Z35,Z3729,Z7124,Z35⟩,⟨Z935,Z4650,Z935,Z935⟩,⟨Z1925,(R Z5079 u90 90),Z1925,Z1925⟩,⟨Z2655,Z5759,Z2655,Z2655⟩⟩,⟨⟨(R u7 Z306 7),(R Z3986 u90 90),(R Z7368 u116 116),(R u7 Z306 7)⟩,⟨Z1077,(R Z4783 u86 86),Z1077,Z1077⟩,⟨(R u121 Z2121 121),(R Z5215 u86 86),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z2863,Z5852,Z2863,Z2863⟩⟩,⟨⟨(R Z490 u90 90),Z4177,(R Z7728 u116 116),(R Z490 u90 90)⟩,⟨Z1381,Z4884,Z1381,Z1381⟩,⟨(R Z2263 u36 36),(R Z5387 u90 90),(R Z2263 u36 36),(R Z2263 u36 36)⟩,⟨(R (R (R Z3118 u116 116) u122 122) u128 128),Z6812,(R (R (R Z3118 u116 116) u122 122) u128 128),(R (R (R Z3118 u116 116) u122 122) u128 128)⟩⟩,⟨⟨(R (R Z651 u79 79) u93 93),(R Z4380 u93 93),(R (R Z651 u79 79) u93 93),(R (R Z651 u79 79) u93 93)⟩,⟨(R Z1736 u36 36),(R (R Z4970 u78 78) u93 93),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨Z2432,Z5494,Z2432,Z2432⟩,⟨Z3501,Z6937,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3787,Z7185,(R u65 Z70 65)⟩,⟨Z966,Z4692,Z966,Z966⟩,⟨(R u7 Z1987 7),Z5098,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2675,Z5779,Z2675,Z2675⟩⟩,⟨⟨Z334,Z4030,Z7490,Z334⟩,⟨(R u7 Z1146 7),Z4803,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R (R Z2183 u110 110) u122 122),(R Z5297 u86 86),(R (R Z2183 u110 110) u122 122),(R (R Z2183 u110 110) u122 122)⟩,⟨Z2897,Z6725,Z2897,Z2897⟩⟩,⟨⟨Z535,(R Z4252 u86 86),(R Z7838 u116 116),Z535⟩,⟨(R u28 Z1404 28),Z4902,(R u28 Z1404 28),(R u28 Z1404 28)⟩,⟨(R u100 Z2282 100),(R Z5403 u90 90),(R u100 Z2282 100),(R u100 Z2282 100)⟩,⟨(R (R Z3260 u125 125) u128 128),Z6856,(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨(R u7 Z723 7),Z4528,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1763,(R Z5012 u78 78),Z1763,Z1763⟩,⟨Z2463,(R Z5542 u93 93),Z2463,Z2463⟩,⟨Z3546,Z6991,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3825,Z7231,(R Z165 u36 36)⟩,⟨Z982,(R Z4741 u78 78),Z982,Z982⟩,⟨(R u71 Z2023 71),Z5152,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R (R Z2744 u54 54) u61 61),Z5800,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4078 u78 78),Z7601,(R u71 Z366 71)⟩,⟨Z1195,Z4851,Z1195,Z1195⟩,⟨Z2212,(R (R Z5329 u90 90) u93 93),Z2212,Z2212⟩,⟨(R u121 Z2956 121),Z6752,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z557,(R Z4296 u90 90),Z557,Z557⟩,⟨Z1569,(R (R Z4927 u78 78) u86 86),Z1569,Z1569⟩,⟨Z2339,(R Z5424 u93 93),Z2339,Z2339⟩,⟨Z3359,(R Z6883 u116 116),Z3359,Z3359⟩⟩,⟨⟨(R u1 Z814 1),Z4580,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u100 Z1846 100),(R Z5030 u78 78),(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R u57 Z2518 57),Z5712,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3596,Z7050,Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3689,(R Z7080 u116 116),(R u65 Z22 65)⟩,⟨Z888,Z4622,Z888,Z888⟩,⟨Z1898,(R Z5055 u78 78),Z1898,Z1898⟩,⟨(R (R Z2611 u118 118) u122 122),Z5742,(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩⟩,⟨⟨Z262,Z3881,Z7308,Z262⟩,⟨Z1027,Z4764,Z1027,Z1027⟩,⟨(R u100 Z2074 100),Z5192,(R u100 Z2074 100),(R u100 Z2074 100)⟩,⟨Z2850,Z5840,Z2850,Z2850⟩⟩,⟨⟨Z440,(R Z4126 u90 90),Z7670,Z440⟩,⟨(R u121 Z1277 121),Z4871,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2241,(R Z5374 u90 90),Z2241,Z2241⟩,⟨(R u121 Z3048 121),Z6793,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R Z596 u92 92),Z4348,(R Z596 u92 92),(R Z596 u92 92)⟩,⟨(R u65 Z1689 65),(R Z4956 u78 78),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2409,Z5475,Z2409,Z2409⟩,⟨Z3446,Z6918,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3755,Z7147,(R u1 Z39 1)⟩,⟨Z942,Z4658,Z942,Z942⟩,⟨(R u46 Z1933 46),(R Z5083 u90 90),(R u46 Z1933 46),(R u46 Z1933 46)⟩,⟨Z2659,Z5764,Z2659,Z2659⟩⟩,⟨⟨(R u7 Z316 7),(R Z3994 u93 93),(R Z7421 u116 116),(R u7 Z316 7)⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z4789 u90 90),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u121 Z2128 121),(R Z5220 u86 86),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z2868,Z5862,Z2868,Z2868⟩⟩,⟨⟨Z496,Z4184,(R Z7815 u116 116),Z496⟩,⟨Z1387,Z4888,Z1387,Z1387⟩,⟨Z2269,(R Z5391 u90 90),Z2269,Z2269⟩,⟨(R (R (R (R Z3123 u92 92) u116 116) u122 122) u128 128),Z6818,(R (R (R (R Z3123 u92 92) u116 116) u122 122) u128 128),(R (R (R (R Z3123 u92 92) u116 116) u122 122) u128 128)⟩⟩,⟨⟨(R u46 Z659 46),(R Z4394 u93 93),(R u46 Z659 46),(R u46 Z659 46)⟩,⟨Z1744,(R (R Z4975 u78 78) u93 93),Z1744,Z1744⟩,⟨Z2441,Z5500,Z2441,Z2441⟩,⟨Z3517,Z6947,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3799,Z7199,(R u7 (R u1 Z89 1) 7)⟩,⟨Z970,Z4712,Z970,Z970⟩,⟨(R u7 Z1995 7),(R Z5111 u93 93),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2684,Z5783,Z2684,Z2684⟩⟩,⟨⟨(R u7 Z338 7),Z4040,Z7511,(R u7 Z338 7)⟩,⟨(R u71 Z1161 71),Z4807,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R (R Z2188 u110 110) u122 122),(R (R Z5313 u90 90) u93 93),(R (R Z2188 u110 110) u122 122),(R (R Z2188 u110 110) u122 122)⟩,⟨(R (R Z2904 u54 54) u64 64),Z6730,(R (R Z2904 u54 54) u64 64),(R (R Z2904 u54 54) u64 64)⟩⟩,⟨⟨(R Z544 u79 79),(R (R Z4260 u90 90) u93 93),(R Z7844 u116 116),(R Z544 u79 79)⟩,⟨(R u28 Z1414 28),(R Z4906 u78 78),(R u28 Z1414 28),(R u28 Z1414 28)⟩,⟨(R u100 Z2286 100),(R Z5407 u90 90),(R u100 Z2286 100),(R u100 Z2286 100)⟩,⟨Z3319,Z6866,Z3319,Z3319⟩⟩,⟨⟨Z773,Z4548,Z773,Z773⟩,⟨(R Z1789 u36 36),(R Z5016 u78 78),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R Z2479 u64 64),(R Z5549 u93 93),(R Z2479 u64 64),(R Z2479 u64 64)⟩,⟨Z3551,Z7027,Z3551,Z3551⟩⟩⟩,⟨⟨⟨(R u100 Z183 100),Z3829,Z7262,(R u100 Z183 100)⟩,⟨Z986,(R Z4745 u78 78),Z986,Z986⟩,⟨(R Z2052 u36 36),Z5159,(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨Z2764,Z5810,Z2764,Z2764⟩⟩,⟨⟨(R u71 Z370 71),(R Z4088 u78 78),Z7609,(R u71 Z370 71)⟩,⟨(R Z1204 u32 32),Z4855,(R Z1204 u32 32),(R Z1204 u32 32)⟩,⟨Z2220,(R (R Z5335 u90 90) u93 93),Z2220,Z2220⟩,⟨(R u121 Z2963 121),Z6760,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u28 Z563 28),(R Z4304 u90 90),(R u28 Z563 28),(R u28 Z563 28)⟩,⟨Z1579,(R (R Z4935 u78 78) u86 86),Z1579,Z1579⟩,⟨(R (R Z2346 u110 110) u125 125),Z5456,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3382,Z6887,Z3382,Z3382⟩⟩,⟨⟨(R u65 Z840 65),Z4588,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u100 Z1853 100),(R Z5035 u78 78),(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨(R u121 Z2542 121),Z5716,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3611,Z7056,Z3611,Z3611⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3642,Z7064,(R u1 Z7 1)⟩,⟨(R u65 Z851 65),Z4600,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R (R u100 Z1865 100) u116 116),(R Z5040 u78 78),(R (R u100 Z1865 100) u116 116),(R (R u100 Z1865 100) u116 116)⟩,⟨(R u121 Z2551 121),Z5726,(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨Z188,Z3839,(R Z7288 u116 116),Z188⟩,⟨Z997,(R Z4750 u78 78),Z997,Z997⟩,⟨Z2058,Z5172,Z2058,Z2058⟩,⟨(R Z2771 u125 125),Z5819,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4100 u78 78),Z7624,(R u1 Z398 1)⟩,⟨(R u96 Z1217 96),Z4860,(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨Z2228,(R Z5363 u90 90),Z2228,Z2228⟩,⟨(R u57 Z3021 57),Z6767,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z574,(R Z4310 u90 90),Z574,Z574⟩,⟨(R (R Z1605 u79 79) u93 93),(R (R Z4942 u78 78) u90 90),(R (R Z1605 u79 79) u93 93),(R (R Z1605 u79 79) u93 93)⟩,⟨(R u62 (R u46 Z2358 46) 62),Z5461,(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,⟨Z3390,Z6893,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3696,(R Z7093 u116 116),(R u65 Z28 65)⟩,⟨(R Z913 u86 86),Z4636,(R Z913 u86 86),(R Z913 u86 86)⟩,⟨Z1911,(R Z5067 u86 86),Z1911,Z1911⟩,⟨Z2623,Z5752,Z2623,Z2623⟩⟩,⟨⟨Z286,Z3886,Z7329,Z286⟩,⟨Z1046,(R Z4769 u86 86),Z1046,Z1046⟩,⟨(R u57 Z2086 57),(R (R Z5201 u86 86) u90 90),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z2855,Z5845,Z2855,Z2855⟩⟩,⟨⟨Z461,Z4154,Z7684,Z461⟩,⟨(R u28 Z1346 28),Z4876,(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨Z2248,(R Z5379 u90 90),Z2248,Z2248⟩,⟨(R u121 Z3059 121),Z6802,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z615,Z4358,Z615,Z615⟩,⟨(R u65 Z1700 65),(R Z4961 u78 78),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2423,Z5482,Z2423,Z2423⟩,⟨Z3472,Z6925,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3775,Z7167,(R u65 Z63 65)⟩,⟨Z950,Z4668,Z950,Z950⟩,⟨(R (R Z1974 u110 110) u118 118),Z5091,(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨(R Z2664 u116 116),Z5769,(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨(R u71 Z322 71),Z4014,Z7443,(R u71 Z322 71)⟩,⟨(R u7 Z1132 7),(R Z4794 u90 90),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u46 Z2149 46),(R Z5268 u86 86),(R u46 Z2149 46),(R u46 Z2149 46)⟩,⟨Z2875,Z5871,Z2875,Z2875⟩⟩,⟨⟨Z515,(R Z4212 u86 86),Z7826,Z515⟩,⟨(R Z1392 u92 92),Z4894,(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2275,(R Z5396 u90 90),Z2275,Z2275⟩,⟨(R (R Z3234 u61 61) u64 64),Z6826,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u7 Z710 7),(R Z4414 u93 93),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u100 Z1752 100),(R Z5005 u78 78),(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R Z2452 u79 79),Z5505,(R Z2452 u79 79),(R Z2452 u79 79)⟩,⟨Z3525,Z6973,Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3806,Z7220,(R u71 (R u65 Z125 65) 71)⟩,⟨(R u28 Z975 28),Z4732,(R u28 Z975 28),(R u28 Z975 28)⟩,⟨(R u71 Z2012 71),Z5143,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R Z2692 u36 36),Z5788,(R Z2692 u36 36),(R Z2692 u36 36)⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4056 u78 78) u86 86),(R Z7562 u116 116),(R u7 Z343 7)⟩,⟨(R u71 Z1171 71),Z4812,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2196,(R Z5320 u90 90),Z2196,Z2196⟩,⟨(R (R Z2928 u118 118) u128 128),Z6741,(R (R Z2928 u118 118) u128 128),(R (R Z2928 u118 118) u128 128)⟩⟩,⟨⟨(R u28 Z549 28),(R Z4282 u90 90),Z7850,(R u28 Z549 28)⟩,⟨Z1461,(R Z4915 u78 78),Z1461,Z1461⟩,⟨(R u46 Z2296 46),(R Z5412 u90 90),(R u46 Z2296 46),(R u46 Z2296 46)⟩,⟨Z3335,Z6871,Z3335,Z3335⟩⟩,⟨⟨(R Z784 u32 32),Z4564,(R Z784 u32 32),(R Z784 u32 32)⟩,⟨(R u100 Z1794 100),(R Z5021 u78 78),(R u100 Z1794 100),(R u100 Z1794 100)⟩,⟨(R (R Z2503 u110 110) u128 128),(R Z5570 u93 93),(R (R Z2503 u110 110) u128 128),(R (R Z2503 u110 110) u128 128)⟩,⟨Z3581,(R Z7036 u116 116),Z3581,Z3581⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3649,Z7069,(R u1 Z15 1)⟩,⟨Z859,Z4610,Z859,Z859⟩,⟨(R (R u100 Z1869 100) u116 116),(R Z5044 u78 78),(R (R u100 Z1869 100) u116 116),(R (R u100 Z1869 100) u116 116)⟩,⟨(R (R Z2582 u54 54) u58 58),Z5733,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3860,Z7293,(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1017 u92 92),Z4757,(R Z1017 u92 92),(R Z1017 u92 92)⟩,⟨(R u100 Z2067 100),Z5178,(R u100 Z2067 100),(R u100 Z2067 100)⟩,⟨Z2830,Z5823,Z2830,Z2830⟩⟩,⟨⟨(R u65 Z422 65),(R Z4106 u78 78),(R Z7630 u116 116),(R u65 Z422 65)⟩,⟨(R u96 Z1228 96),Z4864,(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2234,(R Z5367 u90 90),Z2234,Z2234⟩,⟨(R u57 Z3031 57),Z6773,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z581,Z4332,Z581,Z581⟩,⟨(R u96 (R u94 Z1646 94) 96),(R (R Z4946 u78 78) u90 90),(R u96 (R u94 Z1646 94) 96),(R u96 (R u94 Z1646 94) 96)⟩,⟨(R u62 (R u46 Z2365 46) 62),Z5465,(R u62 (R u46 Z2365 46) 62),(R u62 (R u46 Z2365 46) 62)⟩,⟨Z3424,Z6897,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3722,Z7114,(R u65 Z32 65)⟩,⟨Z917,Z4645,Z917,Z917⟩,⟨Z1921,(R (R Z5074 u90 90) u93 93),Z1921,Z1921⟩,⟨Z2635,Z5756,Z2635,Z2635⟩⟩,⟨⟨(R (R Z298 u78 78) u86 86),Z3978,Z7342,(R (R Z298 u78 78) u86 86)⟩,⟨(R Z1072 u86 86),(R Z4776 u86 86),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R u121 Z2115 121),(R (R Z5207 u86 86) u90 90),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z2859,Z5849,Z2859,Z2859⟩⟩,⟨⟨(R (R Z487 u78 78) u90 90),Z4168,Z7717,(R (R Z487 u78 78) u90 90)⟩,⟨Z1358,Z4881,Z1358,Z1358⟩,⟨Z2255,(R Z5383 u90 90),Z2255,Z2255⟩,⟨(R u28 Z3080 28),Z6807,(R u28 Z3080 28),(R u28 Z3080 28)⟩⟩,⟨⟨(R (R (R Z646 u78 78) u79 79) u93 93),Z4364,(R (R (R Z646 u78 78) u79 79) u93 93),(R (R (R Z646 u78 78) u79 79) u93 93)⟩,⟨Z1712,(R Z4965 u78 78),Z1712,Z1712⟩,⟨Z2428,Z5491,Z2428,Z2428⟩,⟨Z3491,Z6932,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3783,(R Z7172 u116 116),(R u65 Z67 65)⟩,⟨Z958,Z4680,Z958,Z958⟩,⟨(R u7 Z1981 7),Z5095,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2670,Z5773,Z2670,Z2670⟩⟩,⟨⟨(R u71 Z329 71),Z4023,(R Z7484 u116 116),(R u71 Z329 71)⟩,⟨(R u7 Z1141 7),(R Z4798 u90 90),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2166,(R Z5278 u86 86),Z2166,Z2166⟩,⟨Z2884,Z6715,Z2884,Z2884⟩⟩,⟨⟨Z522,(R Z4240 u86 86),Z7831,Z522⟩,⟨(R u28 Z1398 28),Z4898,(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨(R u100 Z2279 100),(R Z5400 u90 90),(R u100 Z2279 100),(R u100 Z2279 100)⟩,⟨Z3257,Z6849,Z3257,Z3257⟩⟩,⟨⟨(R u7 Z719 7),Z4516,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1756,(R Z5009 u78 78),Z1756,Z1756⟩,⟨(R u46 Z2456 46),(R Z5535 u93 93),(R u46 Z2456 46),(R u46 Z2456 46)⟩,⟨Z3531,Z6981,Z3531,Z3531⟩⟩⟩,⟨⟨⟨Z162,Z3822,(R Z7225 u116 116),Z162⟩,⟨(R u28 Z979 28),(R Z4736 u78 78),(R u28 Z979 28),(R u28 Z979 28)⟩,⟨(R u71 Z2019 71),Z5149,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R Z2740 u54 54) u61 61),Z5797,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4064 u78 78),(R Z7586 u116 116),(R u71 Z363 71)⟩,⟨Z1182,(R Z4824 u93 93),Z1182,Z1182⟩,⟨Z2206,(R Z5324 u90 90),Z2206,Z2206⟩,⟨(R u57 Z2946 57),Z6748,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u28 Z554 28),(R Z4290 u90 90),(R u28 Z554 28),(R u28 Z554 28)⟩,⟨Z1553,(R (R (R Z4921 u78 78) u86 86) u90 90),Z1553,Z1553⟩,⟨Z2332,(R Z5416 u90 90),Z2332,Z2332⟩,⟨Z3353,Z6880,Z3353,Z3353⟩⟩,⟨⟨(R u96 Z804 96),Z4572,(R u96 Z804 96),(R u96 Z804 96)⟩,⟨Z1805,(R Z5027 u78 78),Z1805,Z1805⟩,⟨Z2507,Z5709,Z2507,Z2507⟩,⟨Z3589,Z7041,Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3665,Z7076,(R u65 Z19 65)⟩,⟨Z879,Z4618,Z879,Z879⟩,⟨Z1893,(R Z5049 u78 78),Z1893,Z1893⟩,⟨(R (R (R Z2607 u116 116) u118 118) u122 122),Z5738,(R (R (R Z2607 u116 116) u118 118) u122 122),(R (R (R Z2607 u116 116) u118 118) u122 122)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3868,Z7300,(R u71 (R u65 Z232 65) 71)⟩,⟨(R (R Z1021 u92 92) u116 116),Z4761,(R (R Z1021 u92 92) u116 116),(R (R Z1021 u92 92) u116 116)⟩,⟨Z2071,Z5185,Z2071,Z2071⟩,⟨Z2839,Z5837,Z2839,Z2839⟩⟩,⟨⟨(R u65 Z430 65),(R Z4116 u78 78),(R Z7641 u116 116),(R u65 Z430 65)⟩,⟨(R u57 Z1242 57),Z4868,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2238,(R Z5371 u90 90),Z2238,Z2238⟩,⟨(R u121 Z3045 121),Z6787,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R Z593 u92 92),Z4340,(R Z593 u92 92),(R Z593 u92 92)⟩,⟨(R u1 Z1666 1),(R (R Z4950 u78 78) u90 90),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2402,Z5469,Z2402,Z2402⟩,⟨Z3430,Z6901,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3752,(R Z7126 u116 116),(R u1 Z36 1)⟩,⟨Z938,Z4652,Z938,Z938⟩,⟨(R u46 Z1926 46),(R Z5080 u90 90),(R u46 Z1926 46),(R u46 Z1926 46)⟩,⟨Z2656,Z5760,Z2656,Z2656⟩⟩,⟨⟨(R u7 Z310 7),(R Z3988 u90 90),Z7392,(R u7 Z310 7)⟩,⟨Z1079,(R Z4784 u90 90),Z1079,Z1079⟩,⟨(R u121 Z2123 121),(R Z5216 u86 86),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z2864,Z5854,Z2864,Z2864⟩⟩,⟨⟨(R (R Z491 u78 78) u90 90),Z4179,Z7729,(R (R Z491 u78 78) u90 90)⟩,⟨Z1384,Z4885,Z1384,Z1384⟩,⟨(R Z2264 u36 36),(R Z5388 u90 90),(R Z2264 u36 36),(R Z2264 u36 36)⟩,⟨(R (R (R (R Z3119 u92 92) u116 116) u122 122) u128 128),Z6814,(R (R (R (R Z3119 u92 92) u116 116) u122 122) u128 128),(R (R (R (R Z3119 u92 92) u116 116) u122 122) u128 128)⟩⟩,⟨⟨Z653,(R Z4384 u93 93),Z653,Z653⟩,⟨(R u100 Z1740 100),(R (R Z4971 u78 78) u93 93),(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨Z2433,Z5496,Z2433,Z2433⟩,⟨Z3503,Z6939,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3789,(R Z7186 u116 116),(R u65 Z71 65)⟩,⟨Z967,Z4696,Z967,Z967⟩,⟨(R u7 Z1990 7),Z5099,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2677,Z5780,Z2677,Z2677⟩⟩,⟨⟨(R u7 Z335 7),Z4032,(R Z7499 u116 116),(R u7 Z335 7)⟩,⟨(R u7 Z1148 7),Z4804,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R (R Z2185 u110 110) u122 122),(R Z5298 u86 86),(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,⟨(R (R Z2899 u54 54) u64 64),Z6727,(R (R Z2899 u54 54) u64 64),(R (R Z2899 u54 54) u64 64)⟩⟩,⟨⟨(R Z540 u79 79),(R Z4254 u90 90),(R Z7840 u116 116),(R Z540 u79 79)⟩,⟨(R u28 Z1408 28),Z4903,(R u28 Z1408 28),(R u28 Z1408 28)⟩,⟨(R u100 Z2283 100),(R Z5404 u90 90),(R u100 Z2283 100),(R u100 Z2283 100)⟩,⟨(R (R Z3261 u125 125) u128 128),Z6863,(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨(R u7 Z725 7),Z4535,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1765,(R Z5013 u78 78),Z1765,Z1765⟩,⟨(R u46 Z2465 46),(R Z5543 u93 93),(R u46 Z2465 46),(R u46 Z2465 46)⟩,⟨Z3547,Z7001,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R Z166 u36 36),Z3826,Z7241,(R Z166 u36 36)⟩,⟨Z983,(R Z4742 u78 78),Z983,Z983⟩,⟨Z2030,Z5154,Z2030,Z2030⟩,⟨Z2757,Z5801,Z2757,Z2757⟩⟩,⟨⟨(R u71 Z367 71),(R Z4080 u78 78),Z7602,(R u71 Z367 71)⟩,⟨Z1198,Z4852,Z1198,Z1198⟩,⟨Z2213,(R (R Z5330 u90 90) u93 93),Z2213,Z2213⟩,⟨(R u121 Z2957 121),Z6756,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u28 Z558 28),(R Z4298 u90 90),(R u28 Z558 28),(R u28 Z558 28)⟩,⟨(R Z1574 u32 32),(R (R Z4929 u78 78) u86 86),(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨(R (R Z2342 u110 110) u125 125),(R Z5427 u93 93),(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3373,Z6884,Z3373,Z3373⟩⟩,⟨⟨(R u1 Z817 1),Z4582,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u100 Z1848 100),(R Z5031 u78 78),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u121 Z2535 121),Z5713,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3606,(R Z7051 u116 116),Z3606,Z3606⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3690,Z7081,(R u65 Z23 65)⟩,⟨Z894,Z4624,Z894,Z894⟩,⟨Z1899,(R Z5056 u78 78),Z1899,Z1899⟩,⟨(R (R (R Z2612 u116 116) u118 118) u122 122),Z5744,(R (R (R Z2612 u116 116) u118 118) u122 122),(R (R (R Z2612 u116 116) u118 118) u122 122)⟩⟩,⟨⟨Z265,Z3882,Z7309,Z265⟩,⟨Z1032,Z4765,Z1032,Z1032⟩,⟨(R u100 Z2075 100),(R (R Z5193 u86 86) u90 90),(R u100 Z2075 100),(R u100 Z2075 100)⟩,⟨Z2851,Z5841,Z2851,Z2851⟩⟩,⟨⟨Z452,(R Z4128 u90 90),Z7672,Z452⟩,⟨(R (R Z1282 u90 90) u93 93),Z4872,(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨Z2242,(R Z5375 u90 90),Z2242,Z2242⟩,⟨(R u121 Z3055 121),Z6794,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R Z597 u92 92),Z4350,(R Z597 u92 92),(R Z597 u92 92)⟩,⟨(R u65 Z1692 65),(R Z4957 u78 78),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2411,Z5476,Z2411,Z2411⟩,⟨Z3447,Z6919,Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3756,Z7155,(R u1 Z40 1)⟩,⟨Z943,Z4662,Z943,Z943⟩,⟨Z1937,(R Z5084 u90 90),Z1937,Z1937⟩,⟨(R Z2660 u116 116),Z5765,(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨(R u7 Z317 7),(R Z3996 u93 93),Z7433,(R u7 Z317 7)⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z4790 u90 90),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z2131,(R Z5258 u86 86),Z2131,Z2131⟩,⟨Z2869,Z5864,Z2869,Z2869⟩⟩,⟨⟨Z499,(R (R Z4192 u86 86) u90 90),(R Z7821 u116 116),Z499⟩,⟨(R Z1388 u92 92),Z4889,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R u100 Z2270 100),(R Z5392 u90 90),(R u100 Z2270 100),(R u100 Z2270 100)⟩,⟨Z3211,Z6820,Z3211,Z3211⟩⟩,⟨⟨(R u46 Z661 46),(R Z4396 u93 93),(R u46 Z661 46),(R u46 Z661 46)⟩,⟨Z1746,(R (R Z4977 u78 78) u93 93),Z1746,Z1746⟩,⟨Z2444,Z5501,Z2444,Z2444⟩,⟨Z3519,Z6955,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3800,(R Z7200 u116 116),(R u7 (R u1 Z99 1) 7)⟩,⟨Z971,Z4716,Z971,Z971⟩,⟨(R u7 Z1996 7),(R Z5113 u93 93),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R Z2687 u36 36),Z5784,(R Z2687 u36 36),(R Z2687 u36 36)⟩⟩,⟨⟨(R u7 Z339 7),Z4042,Z7518,(R u7 Z339 7)⟩,⟨(R u71 Z1163 71),Z4808,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2189,(R Z5316 u90 90),Z2189,Z2189⟩,⟨Z2914,Z6731,Z2914,Z2914⟩⟩,⟨⟨(R Z545 u79 79),(R Z4272 u90 90),Z7845,(R Z545 u79 79)⟩,⟨(R (R u28 Z1415 28) u32 32),(R Z4910 u78 78),(R (R u28 Z1415 28) u32 32),(R (R u28 Z1415 28) u32 32)⟩,⟨Z2287,(R Z5408 u90 90),Z2287,Z2287⟩,⟨Z3322,(R Z6867 u116 116),Z3322,Z3322⟩⟩,⟨⟨(R Z779 u32 32),Z4554,(R Z779 u32 32),(R Z779 u32 32)⟩,⟨(R Z1790 u36 36),(R Z5017 u78 78),(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨Z2485,(R Z5551 u93 93),Z2485,Z2485⟩,⟨Z3564,Z7030,Z3564,Z3564⟩⟩⟩,⟨⟨⟨Z184,Z3830,(R Z7263 u116 116),Z184⟩,⟨(R u28 Z987 28),(R Z4746 u78 78),(R u28 Z987 28),(R u28 Z987 28)⟩,⟨(R Z2053 u36 36),Z5163,(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨(R (R Z2766 u118 118) u125 125),Z5814,(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩⟩,⟨⟨Z386,(R Z4092 u78 78),Z7612,Z386⟩,⟨Z1205,Z4856,Z1205,Z1205⟩,⟨Z2222,(R (R Z5336 u90 90) u93 93),Z2222,Z2222⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z6761,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨Z564,(R Z4305 u90 90),Z564,Z564⟩,⟨(R u96 Z1584 96),(R (R Z4936 u78 78) u86 86),(R u96 Z1584 96),(R u96 Z1584 96)⟩,⟨(R Z2347 u125 125),Z5457,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3384,Z6888,Z3384,Z3384⟩⟩,⟨⟨(R u65 Z843 65),Z4590,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u100 Z1855 100),(R Z5036 u78 78),(R u100 Z1855 100),(R u100 Z1855 100)⟩,⟨(R u121 Z2544 121),Z5717,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3612,Z7059,Z3612,Z3612⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41679 ok41679)
