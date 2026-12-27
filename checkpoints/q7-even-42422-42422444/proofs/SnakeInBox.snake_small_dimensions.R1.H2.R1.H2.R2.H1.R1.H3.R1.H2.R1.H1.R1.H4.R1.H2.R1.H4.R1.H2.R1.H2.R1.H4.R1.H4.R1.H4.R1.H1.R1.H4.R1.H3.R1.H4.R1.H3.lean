import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H3_R1_H4_R1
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
private def s35915 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3244351) (lf 90117) (lf 90117)) (node (lf 15637733541) (lf 1026906485001322524) (lf 15637733541) (lf 15637733541)) (node (lf 127008023109831) (lf 134699569807372) (lf 127008023109831) (lf 127008023109831)) (node (lf 130307497681093) (lf 7453340380972290916390) (lf 130307497681093) (lf 130307497681093))) (node (node (lf 42334217805837) (lf 3342697) (lf 42334217805837) (lf 42334217805837)) (node (lf 11879702699) (lf 1026919678603984948) (lf 11879702699) (lf 11879702699)) (node (lf 1495237412451287052) (lf 134705073340472) (lf 1495237412451287052) (lf 1495237412451287052)) (lf 1630363545429098538)) (node (node (lf 10182981059645083369476) (lf 98964099989515) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 104465887019174) (lf 102262635364410) (lf 104465887019174) (lf 104465887019174)) (node (lf 5839167571) (lf 891789696731086860) (lf 5839167571) (lf 5839167571)) (lf 1728691)) (node (node (lf 1286289) (lf 1026943869403299936) (lf 1286289) (lf 1286289)) (node (lf 35738356228145) (lf 112158240014412) (lf 35738356228145) (lf 35738356228145)) (node (lf 14832853149) (lf 747687700647411734) (lf 14832853149) (lf 14832853149)) (lf 3211535))) (node (node (node (lf 1204359) (lf 3195211) (lf 1204359) (lf 1204359)) (node (lf 129204361732267) (lf 954857686519414828) (lf 129204361732267) (lf 129204361732267)) (node (lf 57729796874249) (lf 134701314785302) (lf 57729796874249) (lf 57729796874249)) (node (lf 56631493189671) (lf 1071950177184972842) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 385041) (lf 3391859) (lf 385041) (lf 385041)) (node (lf 11215908654132681342992) (lf 8412580088802280210486) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 8707854109071898132620) (lf 1103509466953613406) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 15906726061)) (node (node (lf 85231410240267290920763402) (lf 102263910432826) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1414164371814629418) (lf 8412724209487914467392) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 186922681647124) (lf 738667308461096972) (lf 186922681647124) (lf 186922681647124)) (lf 16577781943)) (node (node (lf 6644097059) (lf 125352379449355) (lf 6644097059) (lf 6644097059)) (node (lf 13624729795) (lf 981902374564741206) (lf 13624729795) (lf 13624729795)) (node (lf 123710025195727) (lf 891820483057057814) (lf 123710025195727) (lf 123710025195727)) (lf 3244315))) (node (node (node (lf 2483134469) (lf 3473749) (lf 2483134469) (lf 2483134469)) (node (lf 1351106279510458380) (lf 8264961099116549947444) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 1663051) (lf 1103492970386636836) (lf 1663051) (lf 1663051)) (node (lf 135805726941383) (lf 1044939574134423608) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 1695883) (lf 112159246352395) (lf 1695883) (lf 1695883)) (node (lf 3959873587) (lf 963870383332311094) (lf 3959873587) (lf 3959873587)) (node (lf 14966989007) (lf 891803990382395400) (lf 14966989007) (lf 14966989007)) (lf 16040943823)) (node (node (lf 1286173) (lf 105562445381696) (lf 1286173) (lf 1286173)) (node (lf 12685107381) (lf 963880278936961096) (lf 12685107381) (lf 12685107381)) (node (lf 135804653068487) (lf 855760899175546892) (lf 135804653068487) (lf 135804653068487)) (lf 16510730462)) (node (node (lf 55528894275589) (lf 810733702350274588) (lf 55528894275589) (lf 55528894275589)) (node (lf 125907571876035) (lf 1026943867859796064) (lf 125907571876035) (lf 125907571876035)) (node (lf 15101321437) (lf 891797393312776218) (lf 15101321437) (lf 15101321437)) (lf 3162411))) (node (node (node (lf 9740205138888510980100) (lf 3375457) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 8707709976289488486564) (lf 8486403092794760036404) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 120410416439491) (lf 1103490771766001706) (lf 120410416439491) (lf 120410416439491)) (node (lf 66527500755017) (lf 1071984262045827128) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 11879456909) (lf 1026915279751708683) (lf 11879456909) (lf 11879456909)) (node (lf 1387137825643986964) (lf 8486403096093294919738) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 101553901283135817486237712) (lf 891820483057057800) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 974947)) (node (node (lf 4228112407) (lf 1008922874092453972) (lf 4228112407) (lf 4228112407)) (node (lf 11732417495893935570974) (lf 1053952272021405768) (lf 11732417495893935570974) (lf 11732417495893935570974)) (node (lf 1558297154224275482) (lf 3758276628) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3260675)) (node (node (lf 1368103) (lf 900805694897848348) (lf 1368103) (lf 1368103)) (node (lf 8412670172896167501956) (lf 134699569741832) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 15369789603) (lf 1044925280483213348) (lf 15369789603) (lf 15369789603)) (lf 3424565)))) (node (node (node (node (lf 155659) (lf 3195205) (lf 155659) (lf 155659)) (node (lf 127555161342116) (lf 85769960947740) (lf 127555161342116) (lf 127555161342116)) (node (lf 8486466157489772093574) (lf 1103478675124649996) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 130307497435301) (lf 8560172046994641551398) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 95118293082253) (lf 3457387) (lf 95118293082253) (lf 95118293082253)) (node (lf 11745452199) (lf 1053941276368257076) (lf 11745452199) (lf 11745452199)) (node (lf 121509793849541) (lf 1103509464806129726) (lf 121509793849541) (lf 121509793849541)) (lf 130307900137643)) (node (node (lf 10256777031044682629126) (lf 1008906381149601846) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 135252682399910) (lf 8486421113790339317824) (lf 135252682399910) (lf 135252682399910)) (node (lf 14698586323) (lf 1044912086343385100) (lf 14698586323) (lf 14698586323)) (lf 2007221)) (node (node (lf 15100780689) (lf 1053965465221333003) (lf 15100780689) (lf 15100780689)) (node (lf 12953575613) (lf 981901275053113428) (lf 12953575613) (lf 12953575613)) (node (lf 14832804045) (lf 909818389160312854) (lf 14832804045) (lf 14832804045)) (lf 3326223))) (node (node (node (lf 1335435) (lf 3391821) (lf 1335435) (lf 1335435)) (node (lf 129205167022243) (lf 981879284820557868) (lf 129205167022243) (lf 129205167022243)) (node (lf 12101532530700077006856) (lf 134704133701654) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 108203214782563847118798886) (lf 891809487940681776) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 385031) (lf 3539315) (lf 385031) (lf 385031)) (node (lf 11879702701) (lf 7822320307239519846454) (lf 11879702701) (lf 11879702701)) (node (lf 5436465227) (lf 909804095508938760) (lf 5436465227) (lf 5436465227)) (lf 1067481769849749676)) (node (node (lf 120407194837147) (lf 900825487650652224) (lf 120407194837147) (lf 120407194837147)) (node (lf 105016045559979) (lf 1026926275673751616) (lf 105016045559979) (lf 105016045559979)) (node (lf 14832804037) (lf 747674507715854348) (lf 14832804037) (lf 14832804037)) (lf 1693419988264484920)) (node (node (lf 12013838499) (lf 126451891093515) (lf 12013838499) (lf 12013838499)) (node (lf 15235375299) (lf 1026938370838528086) (lf 15235375299) (lf 15235375299)) (node (lf 15101321375) (lf 6272631660065350516762) (lf 15101321375) (lf 15101321375)) (lf 3473693))) (node (node (node (lf 4630814725) (lf 3408215) (lf 4630814725) (lf 4630814725)) (node (lf 103915728511147) (lf 837768494254080052) (lf 103915728511147) (lf 103915728511147)) (node (lf 58829040083011) (lf 1103512761596231716) (lf 58829040083011) (lf 58829040083011)) (node (lf 9076870068535266394310) (lf 936856480001851448) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 1433759) (lf 1008892087766876188) (lf 1433759) (lf 1433759)) (node (lf 12148170899) (lf 1008906379606097974) (lf 12148170899) (lf 12148170899)) (node (lf 16040714443) (lf 96760781733896) (lf 16040714443) (lf 16040714443)) (lf 1076488969238724782)) (node (node (lf 1279038238836817932) (lf 109958679560203) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 12953559213) (lf 8412724213885960978504) (lf 12953559213) (lf 12953559213)) (node (lf 1761493) (lf 936825693676175372) (lf 1761493) (lf 1761493)) (lf 135255903944894)) (node (node (lf 12148056227) (lf 7379517370382741323804) (lf 12148056227) (lf 12148056227)) (node (lf 125907840344261) (lf 1053965465624068192) (lf 125907840344261) (lf 125907840344261)) (node (lf 15101305041) (lf 8560172040397571784730) (lf 15101305041) (lf 15101305041)) (lf 3375405))) (node (node (node (lf 1138699) (lf 3375461) (lf 1138699) (lf 1138699)) (node (lf 8707709976289488437388) (lf 918833288083767348) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 8043708269824413548682) (lf 134701986021424) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 66528037642313) (lf 8560226106682844512324) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 14027202705) (lf 94567329038380) (lf 14027202705) (lf 14027202705)) (node (lf 134152566751396) (lf 918836586618650682) (lf 134152566751396) (lf 134152566751396)) (node (lf 123709085573321) (lf 1044943972181000200) (lf 123709085573321) (lf 123709085573321)) (lf 811059)) (node (node (lf 1302683) (lf 116557561593940) (lf 1302683) (lf 1302683)) (node (lf 106115691372719) (lf 963882478497087564) (lf 106115691372719) (lf 106115691372719)) (node (lf 121510733373595) (lf 96760781733908) (lf 121510733373595) (lf 121510733373595)) (lf 3514795)) (node (node (lf 10847144912192639614982) (lf 8265096193911231774748) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 56630687883331) (lf 134701314785288) (lf 56630687883331) (lf 56630687883331)) (node (lf 15772442819) (lf 7674737337554715590692) (lf 15772442819) (lf 15772442819)) (lf 3359031)))) (node (node (node (node (lf 548883) (lf 3260743) (lf 548883) (lf 548883)) (node (lf 15570698404) (lf 8412535047308448284716) (lf 15570698404) (lf 15570698404)) (node (lf 57729259987013) (lf 1103496267310956556) (lf 57729259987013) (lf 57729259987013)) (node (lf 9003074083391570215076) (lf 8560289140584953397286) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 112711552966797) (lf 3244399) (lf 112711552966797) (lf 112711552966797)) (node (lf 16040452263) (lf 837769593765707830) (lf 16040452263) (lf 16040452263)) (node (lf 130306155323589) (lf 1103512763743715396) (lf 130306155323589) (lf 130306155323589)) (lf 129207851638955)) (node (node (lf 1269787) (lf 100064618807350) (lf 1269787) (lf 1269787)) (node (lf 66524816023607) (lf 954868681635692608) (lf 66524816023607) (lf 66524816023607)) (node (lf 14430134467) (lf 76969572220940) (lf 14430134467) (lf 14430134467)) (lf 8121147447)) (node (node (lf 1843393) (lf 123153356161031) (lf 1843393) (lf 1843393)) (node (lf 1597507) (lf 1026937270790029396) (lf 1597507) (lf 1597507)) (node (lf 1826911) (lf 108856349229078) (lf 1826911) (lf 1826911)) (lf 3162391))) (node (node (node (lf 1597603) (lf 3539277) (lf 1597603) (lf 1597603)) (node (lf 8633913990596238000266) (lf 1035922479812231212) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 14027399367) (lf 1103509462390210586) (lf 14027399367) (lf 14027399367)) (node (lf 128108608643239) (lf 7305793455477668479024) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 81605370723245044590002182) (lf 3449251) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 11879686289) (lf 900819989085880374) (lf 11879686289) (lf 11879686289)) (node (lf 5302214727) (lf 108856348950536) (lf 5302214727) (lf 5302214727)) (lf 61030076833839)) (node (node (lf 120407194820755) (lf 1008911876090232843) (lf 120407194820755) (lf 120407194820755)) (node (lf 105015911211163) (lf 1053947873438023744) (lf 105015911211163) (lf 105015911211163)) (node (lf 52232641372183) (lf 7305676342096147333132) (lf 52232641372183) (lf 52232641372183)) (lf 1941725)) (node (node (lf 15235080355) (lf 128650914381835) (lf 15235080355) (lf 15235080355)) (node (lf 46734412161093) (lf 1053959968602800214) (lf 46734412161093) (lf 46734412161093)) (node (lf 14967070927) (lf 747682204297248794) (lf 14967070927) (lf 14967070927)) (lf 3195173))) (node (node (node (lf 1105927) (lf 3391835) (lf 1105927) (lf 1105927)) (node (lf 103915460059277) (lf 7896071253637961613364) (lf 103915460059277) (lf 103915460059277)) (node (lf 99740291233317385855918090) (lf 1103489671985922086) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 9076870068535266164902) (lf 1044943972181000248) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 1187857) (lf 85771236081692) (lf 1187857) (lf 1187857)) (node (lf 12550824099) (lf 1026920778652483638) (lf 12550824099) (lf 12550824099)) (node (lf 8781650092566125297862) (lf 104457765847048) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 7584211025)) (node (node (lf 14832345243) (lf 109960491892808) (lf 14832345243) (lf 14832345243)) (node (lf 12684992669) (lf 8486529204579442917448) (lf 12684992669) (lf 12684992669)) (node (lf 15101239497) (lf 7453340366678639755276) (lf 15101239497) (lf 15101239497)) (lf 925793)) (node (node (lf 11611185285) (lf 819740901605031964) (lf 11611185285) (lf 11611185285)) (node (lf 117111747289221) (lf 1035953266674679908) (lf 117111747289221) (lf 117111747289221)) (node (lf 1859683) (lf 765702100364902436) (lf 1859683) (lf 1859683)) (lf 3506477))) (node (node (node (lf 614411) (lf 3506533) (lf 614411) (lf 614411)) (node (lf 4228259887) (lf 8412679166894570913844) (lf 4228259887) (lf 4228259887)) (node (lf 8634058124478159274122) (lf 1103496269726875696) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 128108608659657) (lf 8781695128555888640080) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 1812127763) (lf 837768496066019380) (lf 1812127763) (lf 1812127763)) (node (lf 34638441930775) (lf 981886981401952314) (lf 34638441930775) (lf 34638441930775)) (node (lf 123709085524113) (lf 693631310173995020) (lf 123709085524113) (lf 123709085524113)) (lf 2007267)) (node (node (lf 14966579355) (lf 117655261069323) (lf 14966579355) (lf 14966579355)) (node (lf 12953575583) (lf 1008918474770874444) (lf 12953575583) (lf 12953575583)) (node (lf 999920078253867210) (lf 909834881834975252) (lf 999920078253867210) (lf 999920078253867210)) (lf 3260681)) (node (node (lf 12282290339) (lf 963856089681149980) (lf 12282290339) (lf 12282290339)) (node (lf 98531217821735768159698950) (lf 134702925594632) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 57731139264581) (lf 855775192826708006) (lf 57731139264581) (lf 57731139264581)) (lf 3277113)))) (node (node (node (node (lf 1138821) (lf 3424585) (lf 1138821) (lf 1138821)) (node (lf 90067113590792198824411146) (lf 864785693971841068) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 57729259986953) (lf 134703462531092) (lf 57729259986953) (lf 57729259986953)) (node (lf 61029942616135) (lf 855777391849963562) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 7527046286980976582794) (lf 3408241) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 62125695688749) (lf 7822284278442500816950) (lf 62125695688749) (lf 62125695688749)) (node (lf 130305886822541) (lf 1103496271471706186) (lf 130305886822541) (lf 130305886822541)) (lf 1062978719843958954)) (node (node (lf 50029725442067) (lf 1026922978682372154) (lf 50029725442067) (lf 50029725442067)) (node (lf 1405189058732695604) (lf 963875881427320896) (lf 1405189058732695604) (lf 1405189058732695604)) (node (lf 8043744303020015894674) (lf 693631312187310092) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 2023655)) (node (node (lf 2617548835) (lf 1053967664244621323) (lf 2617548835) (lf 2617548835)) (node (lf 13356277955) (lf 1053958868554301524) (lf 13356277955) (lf 13356277955)) (node (lf 52232909938767) (lf 127550328602646) (lf 52232909938767) (lf 52232909938767)) (lf 3293463))) (node (node (node (lf 1409359877) (lf 3342673) (lf 1409359877) (lf 1409359877)) (node (lf 26941055131661) (lf 7527091336166825705524) (lf 26941055131661) (lf 26941055131661)) (node (lf 128107132035269) (lf 134701180715044) (lf 128107132035269) (lf 128107132035269)) (node (lf 128108608413863) (lf 891817184522125368) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 1433745) (lf 3219847) (lf 1433745) (lf 1433745)) (node (lf 1466419) (lf 954863184077553718) (lf 1466419) (lf 1466419)) (node (lf 7449731143) (lf 891802890870751240) (lf 7449731143) (lf 7449731143)) (lf 13503521126143666798638)) (node (node (lf 8043492070650799079562) (lf 105562445316160) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 855787295844155546) (lf 918844283200045128) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 14430134471) (lf 8560054939110678544396) (lf 14430134471) (lf 14430134471)) (lf 16577847519)) (node (node (lf 1351717) (lf 9329115248) (lf 1351717) (lf 1351717)) (node (lf 55530505150469) (lf 1026940569861783642) (lf 55530505150469) (lf 55530505150469)) (node (lf 8265145767599913156766) (lf 7453250302382673575962) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 3227943))) (node (node (node (lf 581639) (lf 3539291) (lf 581639) (lf 581639)) (node (lf 130304007577741) (lf 864790092018352180) (lf 130304007577741) (lf 130304007577741)) (node (lf 129206509478091) (lf 1103512761730449446) (lf 129206509478091) (lf 129206509478091)) (node (lf 66527500755045) (lf 999913472794427448) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 3288473609) (lf 954857688331354156) (lf 3288473609) (lf 3288473609)) (node (lf 31339638579237) (lf 1053942376416755766) (lf 31339638579237) (lf 31339638579237)) (node (lf 62128917192781) (lf 114354578456584) (lf 62128917192781) (lf 62128917192781)) (lf 7584161841)) (node (node (lf 1302559) (lf 112159515082828) (lf 1302559) (lf 1302559)) (node (lf 35738356244511) (lf 8634112164368642523208) (lf 35738356244511) (lf 35738356244511)) (node (lf 123159665344712) (lf 7674737324360576057356) (lf 123159665344712) (lf 123159665344712)) (lf 3187075)) (node (node (lf 15369281669) (lf 8412580074508629049372) (lf 15369281669) (lf 15369281669)) (node (lf 7822338331541218279556) (lf 1053968764158951526) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 6913024067) (lf 8560081973902582349860) (lf 6913024067) (lf 6913024067)) (lf 3244337))) (node (node (node (lf 1663115) (lf 3424615) (lf 1663115) (lf 1663115)) (node (lf 7449468971) (lf 981883682867068980) (lf 7449468971) (lf 7449468971)) (node (lf 42336231399437) (lf 134703328297016) (lf 42336231399437) (lf 42336231399437)) (lf 128108541542600)) (node (node (lf 115460667555987) (lf 1008905281906409524) (lf 115460667555987) (lf 115460667555987)) (node (lf 93696104730989123407855654) (lf 1026922977138868282) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1008921229322190992) (lf 792710503452540940) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 2023635)) (node (node (lf 15100797085) (lf 119854284357643) (lf 15100797085) (lf 15100797085)) (node (lf 12819292335) (lf 1035940071998275660) (lf 12819292335) (lf 12819292335)) (node (lf 999919527894007962) (lf 936859778536783892) (lf 999919527894007962) (lf 999919527894007962)) (lf 3195149)) (node (node (lf 15503646887) (lf 1008892085954936860) (lf 15503646887) (lf 15503646887)) (node (lf 127007486189767) (lf 134704133701640) (lf 127007486189767) (lf 127007486189767)) (node (lf 1603336999258325028) (lf 936839987327336486) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3473723))))) (node (node (node (node (node (lf 155653) (lf 3350935) (lf 155653) (lf 155653)) (node (lf 15637815463) (lf 1035913683719208988) (lf 15637815463) (lf 15637815463)) (node (lf 7896134315035445444742) (lf 1103472078054785036) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 125909316706469) (lf 8560145025396877279270) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 80999653353768227677749252) (lf 3359083) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 11879702695) (lf 1026919679140855860) (lf 11879702695) (lf 11879702695)) (node (lf 1495239061920055308) (lf 134705744511032) (lf 1495239061920055308) (lf 1495239061920055308)) (lf 1630363545428901930)) (node (node (lf 47832446984211) (lf 98965375615028) (lf 47832446984211) (lf 47832446984211)) (node (lf 1107989974220161190) (lf 900825486107148352) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 6107603027) (lf 909804095509004300) (lf 6107603027) (lf 6107603027)) (lf 1108019663920054450)) (node (node (lf 1581213) (lf 1026943867054456843) (lf 1581213) (lf 1581213)) (node (lf 4362592305) (lf 8265105231896812109908) (lf 4362592305) (lf 4362592305)) (node (lf 15101305045) (lf 90163711868950) (lf 15101305045) (lf 15101305045)) (lf 3244303))) (node (node (node (lf 1335431) (lf 3244363) (lf 1335431) (lf 1335431)) (node (lf 129204227498147) (lf 954857687056285740) (lf 129204227498147) (lf 129204227498147)) (node (lf 12101532530700077023300) (lf 134701985955862) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 61029808136231) (lf 8560199070791429079082) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 647185) (lf 3424627) (lf 647185) (lf 647185)) (node (lf 11216124826914795126800) (lf 8486367065097252634678) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 8707854107422429315212) (lf 1103512766159634536) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 15906676941)) (node (node (lf 85232590831888008332066826) (lf 102263642062906) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1414164371814629402) (lf 1008911877164236864) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 1531270608053633044) (lf 7010501415318493364236) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 16577650871)) (node (node (lf 3422904355) (lf 125353654681700) (lf 3422904355) (lf 3422904355)) (node (lf 14161600707) (lf 1008923971792142422) (lf 14161600707) (lf 14161600707)) (node (lf 15101321435) (lf 936856480001851414) (lf 15101321435) (lf 15101321435)) (lf 3375389))) (node (node (node (lf 4630618117) (lf 3490133) (lf 4630618117) (lf 4630618117)) (node (lf 1351104630041640972) (lf 8486322028001467220020) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 50033081294923) (lf 1103496268921569316) (lf 50033081294923) (lf 50033081294923)) (node (lf 135805726941351) (lf 1071961172301299768) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 1302663) (lf 117656804573195) (lf 1302663) (lf 1302663)) (node (lf 12282405043) (lf 963870383869182006) (lf 12282405043) (lf 12282405043)) (node (lf 16040730831) (lf 936839987327189000) (lf 16040730831) (lf 16040730831)) (lf 16040943791)) (node (node (lf 15944730714125) (lf 1008916274136809483) (lf 15944730714125) (lf 15944730714125)) (node (lf 12685107373) (lf 963880279473832008) (lf 12685107373) (lf 12685107373)) (node (lf 1108007568553951430) (lf 882782497342423052) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 16510730430)) (node (node (lf 10773132750418740527108) (lf 810733702887145500) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 117111747289283) (lf 1026943868396666976) (lf 117111747289283) (lf 117111747289283)) (node (lf 15101321425) (lf 936833390257569818) (lf 15101321425) (lf 15101321425)) (lf 3195179))) (node (node (node (lf 9740205138888510980100) (lf 3440993) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 8707655931444491223180) (lf 900818889037381684) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 129206509461699) (lf 1103496269324222506) (lf 129206509461699) (lf 129206509461699)) (node (lf 66528037642341) (lf 8560226103384309628990) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 14026940557) (lf 1026915282369413164) (lf 14026940557) (lf 14026940557)) (node (lf 1387139475112755220) (lf 900822187572265018) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 101553901350691461298454544) (lf 936856480001851400) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (lf 974931)) (node (node (lf 6375596055) (lf 1026937269984591883) (lf 6375596055) (lf 6375596055)) (node (lf 11732412989545260630046) (lf 109959216758856) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 1558297154224209946) (lf 891797393312530452) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3318163)) (node (node (lf 56628540203047) (lf 900805695434719260) (lf 56628540203047) (lf 56628540203047)) (node (lf 1630279) (lf 16441835528) (lf 1630279) (lf 1630279)) (node (lf 15772475619) (lf 1071946878650089508) (lf 15772475619) (lf 15772475619)) (lf 3473717)))) (node (node (node (node (lf 286731) (lf 3162439) (lf 286731) (lf 286731)) (node (lf 127555161342116) (lf 8412526040109193527340) (lf 127555161342116) (lf 127555161342116)) (node (lf 8486466157489704943750) (lf 134699570102284) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 9003074085041039229124) (lf 7674737338654227218470) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 112711552868493) (lf 3506539) (lf 112711552868493) (lf 112711552868493)) (node (lf 12819226795) (lf 1053941276905127988) (lf 12819226795) (lf 12819226795)) (node (lf 130305886871749) (lf 1103490773510832196) (lf 130305886871749) (lf 130305886871749)) (lf 131407411962059)) (node (node (lf 10256777044238822162438) (lf 100064618741814) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 1107989974220161190) (lf 918839884616663104) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 14295916739) (lf 1071933684510261260) (lf 14295916739) (lf 14295916739)) (lf 2023543)) (node (node (lf 15101075613) (lf 123154362925152) (lf 15101075613) (lf 15101075613)) (node (lf 12953575601) (lf 1008922872280514644) (lf 12953575601) (lf 12953575601)) (node (lf 14832803997) (lf 1044926379994693654) (lf 14832803997) (lf 14832803997)) (lf 3522835))) (node (node (node (lf 1597579) (lf 3440973) (lf 1597579) (lf 1597579)) (node (lf 6862972516324592599178) (lf 1008900882047959084) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 114912455614661) (lf 134705744510998) (lf 114912455614661) (lf 114912455614661)) (node (lf 108203214755541699262988326) (lf 936845484885475376) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 385055) (lf 3252619) (lf 385055) (lf 385055)) (node (lf 106114751783085) (lf 7896107283534492270646) (lf 106114751783085) (lf 106114751783085)) (node (lf 5436465223) (lf 3758260232) (lf 5436465223) (lf 5436465223)) (lf 1957999)) (node (node (lf 102814874558611) (lf 900825483422728203) (lf 102814874558611) (lf 102814874558611)) (node (lf 105016045559963) (lf 1026926276210622528) (lf 105016045559963) (lf 105016045559963)) (node (lf 1098999269653364932) (lf 7453232280287582666764) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 2007277)) (node (node (lf 15235063971) (lf 126453166309478) (lf 15235063971) (lf 15235063971)) (node (lf 8338874188302428700867) (lf 1035945569556414550) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 122610245099727) (lf 738675005042491418) (lf 122610245099727) (lf 122610245099727)) (lf 3490077))) (node (node (node (lf 11074117765) (lf 3424599) (lf 11074117765) (lf 11074117765)) (node (lf 97318390292621) (lf 837768494790950964) (lf 97318390292621) (lf 97318390292621)) (node (lf 58829979623499) (lf 1103478676869480486) (lf 58829979623499) (lf 58829979623499)) (node (lf 9076870068535266394278) (lf 1044942872669356088) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 1695903) (lf 85769423388683) (lf 1695903) (lf 1695903)) (node (lf 12550856883) (lf 1008906380142968886) (lf 12550856883) (lf 12550856883)) (node (lf 14966972615) (lf 882802288551657480) (lf 14966972615) (lf 14966972615)) (lf 7584211049)) (node (node (lf 156132597465100) (lf 109960491827272) (lf 156132597465100) (lf 156132597465100)) (node (lf 12953559197) (lf 8486511190180933402696) (lf 12953559197) (lf 12953559197)) (node (lf 15101255881) (lf 1044912086343680012) (lf 15101255881) (lf 15101255881)) (lf 991345)) (node (node (lf 15369281699) (lf 7822239228152575868956) (lf 15369281699) (lf 15369281699)) (node (lf 125908377215173) (lf 1053965466160939104) (lf 125908377215173) (lf 125908377215173)) (node (lf 1843421) (lf 8560181047596826542106) (lf 1843421) (lf 1843421)) (lf 3391789))) (node (node (node (lf 106507) (lf 3391845) (lf 106507) (lf 106507)) (node (lf 1433647) (lf 954862084565925940) (lf 1433647) (lf 1433647)) (node (lf 8634004080183119200394) (lf 1103489672657010736) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 13282160193960349040712) (lf 8781695121958818873412) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 1204243) (lf 94566053412875) (lf 1204243) (lf 1204243)) (node (lf 134153036538020) (lf 954865383637680186) (lf 134153036538020) (lf 134153036538020)) (node (lf 123709085556937) (lf 1044946171204288520) (lf 123709085556937) (lf 123709085556937)) (lf 679987)) (node (node (lf 1564831) (lf 116556286296075) (lf 1564831) (lf 1564831)) (node (lf 106115691372703) (lf 981896876469731404) (lf 106115691372703) (lf 106115691372703)) (node (lf 122610245066955) (lf 108856349229076) (lf 122610245066955) (lf 122610245066955)) (lf 3178761)) (node (node (lf 10847144912193109417990) (lf 954848890426392604) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 98530627489893313900199942) (lf 134701583253512) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 15772442787) (lf 8191264186018032074788) (lf 15772442787) (lf 15772442787)) (lf 3408183)))) (node (node (node (node (lf 548899) (lf 3293511) (lf 548899) (lf 548899)) (node (lf 1400875) (lf 819749697698054188) (lf 1400875) (lf 1400875)) (node (lf 40136939708425) (lf 1103509461450686476) (lf 40136939708425) (lf 40136939708425)) (node (lf 9003074085041038983332) (lf 792726996664057898) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 6346382602072256233604) (lf 3285391) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 16040583343) (lf 837769594302578742) (lf 16040583343) (lf 16040583343)) (node (lf 114912724033677) (lf 1103496271203270726) (lf 114912724033677) (lf 114912724033677)) (lf 1071986469458690250)) (node (node (lf 32437673631771) (lf 100064887242806) (lf 32437673631771) (lf 32437673631771)) (node (lf 66524816023605) (lf 954868682172563520) (lf 66524816023605) (lf 66524816023605)) (node (lf 14430134419) (lf 909804095509020684) (lf 14430134419) (lf 14430134419)) (lf 7986798679)) (node (node (lf 15101075601) (lf 123154362990688) (lf 15101075601) (lf 15101075601)) (node (lf 4765294659) (lf 1026937271326900308) (lf 4765294659) (lf 4765294659)) (node (lf 53332690034775) (lf 111055640920086) (lf 53332690034775) (lf 53332690034775)) (lf 3211543))) (node (node (node (lf 7158066364012550996100) (lf 3178833) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8633913991695749628042) (lf 1053936878858616876) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 128107132035271) (lf 1103473179177041956) (lf 128107132035271) (lf 128107132035271)) (node (lf 131407277777095) (lf 7674728336952530599984) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 1187979) (lf 3473785) (lf 1187979) (lf 1187979)) (node (lf 106114751766673) (lf 918834387058524214) (lf 106114751766673) (lf 106114751766673)) (node (lf 6375989323) (lf 114354578178056) (lf 6375989323) (lf 6375989323)) (lf 13503521126143666995278)) (node (node (lf 120409073901723) (lf 1026926274868150283) (lf 120409073901723) (lf 120409073901723)) (node (lf 102816351084699) (lf 1053947873974894656) (lf 102816351084699) (lf 102816351084699)) (node (lf 12618104422856248672326) (lf 7453250294686092181516) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 1941693)) (node (node (lf 12013887651) (lf 128652189565034) (lf 12013887651) (lf 12013887651)) (node (lf 55530505183301) (lf 117655798153302) (lf 55530505183301) (lf 55530505183301)) (node (lf 14967070879) (lf 6494019610548032061466) (lf 14967070879) (lf 14967070879)) (lf 3309861))) (node (node (node (lf 73735) (lf 3440987) (lf 73735) (lf 73735)) (node (lf 130303739125901) (lf 8043645206227906461748) (lf 130303739125901) (lf 130303739125901)) (node (lf 99740291233317385788735498) (lf 1103490771497566246) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 9076870067985174806694) (lf 1071965570347876408) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1140957193) (lf 864785690750451723) (lf 1140957193) (lf 1140957193)) (node (lf 12550824083) (lf 1035927977370370102) (lf 12550824083) (lf 12550824083)) (node (lf 1712209) (lf 107756703383560) (lf 1712209) (lf 1712209)) (lf 7584210993)) (node (node (lf 12684861581) (lf 1026932871938015243) (lf 12684861581) (lf 12684861581)) (node (lf 7084401006900703232156) (lf 8634103157169387765832) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 1843413) (lf 7674728317161321299980) (lf 1843413) (lf 1843413)) (lf 925761)) (node (node (lf 15369347237) (lf 819740902141902876) (lf 15369347237) (lf 15369347237)) (node (lf 125907840311429) (lf 1053967664647323748) (lf 125907840311429) (lf 125907840311429)) (node (lf 6913040483) (lf 7453250307880231714852) (lf 6913040483) (lf 6913040483)) (lf 3522861))) (node (node (node (lf 1155211) (lf 3539301) (lf 1155211) (lf 1155211)) (node (lf 7449485359) (lf 8486466143189543338036) (lf 7449485359) (lf 7449485359)) (node (lf 1679437) (lf 1103509463866605616) (lf 1679437) (lf 1679437)) (lf 15638257893)) (node (node (lf 82814444134824463330082835) (lf 864790093561856052) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 31339772698647) (lf 8486511182484352008250) (lf 31339772698647) (lf 31339772698647)) (node (lf 1008921229322191048) (lf 738667307118788620) (lf 1008921229322191048) (lf 1008921229322191048)) (lf 2007251)) (node (node (lf 14966841503) (lf 117657073221718) (lf 14966841503) (lf 14966841503)) (node (lf 12819325111) (lf 8486529206778466173004) (lf 12819325111) (lf 12819325111)) (node (lf 999920078253867162) (lf 936856480001851412) (lf 999920078253867162) (lf 999920078253867162)) (lf 3293449)) (node (node (lf 15503515811) (lf 963856090218020892) (lf 15503515811) (lf 15503515811)) (node (lf 113812943986883) (lf 134703328296968) (lf 113812943986883) (lf 113812943986883)) (node (lf 57731139018789) (lf 882796790993584166) (lf 57731139018789) (lf 57731139018789)) (lf 3359035)))) (node (node (node (node (lf 1204357) (lf 3457353) (lf 1204357) (lf 1204357)) (node (lf 90068884478223274941366282) (lf 864785694508711980) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 57729796874309) (lf 134704133701652) (lf 57729796874309) (lf 57729796874309)) (node (lf 61029942616103) (lf 891806189405798442) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 7527046286980775231620) (lf 3457393) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 35737416605713) (lf 7896071254737473241142) (lf 35737416605713) (lf 35737416605713)) (node (lf 8707854109071898132676) (lf 1103509465611436106) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 1071985919098699946)) (node (node (lf 50031738724379) (lf 1026922976333217803) (lf 50031738724379) (lf 50031738724379)) (node (lf 1531963) (lf 8412697187890150195264) (lf 1531963) (lf 1531963)) (node (lf 1744981) (lf 7305604284502109274124) (lf 1744981) (lf 1744981)) (lf 2023639)) (node (node (lf 2885984291) (lf 125351842578443) (lf 2885984291) (lf 2885984291)) (node (lf 13624713411) (lf 1053958869091172436) (lf 13624713411) (lf 13624713411)) (node (lf 52232909938719) (lf 130849266139158) (lf 52232909938719) (lf 52232909938719)) (lf 3326231))) (node (node (node (lf 2483101701) (lf 3375445) (lf 2483101701) (lf 2483101701)) (node (lf 24741897609229) (lf 7822239241346715402292) (lf 24741897609229) (lf 24741897609229)) (node (lf 15638012101) (lf 1103486373316771876) (lf 15638012101) (lf 15638012101)) (node (lf 131407143526599) (lf 909831583300042808) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 1695889) (lf 3416479) (lf 1695889) (lf 1695889)) (node (lf 3691421747) (lf 954863184614424630) (lf 3691421747) (lf 3691421747)) (node (lf 7449862223) (lf 936838887815544840) (lf 7449862223) (lf 7449862223)) (lf 13503521126143398363182)) (node (node (lf 8043618172539944263818) (lf 105561169854471) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 846779546229620890) (lf 8486457146985404858440) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 14967038151) (lf 792710503989641228) (lf 14967038151) (lf 14967038151)) (lf 16577847487)) (node (node (lf 29140078338083) (lf 774704905331245084) (lf 29140078338083) (lf 29140078338083)) (node (lf 97926090784102505085681668) (lf 1035947768579670106) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1843297) (lf 8560054946807259938842) (lf 1843297) (lf 1843297)) (lf 3260711))) (node (node (node (lf 1368199) (lf 3162463) (lf 1368199) (lf 1368199)) (node (lf 103915460010125) (lf 864790092555223092) (lf 103915460010125) (lf 103915460010125)) (node (lf 120410282221763) (lf 1103478677137915946) (lf 120410282221763) (lf 120410282221763)) (node (lf 57731273498697) (lf 1044949469739221048) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 5435957257) (lf 963864887586111532) (lf 5435957257) (lf 5435957257)) (node (lf 31339638464533) (lf 100063612108854) (lf 31339638464533) (lf 31339638464533)) (node (lf 62128917192777) (lf 122052099375112) (lf 62128917192777) (lf 62128917192777)) (lf 62129454063665)) (node (node (lf 2080595991) (lf 112158239719435) (lf 2080595991) (lf 2080595991)) (node (lf 34638576148527) (lf 1035937872975020104) (lf 34638576148527) (lf 34638576148527)) (node (lf 1794139) (lf 7674755338759085572108) (lf 1794139) (lf 1794139)) (lf 3195139)) (node (node (lf 125906229502117) (lf 864776897878818844) (lf 125906229502117) (lf 125906229502117)) (node (lf 8412634141899923931268) (lf 1053968764695822438) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15504023779) (lf 855774093315080228) (lf 15504023779) (lf 15504023779)) (lf 3309873))) (node (node (node (lf 1155085) (lf 3457383) (lf 1155085) (lf 1155085)) (node (lf 4228243495) (lf 1008905280094470196) (lf 4228243495) (lf 4228243495)) (node (lf 44535388872717) (lf 134703462531128) (lf 44535388872717) (lf 44535388872717)) (lf 1925227)) (node (node (lf 29139004465157) (lf 98963563118603) (lf 29139004465157) (lf 29139004465157)) (node (lf 93696104730989123407855638) (lf 1026922977675739194) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1008921229322158224) (lf 76969572204556) (lf 1008921229322158224) (lf 1008921229322158224)) (lf 2023603)) (node (node (lf 1581215) (lf 119856096477274) (lf 1581215) (lf 1581215)) (node (lf 12819292319) (lf 1035940072535146572) (lf 12819292319) (lf 12819292319)) (node (lf 15101305051) (lf 1044949469739221012) (lf 15101305051) (lf 15101305051)) (lf 3244301)) (node (node (lf 127005875298467) (lf 1008892086491807772) (lf 127005875298467) (lf 127005875298467)) (node (lf 127008023060679) (lf 134705073340424) (lf 127008023060679) (lf 127008023060679)) (node (lf 1603338648727093284) (lf 999890383050047526) (lf 1603338648727093284) (lf 1603338648727093284)) (lf 3506491))))) (node (node (node (node (node (lf 286725) (lf 3547567) (lf 286725) (lf 286725)) (node (lf 15637815461) (lf 1035913684256079900) (lf 15637815461) (lf 15637815461)) (node (lf 8486430125394151096454) (lf 1103473177566429196) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 130307766132933) (lf 7305793449980110340134) (lf 130307766132933) (lf 130307766132933))) (node (node (lf 81000833945388945089052676) (lf 3391851) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 12819243183) (lf 1035926877858742324) (lf 12819243183) (lf 12819243183)) (node (lf 114912724082885) (lf 134706147213368) (lf 114912724082885) (lf 114912724082885)) (lf 1630361895557480490)) (node (node (lf 47832447049751) (lf 864791193073483830) (lf 47832447049751) (lf 47832447049751)) (node (lf 135252682399922) (lf 900825486644019264) (lf 135252682399922) (lf 135252682399922)) (node (lf 6107619411) (lf 936825693675880460) (lf 6107619411) (lf 6107619411)) (lf 2007269)) (node (node (lf 1843357) (lf 1026943869671735392) (lf 1843357) (lf 1843357)) (node (lf 4362543153) (lf 963886876006727764) (lf 4362543153) (lf 4362543153)) (node (lf 15101305037) (lf 855774093314916374) (lf 15101305037) (lf 15101305037)) (lf 3260687))) (node (node (node (lf 1597575) (lf 3342667) (lf 1597575) (lf 1597575)) (node (lf 129205167038635) (lf 963864885774172204) (lf 129205167038635) (lf 129205167038635)) (node (lf 12101424440460528091144) (lf 16442130454) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 65427854647335) (lf 855780690384846896) (lf 65427854647335) (lf 65427854647335))) (node (node (lf 253963) (lf 3473779) (lf 253963) (lf 253963)) (node (lf 11216124835161333678096) (lf 864791191529979958) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 8707854109071898083468) (lf 76967156219912) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 15906676909)) (node (node (lf 85232590957989897410068490) (lf 102262634921995) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1414164371814563866) (lf 1008911877701107776) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 186922681532436) (lf 7674584201973245181964) (lf 186922681532436) (lf 186922681532436)) (lf 8121147449)) (node (node (lf 11208532131) (lf 126451354222603) (lf 11208532131) (lf 11208532131)) (node (lf 15235342531) (lf 1008923972329013334) (lf 15235342531) (lf 15235342531)) (node (lf 15101321431) (lf 936857579513495574) (lf 15101321431) (lf 15101321431)) (lf 3391773))) (node (node (node (lf 2483200005) (lf 3539285) (lf 2483200005) (lf 2483200005)) (node (lf 1351106279510409228) (lf 819754095744565300) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 58829174317131) (lf 1103503965503078436) (lf 58829174317131) (lf 58829174317131)) (node (lf 131407143297191) (lf 891820483057057848) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1433735) (lf 864776899690758172) (lf 1433735) (lf 1433735)) (node (lf 12550840499) (lf 981884781841825846) (lf 12550840499) (lf 12550840499)) (node (lf 13893198023) (lf 93462246801416) (lf 13893198023) (lf 13893198023)) (lf 16040911055)) (node (node (lf 156132597514260) (lf 1026930675532202056) (lf 156132597514260) (lf 156132597514260)) (node (lf 12685107357) (lf 981894677446475848) (lf 12685107357) (lf 12685107357)) (node (lf 15101255893) (lf 891789696731381772) (lf 15101255893) (lf 15101255893)) (lf 16510599358)) (node (node (lf 10773348923200854310916) (lf 6863008536317934354460) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 125907840311491) (lf 1035951067114553440) (lf 125907840311491) (lf 125907840311491)) (node (lf 1843423) (lf 999883785980280858) (lf 1843423) (lf 1843423)) (lf 3244331))) (node (node (node (lf 1188989884648439812) (lf 3473761) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 8707709976289488486540) (lf 900818889574252596) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 129207314800843) (lf 1103509463463952426) (lf 129207314800843) (lf 129207314800843)) (node (lf 62129454227529) (lf 7674737355146901635140) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 1450129) (lf 1053936880133685292) (lf 1450129) (lf 1450129)) (node (lf 1098981675319574692) (lf 900822188109135930) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 114912858317001) (lf 1044942872669356040) (lf 114912858317001) (lf 114912858317001)) (lf 974899)) (node (node (lf 6375858207) (lf 1053958868151468043) (lf 6375858207) (lf 6375858207)) (node (lf 106115691405495) (lf 954875279242330188) (lf 106115691405495) (lf 106115691405495)) (node (lf 1558295504352788506) (lf 90163711868948) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3416479)) (node (node (lf 10846928735012479320070) (lf 918820093407363100) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 47834058006599) (lf 16441851912) (lf 47834058006599) (lf 47834058006599)) (node (lf 15504007363) (lf 7305793448880598712356) (lf 15504007363) (lf 15504007363)) (lf 3506485)))) (node (node (node (node (lf 548875) (lf 3211591) (lf 548875) (lf 548875)) (node (lf 15570616484) (lf 810742498443296812) (lf 15570616484) (lf 15570616484)) (node (lf 1646665) (lf 1103489670241091596) (lf 1646665) (lf 1646665)) (node (lf 9003074085041039229092) (lf 8560226090190170095654) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 95118293049477) (lf 3539307) (lf 95118293049477) (lf 95118293049477)) (node (lf 16040452267) (lf 98964100481076) (lf 16040452267) (lf 16040452267)) (node (lf 112713566560397) (lf 1103496271069052996) (lf 112713566560397) (lf 112713566560397)) (lf 131407411962027)) (node (node (lf 10256777044239291965446) (lf 100063074762763) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 35737953558581) (lf 918839885153534016) (lf 35737953558581) (lf 35737953558581)) (node (lf 14295916691) (lf 693631310174011404) (lf 14295916691) (lf 14295916691)) (lf 8121147495)) (node (node (lf 1581201) (lf 123152819290123) (lf 1581201) (lf 1581201)) (node (lf 12953559217) (lf 1008922872817385556) (lf 12953559217) (lf 12953559217)) (node (lf 14832738461) (lf 96760781733910) (lf 14832738461) (lf 14832738461)) (lf 3195157))) (node (node (node (lf 1335443) (lf 3457357) (lf 1335443) (lf 1335443)) (node (lf 8633859947400709554314) (lf 1008900882584829996) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 13490512069) (lf 1103475377529241626) (lf 13490512069) (lf 13490512069)) (node (lf 108203214782563847118569510) (lf 1044931877552980016) (lf 108203214782563847118569510) (lf 108203214782563847118569510))) (node (node (lf 647199) (lf 3375481) (lf 647199) (lf 647199)) (node (lf 12953460911) (lf 8486403093894271664182) (lf 12953460911) (lf 12953460911)) (node (lf 6376005711) (lf 3758276616) (lf 6376005711) (lf 6376005711)) (lf 62129856929895)) (node (node (lf 120407060603027) (lf 954868679756480523) (lf 120407060603027) (lf 120407060603027)) (node (lf 105015911276715) (lf 1035933474928508992) (lf 105015911276715) (lf 105015911276715)) (node (lf 1761367) (lf 765688906225369100) (lf 1761367) (lf 1761367)) (lf 2007261)) (node (node (lf 11476983971) (lf 128650377510923) (lf 11476983971) (lf 11476983971)) (node (lf 1613893) (lf 1035945570093285462) (lf 1613893) (lf 1613893)) (node (lf 14967070935) (lf 8560027925209495666714) (lf 14967070935) (lf 14967070935)) (lf 3522845))) (node (node (node (lf 13221601413) (lf 3490135) (lf 13221601413) (lf 13221601413)) (node (lf 130304007577771) (lf 7527136372163099492404) (lf 130304007577771) (lf 130304007577771)) (node (lf 99739700883462732043010058) (lf 134701314932774) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 8781695141208057757862) (lf 936857579513495608) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 1695919) (lf 85771236016156) (lf 1695919) (lf 1695919)) (node (lf 12282388643) (lf 8486529194683838267446) (lf 12282388643) (lf 12282388643)) (node (lf 16040714439) (lf 891809487940616200) (lf 16040714439) (lf 16040714439)) (lf 62129856913489)) (node (node (lf 10537361549) (lf 109960223457352) (lf 10537361549) (lf 10537361549)) (node (lf 12685058221) (lf 1008916275210747976) (lf 12685058221) (lf 12685058221)) (node (lf 1843415) (lf 1071933684510556172) (lf 1843415) (lf 1843415)) (lf 991329)) (node (node (lf 125905692565667) (lf 7896026204447548293148) (lf 125905692565667) (lf 125905692565667)) (node (lf 125907571875973) (lf 123153356292192) (lf 125907571875973) (lf 125907571875973)) (node (lf 15101305041) (lf 747687701855387684) (lf 15101305041) (lf 15101305041)) (lf 3440941))) (node (node (node (lf 221195) (lf 3424613) (lf 221195) (lf 221195)) (node (lf 3288719403) (lf 954862085102796852) (lf 3288719403) (lf 3288719403)) (node (lf 8634058124478226456714) (lf 1103490772168654896) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 13282196222757368004680) (lf 8560226107782356140102) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 1543675923) (lf 94567329103916) (lf 1543675923) (lf 1543675923)) (node (lf 1499191) (lf 963872582355566650) (lf 1499191) (lf 1499191)) (node (lf 114912724066449) (lf 1044949469739221000) (lf 114912724066449) (lf 114912724066449)) (lf 1666396739890462770)) (node (node (lf 1826975) (lf 1008923973604081750) (lf 1826975) (lf 1826975)) (node (lf 12953575607) (lf 981896877006602316) (lf 12953575607) (lf 12953575607)) (node (lf 122610245066907) (lf 114354578456596) (lf 122610245066907) (lf 122610245066907)) (lf 3211529)) (node (node (lf 88859811120685952352403462) (lf 954848890963263516) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 98531217785703672605851654) (lf 134701985955848) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 8634112179769926238370) (lf 765703199876530214) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3506487)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3342663) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 32438613270563) (lf 819749698234925100) (lf 32438613270563) (lf 32438613270563)) (node (lf 57729796874311) (lf 134701985955860) (lf 57729796874311) (lf 57729796874311)) (node (lf 1892455) (lf 7453277332776530870314) (lf 1892455) (lf 1892455))) (node (node (lf 7526974222789667537028) (lf 3309935) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 1450033) (lf 7379562420672666271798) (lf 1450033) (lf 1450033)) (node (lf 130306155323533) (lf 1103509465343000646) (lf 130306155323533) (lf 130306155323533)) (lf 1071986469458690218)) (node (node (lf 50029859676187) (lf 864793392365174842) (lf 50029859676187) (lf 50029859676187)) (node (lf 1405158271937331252) (lf 8486466149786613104704) (lf 1405158271937331252) (lf 1405158271937331252)) (node (lf 14698569923) (lf 6125012663782550487052) (lf 14698569923) (lf 14698569923)) (lf 7986798647)) (node (node (lf 1008911880251736208) (lf 123153356161035) (lf 1008911880251736208) (lf 1008911880251736208)) (node (lf 5033730115) (lf 1035944470044786772) (lf 5033730115) (lf 5033730115)) (node (lf 53332690034719) (lf 114354578456598) (lf 53332690034719) (lf 53332690034719)) (lf 3227927))) (node (node (node (lf 1089541) (lf 3244369) (lf 1089541) (lf 1089541)) (node (lf 1417261) (lf 94566053969964) (lf 1417261) (lf 1417261)) (node (lf 15638012103) (lf 1103475378200330276) (lf 15638012103) (lf 15638012103)) (node (lf 131407277777063) (lf 7674737344151785357360) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 1187975) (lf 3539321) (lf 1187975) (lf 1187975)) (node (lf 12953460881) (lf 918834387595395126) (lf 12953460881) (lf 12953460881)) (node (lf 7449731147) (lf 90163711868936) (lf 7449731147) (lf 7449731147)) (lf 13503521126143666995246)) (node (node (lf 120409073868947) (lf 105562176880704) (lf 120409073868947) (lf 120409073868947)) (node (lf 855787295844221098) (lf 105561170247744) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 12618104422856248672278) (lf 7674611223571009454092) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 1810621)) (node (node (lf 15235113123) (lf 9060679792) (lf 15235113123) (lf 15235113123)) (node (lf 55531042054213) (lf 1008926170815397978) (lf 55531042054213) (lf 55531042054213)) (node (lf 14967038159) (lf 765696602806763546) (lf 14967038159) (lf 14967038159)) (lf 3162407))) (node (node (node (lf 188423) (lf 3473755) (lf 188423) (lf 188423)) (node (lf 97318390243469) (lf 8265006135112823734324) (lf 97318390243469) (lf 97318390243469)) (node (lf 113813212455107) (lf 1103496269055787046) (lf 113813212455107) (lf 113813212455107)) (node (lf 1908841) (lf 936859778536783928) (lf 1908841) (lf 1908841))) (node (node (lf 3288473613) (lf 918828891312324652) (lf 3288473613) (lf 3288473613)) (node (lf 6863008549520194945170) (lf 1035927977907241014) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 53331750395977) (lf 108856349229064) (lf 53331750395977) (lf 53331750395977)) (lf 62129856716849)) (node (node (lf 14832345229) (lf 1026932874555457612) (lf 14832345229) (lf 14832345229)) (node (lf 1564735) (lf 1026930673720262728) (lf 1564735) (lf 1564735)) (node (lf 1745097) (lf 8191237151226128269324) (lf 1745097) (lf 1745097)) (lf 794689)) (node (node (lf 12148056197) (lf 837755300651417628) (lf 12148056197) (lf 12148056197)) (node (lf 125908377182341) (lf 1053967665184194660) (lf 125908377182341) (lf 125908377182341)) (node (lf 7181475939) (lf 8560054952304818077732) (lf 7181475939) (lf 7181475939)) (lf 3178801))) (node (node (node (lf 1269899) (lf 3359079) (lf 1269899) (lf 1269899)) (node (lf 3154468903) (lf 963869283820683316) (lf 3154468903) (lf 3154468903)) (node (lf 44535388921925) (lf 1103512762401538096) (lf 44535388921925) (lf 44535388921925)) (lf 15638257865)) (node (node (lf 12013756563) (lf 900818890580885556) (lf 12013756563) (lf 12013756563)) (node (lf 34638307581975) (lf 1008908578629353530) (lf 34638307581975) (lf 34638307581975)) (node (lf 8265082710607389065360) (lf 747674506507747340) (lf 8265082710607389065360) (lf 8265082710607389065360)) (lf 2007219)) (node (node (lf 1302685) (lf 117655797940235) (lf 1302685) (lf 1302685)) (node (lf 12819325103) (lf 1026932872743518284) (lf 12819325103) (lf 12819325103)) (node (lf 999920078253801626) (lf 1044942872669356052) (lf 999920078253801626) (lf 999920078253801626)) (lf 3326217)) (node (node (lf 12282355879) (lf 981870488190664732) (lf 12282355879) (lf 12282355879)) (node (lf 118210990497987) (lf 134703462531080) (lf 118210990497987) (lf 118210990497987)) (node (lf 1603338648727339076) (lf 891803990382542886) (lf 1603338648727339076) (lf 1603338648727339076)) (lf 3391803)))) (node (node (node (node (lf 1335429) (lf 3490121) (lf 1335429) (lf 1335429)) (node (lf 90068884532267569981440010) (lf 900814490990870572) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 44535120437257) (lf 134705744510996) (lf 44535120437257) (lf 44535120437257)) (node (lf 57731273252903) (lf 936842186350592042) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 139275) (lf 3482023) (lf 139275) (lf 139275)) (node (lf 62126769446957) (lf 8043645207327418089526) (lf 62126769446957) (lf 62126769446957)) (node (lf 8117504253868195217548) (lf 1103509466014089296) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 15906726117)) (node (node (lf 50031738740763) (lf 1053944576715079738) (lf 50031738740763) (lf 50031738740763)) (node (lf 34638576050203) (lf 981890279399964736) (lf 34638576050203) (lf 34638576050203)) (node (lf 46734814781461) (lf 7453178237092054122508) (lf 46734814781461) (lf 46734814781461)) (lf 2023607)) (node (node (lf 2886000675) (lf 125353654616164) (lf 2886000675) (lf 2886000675)) (node (lf 14161584323) (lf 116556286525524) (lf 14161584323) (lf 14161584323)) (node (lf 105784551419033653416149022) (lf 909831583300042774) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3162395))) (node (node (node (lf 4630585349) (lf 3391829) (lf 4630585349) (lf 4630585349)) (node (lf 26941055082509) (lf 7896026217641687826484) (lf 26941055082509) (lf 26941055082509)) (node (lf 15638077641) (lf 1103489671851704356) (lf 15638077641) (lf 15638077641)) (node (lf 131407143526567) (lf 936853181466918968) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 1302667) (lf 3383707) (lf 1302667) (lf 1302667)) (node (lf 3959857203) (lf 8265105215404137693238) (lf 3959857203) (lf 3959857203)) (node (lf 14027448523) (lf 91263223513096) (lf 14027448523) (lf 14027448523)) (lf 16040943847)) (node (node (lf 8043618171440365453450) (lf 105562176946240) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 855786745484361882) (lf 954873079682203720) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 16577650887) (lf 7453277316283856453644) (lf 16577650887) (lf 16577650887)) (lf 16577716415)) (node (node (lf 29140078338053) (lf 774704905868115996) (lf 29140078338053) (lf 29140078338053)) (node (lf 97926681079912863791333380) (lf 1053962167626055770) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 6510338129) (lf 8781415875692177211418) (lf 6510338129) (lf 6510338129)) (lf 3309863))) (node (node (node (lf 1630343) (lf 3318163) (lf 1630343) (lf 1630343)) (node (lf 130303739076749) (lf 8265042163909842763828) (lf 130303739076749) (lf 130303739076749)) (node (lf 129206375243971) (lf 134701583368234) (lf 129206375243971) (lf 129206375243971)) (node (lf 66528037642343) (lf 1071971067906097208) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 5436219409) (lf 1008900880973791243) (lf 5436219409) (lf 5436219409)) (node (lf 1387139475112869924) (lf 864793390553235514) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 53331750363153) (lf 127550328602632) (lf 53331750363153) (lf 53331750363153)) (lf 7583965233)) (node (node (lf 4228112411) (lf 112159515148364) (lf 4228112411) (lf 4228112411)) (node (lf 34638576148511) (lf 1035937873511891016) (lf 34638576148511) (lf 34638576148511)) (node (lf 52232909840411) (lf 8560199054298754662412) (lf 52232909840411) (lf 52232909840411)) (lf 3227907)) (node (node (lf 125905692565637) (lf 864776898415689756) (lf 125905692565637) (lf 125905692565637)) (node (lf 8412670170696942895236) (lf 126451891175526) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15772459235) (lf 891802890870915108) (lf 15772459235) (lf 15772459235)) (lf 3375413))) (node (node (node (lf 42334217707533) (lf 3228009) (lf 42334217707533) (lf 42334217707533)) (node (lf 7449468967) (lf 1008905280631341108) (lf 7449468967) (lf 7449468967)) (node (lf 1495239061920104516) (lf 134703730999352) (lf 1495239061920104516) (lf 1495239061920104516)) (lf 61030076604459)) (node (node (lf 46732801187861) (lf 98965375549492) (lf 46732801187861) (lf 46732801187861)) (node (lf 105015642841255) (lf 1035930176393625658) (lf 105015642841255) (lf 105015642841255)) (node (lf 1008921229187940496) (lf 855760899175251980) (lf 1008921229187940496) (lf 1008921229187940496)) (lf 1859795)) (node (node (lf 1843359) (lf 119854821228555) (lf 1843359) (lf 1843359)) (node (lf 7084410014100092207262) (lf 1053954470507790412) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 14832853205) (lf 765696601867108374) (lf 14832853205) (lf 14832853205)) (lf 3326221)) (node (node (lf 8486322024707295297670) (lf 8486529180390187106332) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 127007486173379) (lf 134705744510984) (lf 127007486173379) (lf 127007486173379)) (node (lf 128108474425541) (lf 1044926379994841126) (lf 128108474425541) (lf 128108474425541)) (lf 3522875))))) (node (node (node (node (node (lf 548869) (lf 3178821) (lf 548869) (lf 548869)) (node (lf 11812520100) (lf 1053928082765594652) (lf 11812520100) (lf 11812520100)) (node (lf 8486466154191170060422) (lf 1103475376589717516) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 128108474179749) (lf 7674728331454972461094) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 81000834017446539126980612) (lf 3441003) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 16040468655) (lf 1035926878395613236) (lf 16040468655) (lf 16040468655)) (node (lf 114912724082829) (lf 1103490773108179006) (lf 114912724082829) (lf 114912724082829)) (lf 131407546245291)) (node (node (lf 10256632915856606773254) (lf 963870384875814966) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 135252212596902) (lf 8412634137495366893632) (lf 135252212596902) (lf 135252212596902)) (node (lf 14430150867) (lf 999876089398591500) (lf 14430150867) (lf 14430150867)) (lf 2007253)) (node (node (lf 12953297041) (lf 1035951068658057312) (lf 12953297041) (lf 12953297041)) (node (lf 106115691421873) (lf 963886876543598676) (lf 106115691421873) (lf 106115691421873)) (node (lf 15101304989) (lf 91263223513110) (lf 15101304989) (lf 15101304989)) (lf 3293455))) (node (node (node (lf 1204363) (lf 3375437) (lf 1204363) (lf 1204363)) (node (lf 129204361715875) (lf 963864886311043116) (lf 129204361715875) (lf 129204361715875)) (node (lf 12101532526851584983048) (lf 134702925594646) (lf 12101532526851584983048) (lf 12101532526851584983048)) (node (lf 108203214782563847118798918) (lf 882802288551723056) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 385035) (lf 3506547) (lf 385035) (lf 385035)) (node (lf 11216124835161333661712) (lf 864791192066850870) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 1695823) (lf 76969572139016) (lf 1695823) (lf 1695823)) (lf 15906480301)) (node (node (lf 102815008792731) (lf 102263910498362) (lf 102815008792731) (lf 102815008792731)) (node (lf 1414162721943142426) (lf 8486529200181396406336) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 14295916741) (lf 8560027917512914272268) (lf 14295916741) (lf 14295916741)) (lf 8121032761)) (node (node (lf 11476967587) (lf 126453166243942) (lf 11476967587) (lf 11476967587)) (node (lf 14161633475) (lf 1026938370301657174) (lf 14161633475) (lf 14161633475)) (node (lf 15101321423) (lf 1044949469739221014) (lf 15101321423) (lf 15101321423)) (lf 3440925))) (node (node (node (lf 4630683653) (lf 3359063) (lf 4630683653) (lf 4630683653)) (node (lf 97318390292645) (lf 819754096281436212) (lf 97318390292645) (lf 97318390292645)) (node (lf 50032947060803) (lf 1103509463061299236) (lf 50032947060803) (lf 50032947060803)) (node (lf 135805189808295) (lf 909834881834975288) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 1695879) (lf 954848888546885643) (lf 1695879) (lf 1695879)) (node (lf 12148170915) (lf 981884782378696758) (lf 12148170915) (lf 12148170915)) (node (lf 14966972619) (lf 909820588183601160) (lf 14966972619) (lf 14966972619)) (lf 16040911023)) (node (node (lf 156132597514252) (lf 1035937874518523976) (lf 156132597514252) (lf 156132597514252)) (node (lf 12953559221) (lf 981894677983346760) (lf 12953559221) (lf 12953559221)) (node (lf 14430150857) (lf 909804095509299212) (lf 14430150857) (lf 14430150857)) (lf 15973728446)) (node (node (lf 11611185315) (lf 7084369465202851627036) (lf 11611185315) (lf 11611185315)) (node (lf 125908377182403) (lf 1035951067651424352) (lf 125908377182403) (lf 125908377182403)) (node (lf 15101321425) (lf 1044919782925074458) (lf 15101321425) (lf 15101321425)) (lf 3309867))) (node (node (node (lf 1188989885118226438) (lf 3514795) (lf 1188989885118226438) (lf 1188989885118226438)) (node (lf 8707709974640019669132) (lf 918833287546896436) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 129207314768067) (lf 1103512761998884906) (lf 129207314768067) (lf 129207314768067)) (node (lf 66527500738633) (lf 8560181070686570725444) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 1712273) (lf 94565516541963) (lf 1712273) (lf 1712273)) (node (lf 134153036538034) (lf 918836586081779770) (lf 134153036538034) (lf 134153036538034)) (node (lf 123709085573325) (lf 936857579513495560) (lf 123709085573325) (lf 123709085573325)) (lf 811091)) (node (node (lf 10551960982613777399830) (lf 116555749425163) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 12953575611) (lf 963882477960216652) (lf 12953575611) (lf 12953575611)) (node (lf 122610379350219) (lf 91263223513108) (lf 122610379350219) (lf 122610379350219)) (lf 3482023)) (node (node (lf 10847144907794593103878) (lf 918820093944234012) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 56630687899719) (lf 134701180551176) (lf 56630687899719) (lf 56630687899719)) (node (lf 15504007331) (lf 7674728330355460833316) (lf 15504007331) (lf 15504007331)) (lf 3522869)))) (node (node (node (node (lf 286739) (lf 3227975) (lf 286739) (lf 286739)) (node (lf 15570698406) (lf 810742498980167724) (lf 15570698406) (lf 15570698406)) (node (lf 44535120453701) (lf 1103490769752735756) (lf 44535120453701) (lf 44535120453701)) (node (lf 9003056068993060733092) (lf 8781587019075087368230) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 112711552835717) (lf 3162479) (lf 112711552835717) (lf 112711552835717)) (node (lf 12819226791) (lf 8264979114614571089974) (lf 12819226791) (lf 12819226791)) (node (lf 121510062301381) (lf 1103509465208782916) (lf 121510062301381) (lf 121510062301381)) (lf 131407411765419)) (node (node (lf 84023517546408279781031942) (lf 100064887177270) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 66524279136309) (lf 8265096213702441074752) (lf 66524279136309) (lf 66524279136309)) (node (lf 14698602707) (lf 747674506507763724) (lf 14698602707) (lf 14698602707)) (lf 8121147479)) (node (node (lf 1843345) (lf 123154631360608) (lf 1843345) (lf 1843345)) (node (lf 106115624304816) (lf 8486529211176512684116) (lf 106115624304816) (lf 106115624304816)) (node (lf 8265136760400524181660) (lf 104457765847062) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 3293461))) (node (node (node (lf 1597587) (lf 3490125) (lf 1597587) (lf 1597587)) (node (lf 8633913991695816810634) (lf 1026915281094344748) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 128106595147973) (lf 134700509626394) (lf 128106595147973) (lf 128106595147973)) (node (lf 128108608643271) (lf 1071953475719856176) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 647215) (lf 3408249) (lf 647215) (lf 647215)) (node (lf 12953460909) (lf 900819988549009462) (lf 12953460909) (lf 12953460909)) (node (lf 7449747535) (lf 107756703105032) (lf 7449747535) (lf 7449747535)) (lf 62129856929871)) (node (node (lf 120409073885339) (lf 1008911878707740736) (lf 120409073885339) (lf 120409073885339)) (node (lf 105015911276699) (lf 1035933475465379904) (lf 105015911276699) (lf 105015911276699)) (node (lf 52232641470535) (lf 7231889365801174908940) (lf 52232641470535) (lf 52232641470535)) (lf 2007229)) (node (node (lf 12013854883) (lf 128652189499498) (lf 12013854883) (lf 12013854883)) (node (lf 55530505150531) (lf 1053959968065929302) (lf 55530505150531) (lf 55530505150531)) (node (lf 122610245099679) (lf 6272640667264605274138) (lf 122610245099679) (lf 122610245099679)) (lf 3522847))) (node (node (node (lf 13221798021) (lf 3359067) (lf 13221798021) (lf 13221798021)) (node (lf 95119232770189) (lf 7822284277342989189172) (lf 95119232770189) (lf 95119232770189)) (node (lf 99740291179273090748661770) (lf 1103486373450989606) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 9076843046387410583718) (lf 999907975236206648) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 7600842271574581133446) (lf 85769960259595) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 12282388627) (lf 1026920778115612726) (lf 12282388627) (lf 12282388627)) (node (lf 16040845519) (lf 936845484885409800) (lf 16040845519) (lf 16040845519)) (lf 62129856913457)) (node (node (lf 12684861595) (lf 109959216431115) (lf 12684861595) (lf 12684861595)) (node (lf 12685058205) (lf 1008916275747618888) (lf 12685058205) (lf 12685058205)) (node (lf 1761481) (lf 7305766414088694906892) (lf 1761481) (lf 1761481)) (lf 991297)) (node (node (lf 12148121765) (lf 8264961085922410414108) (lf 12148121765) (lf 12148121765)) (node (lf 125908377247941) (lf 1035953266137808996) (lf 125908377247941) (lf 125908377247941)) (node (lf 1843409) (lf 7010510435711887654948) (lf 1843409) (lf 1843409)) (lf 3457325))) (node (node (node (lf 352267) (lf 3457381) (lf 352267) (lf 352267)) (node (lf 3288719399) (lf 8265105214304626065460) (lf 3288719399) (lf 3288719399)) (node (lf 8634058123378647646346) (lf 1103492971191943216) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 13282196226605860044872) (lf 8781587036667273412678) (lf 13282196226605860044872) (lf 13282196226605860044872))) (node (node (lf 1812111379) (lf 819754097288069172) (lf 1812111379) (lf 1812111379)) (node (lf 34638441930791) (lf 963872582892437562) (lf 34638441930791) (lf 34638441930791)) (node (lf 123709085556881) (lf 76967290503180) (lf 123709085556881) (lf 123709085556881)) (lf 2023669)) (node (node (lf 12819095707) (lf 117656804786262) (lf 12819095707) (lf 12819095707)) (node (lf 12953575599) (lf 1008918474234003532) (lf 12953575599) (lf 12953575599)) (node (lf 122610245001371) (lf 891817184522125332) (lf 122610245001371) (lf 122610245001371)) (lf 3227913)) (node (node (lf 11745419427) (lf 8265105201110486532124) (lf 11745419427) (lf 11745419427)) (node (lf 98531217821735768226848774) (lf 16442130440) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1876069) (lf 792724797640802342) (lf 1876069) (lf 1876069)) (lf 3178809)))) (node (node (node (node (lf 1106053) (lf 3408201) (lf 1106053) (lf 1106053)) (node (lf 58827831877675) (lf 837764096744439852) (lf 58827831877675) (lf 58827831877675)) (node (lf 44535120453641) (lf 134703328296980) (lf 44535120453641) (lf 44535120453641)) (node (lf 57731273482311) (lf 8560081977201117233194) (lf 57731273482311) (lf 57731273482311))) (node (node (lf 7527046280383705464964) (lf 3342703) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 35737416622125) (lf 7527136373262611120182) (lf 35737416622125) (lf 35737416622125)) (node (lf 121509793800333) (lf 1103512763877933126) (lf 121509793800333) (lf 121509793800333)) (lf 1071986469458493610)) (node (node (lf 32437539397651) (lf 1008908580441292858) (lf 32437539397651) (lf 32437539397651)) (node (lf 1405189058732695606) (lf 963875880890449984) (lf 1405189058732695606) (lf 1405189058732695606)) (node (lf 14698569875) (lf 6272586616372495335436) (lf 14698569875) (lf 14698569875)) (lf 7986667575)) (node (node (lf 1335331) (lf 123154631426144) (lf 1335331) (lf 1335331)) (node (lf 5033746499) (lf 1035944470581657684) (lf 5033746499) (lf 5033746499)) (node (lf 53332690001951) (lf 122052099375126) (lf 53332690001951) (lf 53332690001951)) (lf 3277079))) (node (node (node (lf 872488965) (lf 3293521) (lf 872488965) (lf 872488965)) (node (lf 26941055131685) (lf 7379517383576880857140) (lf 26941055131685) (lf 26941055131685)) (node (lf 14027399365) (lf 1103478676735262756) (lf 14027399365) (lf 14027399365)) (node (lf 135805324288199) (lf 8560199074089963962416) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 1302673) (lf 3187075) (lf 1302673) (lf 1302673)) (node (lf 864788446912544912) (lf 7896161326730020814902) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 6375989319) (lf 882795691481792520) (lf 6375989319) (lf 6375989319)) (lf 110620845065368920025317422)) (node (node (lf 6862900449933387776138) (lf 105560632983563) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 855787295844221082) (lf 918844282663174216) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 12618104419007622332438) (lf 8191120057635816423436) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 134156258083004)) (node (node (lf 8338730055520019054755) (lf 8053981195) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 55531042086981) (lf 1008926171352268890) (lf 55531042086981) (lf 55531042086981)) (node (lf 14967038111) (lf 7010528444612839030810) (lf 14967038111) (lf 14967038111)) (lf 3211559))) (node (node (node (lf 319495) (lf 3490139) (lf 319495) (lf 319495)) (node (lf 103915728511117) (lf 8486367063997741006900) (lf 103915728511117) (lf 103915728511117)) (node (lf 120410416455883) (lf 1103509463195516966) (lf 120410416455883) (lf 120410416455883)) (node (lf 62129454243941) (lf 1044946171204288568) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 5435957261) (lf 954857684640038923) (lf 5435957261) (lf 5435957261)) (node (lf 1482805) (lf 1053942375879884854) (lf 1482805) (lf 1482805)) (node (lf 62127843418185) (lf 111055640920072) (lf 62127843418185) (lf 62127843418185)) (lf 7584161873)) (node (node (lf 990895282651873420) (lf 112157702848523) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 35738356244535) (lf 1026930674257133640) (lf 35738356244535) (lf 35738356244535)) (node (lf 1843401) (lf 8560172032700990390284) (lf 1843401) (lf 1843401)) (lf 3162371)) (node (node (lf 15369412773) (lf 7896071240443822080028) (lf 15369412773) (lf 15369412773)) (node (lf 8412670172896167502018) (lf 125352379547748) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7181492323) (lf 792723698129174564) (lf 7181492323) (lf 7181492323)) (lf 3211569))) (node (node (node (lf 1400971) (lf 3408231) (lf 1400971) (lf 1400971)) (node (lf 4228243499) (lf 963869284357554228) (lf 4228243499) (lf 4228243499)) (node (lf 44535388921869) (lf 134702925594680) (lf 44535388921869) (lf 44535388921869)) (lf 15638241481)) (node (node (lf 14161240211) (lf 918833289358835764) (lf 14161240211) (lf 14161240211)) (node (lf 65424633159703) (lf 1008908579166224442) (lf 65424633159703) (lf 65424633159703)) (node (lf 941365585509941392) (lf 765688905285664780) (lf 941365585509941392) (lf 941365585509941392)) (lf 2023651)) (node (node (lf 12953313437) (lf 1026940568519524363) (lf 12953313437) (lf 12953313437)) (node (lf 12819325087) (lf 1026932873280389196) (lf 12819325087) (lf 12819325087)) (node (lf 990912328639266970) (lf 1044943972181000212) (lf 990912328639266970) (lf 990912328639266970)) (lf 3178765)) (node (node (lf 15503581351) (lf 981870488727535644) (lf 15503581351) (lf 15503581351)) (node (lf 127007083520195) (lf 134703730999304) (lf 127007083520195) (lf 127007083520195)) (node (lf 1603338648727339044) (lf 909818389160460326) (lf 1603338648727339044) (lf 1603338648727339044)) (lf 3440955)))) (node (node (node (node (lf 1597573) (lf 3162443) (lf 1597573) (lf 1597573)) (node (lf 102816082665643) (lf 900814491527741484) (lf 102816082665643) (lf 102816082665643)) (node (lf 57729259970569) (lf 134701180551190) (lf 57729259970569) (lf 57729259970569)) (node (lf 61029808365607) (lf 1044928579018096682) (lf 61029808365607) (lf 61029808365607))) (node (node (lf 253969) (lf 3359091) (lf 253969) (lf 253969)) (node (lf 62125695672337) (lf 8265006136212335362102) (lf 62125695672337) (lf 62125695672337)) (node (lf 8707800064226900869260) (lf 1103512764549021776) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 15906726093)) (node (node (lf 50031738707987) (lf 102262098051083) (lf 50031738707987) (lf 50031738707987)) (node (lf 32439015923739) (lf 981890279936835648) (lf 32439015923739) (lf 32439015923739)) (node (lf 186922681647172) (lf 8781343810401557757964) (lf 186922681647172) (lf 186922681647172)) (lf 16577781975)) (node (node (lf 3422871587) (lf 125352379449351) (lf 3422871587) (lf 3422871587)) (node (lf 15235326147) (lf 981902374027870294) (lf 15235326147) (lf 15235326147)) (node (lf 123710025195735) (lf 1044939574134423574) (lf 123710025195735) (lf 123710025195735)) (lf 3195163))) (node (node (node (lf 1409392645) (lf 3424597) (lf 1409392645) (lf 1409392645)) (node (lf 1351106279510458404) (lf 8043600170231632674868) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 1044949476249747652) (lf 1103490771363348516) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 127008828350631) (lf 999903577189630008) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 1433739) (lf 100064618266635) (lf 1433739) (lf 1433739)) (node (lf 3557187619) (lf 8486466144289054965814) (lf 3557187619) (lf 3557187619)) (node (lf 14027448519) (lf 882796790993436680) (lf 14027448519) (lf 14027448519)) (lf 131407411994799)) (node (node (lf 8043618172539877081226) (lf 105561169854475) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 12953559227) (lf 954873080219074632) (lf 12953559227) (lf 12953559227)) (node (lf 122609976631495) (lf 8560081960708442816524) (lf 122609976631495) (lf 122609976631495)) (lf 16040845503)) (node (node (lf 55528894341157) (lf 6715425576528734748700) (lf 55528894341157) (lf 55528894341157)) (node (lf 112713432342723) (lf 119854821408858) (lf 112713432342723) (lf 112713432342723)) (node (lf 193520556818512) (lf 855768595756941338) (lf 193520556818512) (lf 193520556818512)) (lf 3326247))) (node (node (node (lf 1188959098322862084) (lf 3342687) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 6936768500368374268044) (lf 8412616116499787612212) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 129207314784459) (lf 1103489672254357546) (lf 129207314784459) (lf 129207314784459)) (node (lf 62129454243913) (lf 1044957166320730168) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 1187981) (lf 1008900883859898412) (lf 1187981) (lf 1187981)) (node (lf 1387139475112869908) (lf 864793391090106426) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 101553310987325458780586000) (lf 130849266139144) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 13577312605488242360368)) (node (node (lf 6375596059) (lf 1008922871206674443) (lf 6375596059) (lf 6375596059)) (node (lf 96111964126363120197550110) (lf 1053952271484534856) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 1558297154224275530) (lf 8781559983183671934988) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3252619)) (node (node (lf 8412526040113556504708) (lf 8486403079600620503068) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 8412670172895966150788) (lf 128650914431082) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15369789635) (lf 936838887815708708) (lf 15369789635) (lf 15369789635)) (lf 3391797))) (node (node (node (lf 42334217674757) (lf 3309929) (lf 42334217674757) (lf 42334217674757)) (node (lf 7449600047) (lf 8486529193584326639668) (lf 7449600047) (lf 7449600047)) (node (lf 1495239061920104460) (lf 134704133701688) (lf 1495239061920104460) (lf 1495239061920104460)) (lf 1630363545429098570)) (node (node (lf 10182981046450943836164) (lf 98965107179572) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 135802505322663) (lf 1053944575440011322) (lf 135802505322663) (lf 135802505322663)) (node (lf 1728595) (lf 882782497342128140) (lf 1728595) (lf 1728595)) (lf 1859763)) (node (node (lf 15101075615) (lf 119856096542810) (lf 15101075615) (lf 15101075615)) (node (lf 1581121) (lf 1053954471044661324) (lf 1581121) (lf 1581121)) (node (lf 14832853197) (lf 84666153648150) (lf 14832853197) (lf 14832853197)) (lf 3162383)) (node (node (lf 11879637157) (lf 1026906484464451612) (lf 11879637157) (lf 11879637157)) (node (lf 127008023044291) (lf 134706147213320) (lf 127008023044291) (lf 127008023044291)) (node (lf 128108474425509) (lf 1071947978161717286) (lf 128108474425509) (lf 128108474425509)) (lf 3162431))))))
set_option maxRecDepth 524288 in
private def p35915 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x39f602d8e7c8f831f0410d4fbf8bbe0eaa7dec5e900653eee34f87369f731f8c3e7c89d0f9d3c7e06c8f1e8b9b12542e64fb78d461cda7dac6a704c13aae2e38eaa9f6710347bb440b80ba102a7b2c0e709ed3d5e13d805702ba3d5c7b24d938e6a0e3a3dcc2f3020d0d8e1b187b9115620026c4cd931b120bc46fb4d9385ea0bbc6c94825900620923cec8b70f393ec626184a09f5f00bc1ef4fad80ea05c47d3431581da0c527d5c03107bd3a3603b8e8c8f0b132c32941e780ae079a058c78501613ea607484bf019d3e9e0748fa58982033a7d1c2ad019d3d5e7ab88009f43014c7924f9f882e3e7636a84e09f3701bc7a34f9990161daa7cbc4331eed20363cf880c9f2b000c02fc05300bd3e4e23984f69f23189c45088769f1f1dac7a94f8d8b7a138a7b9c3971ee53cb679680b09e1309d47844f75901a208645c88208eff01dc14080ce88db01e4236406380a602c43bf88b70ed6018c0028f0c9e5f014c7ba480f81623cbc084478381621dfc3c188b711561dac4078f759eea0faa238c07908e13e2e02d8283019d3e2620e84de9f0705740368f829f0f014c7ba4f8585ea041a7c1c0f11f030bd47a34f7f806e021a3e2c76f0f893dbe06c84b11edd3dee2548053072e3dea7bec0531ef7105c1f64f79906613827b4c0cb016e3da27bbc5cf09f53dd600380608f131e240584f738cfa114a7b8c76f10693dbe20c875f80a61d7a7b6c77f01613c3678681e6914322ec45086ec9ed703640834f698b9e3d9e21884fa9e37014c78d4f65863a0d7a7b1c76f0fb1019e79180669ea7014c0334f1b8076017a3dec0531ea5041e029810710ba1ef40f2800f000a3c6a083c0530ee61e640834f2d9e5a07aa3c0c01501621e043ad47c790ba1f1a40ac80310293d867818f549ebf014c069808300c23d763b7877a9eb714142c98560843301bc10c47df91761f7a3fac8bb0fe91df641c88030ef9226e058889b00c1214645d88508f0f1e1c058483d917620f27acc2bd05bd3b1615e83228f831f0476282a09eaf22ac3dc8f089eab0af416e4f53883e00f40314f518986033a7a7c11b0fe70af43f94f4d916e1f027a5c19d0c4607b27a4c8ab0f711dbe455876e9e3f015c78f4f4780aa02c4797810e8fe70b740d883228faf22f43f947c38f861f5c15147df8fbe0b723bcc8b90ef13d162fb8f158dda3c544344f3d91721f0a796cf2d0f713ca602b8f3c8f6b02c4042877f116e1dda3b1c0d5047a0a8a3acc7b50f7a1d643b1876b10263ca27a1c78301611d7e058877f0f061d643af876b101e3ca679480629e8322ac4074f3f8f7a21744094f3d833a079a79dc3970a620fc279cc03701a63c923cac05501b202c43bf87830eb21d7c3b58795020f017c00181069e6f1de43ebc8b90fad3cd603c8f33897a033a795cf2b01613cc645587949e5f1e54796c8ab0f053cae3c28ebd020d1f6e3b187da9e53001c1f6431580aa0b6c18a81071e4f1fbc3c8c8b70f213c9602f8f238162226e44d876a9e2f3c5c3da4f2182b6041a78fc03900bd3c7645b87b48f3f22e43cf480b916e202a3c0c8b90f0104ee03a813a8f2f1e5c44987ba9e37041c02f8f198f223c5e45b876a8f1b22e43c64f15917a227a785c0771e153c4e02a81069e230b6c02281c29e1f1d8c3de488591762212786c7bd01621d8c3c34f0b851608ba784c19d03c93c1e15080b10faa226e45b877e8ecf1d9c44d4efb83ae2dea09fc075027d06c677d87f2835f06bc0d887029e0b046c0a24f03915e3c0645d87de9dfb1c2477e4eff8e260f9c2994efd85860b9a3f4c8bd0fd13bee45e87dc9df31c1c16282e69def140c29048a391461bb277ac7a7107f22c441f484f909e22f43d147658ac221443b288490a693bce2b083231de3215c43387fa9ddf20ec776c8bd109d3bae08d83269dd31584773c6ed10a622c44514ee58a663b8e41d8847917a211a770c33706720b441164edf85be1da63f287691086148276ec7a70fc322c43f04edb8e2e14d276cc5050ac117b6016802f0bd93b5e0da828d04593b561a587369da70a2c1154ed1851208b2403c5890d460f3c24d43bb8776005440388b70ead13f634f857f08be126a279c4f3017613f2767c5010a3d3b3600d802f07b106a60d481a706753b262658ec89d970d9c19b4e9787423a5a764c53b1d513b1e03c84c5074211c25bdc709068e0b925b9cb7316eb2dd432b866316f52dd65c0865916f12dce5bb8b750cba2dca762c8b70fa93b0e1a1833a8fff22dc3ff4ec186921cda75fc8111d7b224c3cb4ebb880a18be31786370e053ae61a082c505c93ade06080c700653ad60d481ab0e053ace02e84c508053ac651a834316013abe26780ce9d5b16142504eab89823aa60b685b89d4f1c6c5d2485b916e216a752c58509493a8e05a80c303293a8650d834315bd3a7e2e384c109f53a7606481949d37039415b4e998e3219e274bc079098a11a22e6c5cd0e6d3a4e03c839b1d253a5625f805d08560e642024e93890a12f42344e918b1a0d4439b4e8f8b1a1cda746c28d045d3a2e0d6822a9d13112c341486b917621aa743c6f30d4e3a162c287369d07112c2b244f18c8a39f2274c4e909e2033a740c0f7027139fe285850d006539f60d6828903f939ee282855e9cf313547394e77853a08fa73ac4d709b62dc2739c3e70845) (ReplayFast.packedGroup 6 0xf3c29550b783ae0ba285ac7230a8542ce0eb8210a1630d1c857c1d705d542b637e860d0c16013c1ce83d8a1570b0c17450a9879e1842853c1b11eb142963918304a147089476150a1907e1fda84fc5dd0d2542762bf845f0ae1426e2c09099825e15ca84bc5e10065425641f8520a12717842ef8032a12314242b8508f86861cda0bcc18902f2033a846c0fd029126a63e98242934b26a44d2508b8fae1e8a844c2250d29421e2ee860ca10b089419a5083905a2152840c2bd064d41fe0d3822c9c7701c40358e3aa0fb01c40379078a0f70abc1c74e3b89b211fa700c73d066d3676036806b028d36266ce8d891c7638024d4c74b135141e62ea8684a0ef132436450758a061592839c05710263d047878f430016079a838c071096a219a837c07301be033a836c7330e6a126a835c57f0aed41a61cc842d0805419e0268094a0cb0e5c20c9056a0c7132c0b4853f209e15b40c485b89f4b05b40738fa4a0c3015429888a31d7e043a82fc7910eed417601e80d9083e018282dc5e30d25416601e841320af0fb482acf9900c136766c48d9c9c770bd41798e3aa0a701d42d385a3019e008409c45ab8b56143c2b850518d4e128a827c56d1d01413638d8742a0970bc4789504982c20bd478950478a1e15ec2cf85708087035c021847b010d3fe634e8ff8a08b04dc09d80f70ae11f0e11b819b0f85410e3b58060a08300ec0304fbd8bd63ef2320c63b0c821c0a81fc58b0e6d40f615b903b84ae1cda81cc71d0e8140de1d283a30e0540d62e784f2a0670e3439b5031897e1012817c431080540b644788530abd40ae14282b6a0530a14813c0e507160ada812c5030abd3cfe79f81e8a0470b0c17250218996102a80fc42f080940763a889b8a0371c6c2d28744a03300dc20e847b00c2405e7ae8084a02b0a1c15b50138d3e1a62808c6c10e81403e2ee860aa01b0bbc7844ff381a63fca805c17306f9402614281731f4d3abe0b98eaea00f178c34c500587260faa801c235056d400601c805e9fff3db41ee4ffd85e63c827fdc26f0c361b3c35b4eaf85263aba7fcc5dd0d313cfe79f83ee9fef0af41904ff585da0df27f9c03700bd3fc625f8402802b042475e80149fdf12fc27a430981be0c227f6c03107b53fae298810e9ef3219c7bc4fe990ba1ae27e8cfd106f93f9e1cc840a9fcb067478e8f4d03ca0874176831b06f93f8e296861508153f8618d81209fbf162439b4fdd9d6a077a7edc76f00c13f662668fd7873210127eac607041d3f4e3b087dc9fa30a4c3a04fcf87260fb27e6c71b0e813f2e1498263899a033a12fc2630e66097a3e1c26d0f86086a7e4c399085e0f720a9c15301253f1e30383dc9f8b21343d74fc386360dfc1be4fa99e5a1dea7cfc76f1ea53e260718493012d3e0e1cc83dc9eff1a841324f7d80de08dc0cd87c09ee70a8c3a982a09edf3c6402f47c58f8a01827b6c39f073a1c0a12ec04b04ba126404b4f5f82be219a7a5c05f1e323c8279dc71b0b4a1d02796c76f00bd173628183b10a3d0c2627d85cd09ed0c0618086fb06113c360f58ebb9e7e0fb23e0c26d0f8122f602b8f0c9177015c79648b980ba3aea45bc0dd1f3d22c60388f6e8eb301643ac48ab81b63e22454c0711ee5229e13d8f82914b01647a548a389663cea44fc06b1ebd227602e8fa8912f12ac7be489580d63dfa032c05300c901860298060824301b409041e580ae0792043c06b010d086e037821a824701b4091412580da04921f6c05907d9020e0358082889f01c422743eb80b20faa1f8c05907e10fbe02c83ee83d3015c0f441ed80ae07b20f5c05703d5043e02a810e82130154084410b80aa042a086c05502191136038844c88a301c4228408580d60212449c4d908f90876037821c88a701c4229488f9162228a43cc8b110f1212e458884a903322c440c486d916221b2414c8bb10511f2e45d87ca8f4b22ec3d2475d91561d7243ec8ab10f9219e45b8f6c8eaf22dc3ab481f916e223a402c8b7103d059e402816681e7201407947fd900a1ff23f3c8050fcd1f4e40287d28f5b20143d6485790ce215a426c8671099210e4338842905f219c417481d90ce20723d5c8670f55222644e888890f7227443d482d913a20b240dc89d103521be44e886e8ec322f43b04883917a220a43ac8bd10e9200e40188969103200c440485f9006217a41cc8031071217642e889490ff217443f47b390ba1eca3f8c8930fe11d6e45c875a901322e440447b191721ec2376c8a90dd91ebe45386ec8f1722943764761913e1bb20b3c7af02cd03ce3c580f2802b1d8400a475d8eba00523adc75b00291d5e3ab80149e13015c7844f2181e201547904ef986823be276bc0771dad3b4603b8ed09da701dc7694ec98b8a3b227e0c0e71d3d11a603c8468813701cc04d409780e6025a306c7050c190ba638482e889e3016c278446b80f211aa237c07908dd07f602d81fc846701dc119422b80ee08aa116c077045908be03b822e9d1701dc745423180ee08c2202c05d080902560398094812701cc049409980e60262305c7050c15184e38286128c1f1c1430746118e0a1842295c7070a550b9e38482e685d71c2417542e58e120b92740c0751d0104e603a8138826f01d409b413d80ea04f2203c05d080d102602e8408880701742014eb98e123ae2759c3a11d65)) (q (ReplayFast.packedGroup 6 0x1d640f351af846608b416591ad86860cda8d5c199235309f40f351a789be3f6e7ed8834a34b133420251a38bc61a6a8d0c48d233f0e6c234519d81de050c091519b8e3a1d0a747c3451d1d43be2ae8124975f056c078810e96cf0584076904a95db0ea43814ac58ade3a5a560c27503d92a46141824b035a08b2512c161021d263e59686bd166125ce264868b075211aa4b7ce891217222442a46e391061f720c4c70d0e1e1c44372870b0dc61b843a6874b0e9e2894446888b0ffa215c4c7890b15822c5c4b789731756462c1b685910b4616a42d38743173e1b1c2b080cf022206244f8811b16ce2bb2485d01b0b4a0d544858baf23160d9c5628a910af643440888322975f406c1aa85a5163a2a942bd90d106e604441918adc9217406c79d829306aa242c49a8b2d12722a94362837315ba0c8c08d817913b5242e80d8f3b05261694485498f931e262c5e28ac917462c8c8c5836d0b2216b42db85b50e862ed43638561019e04440c389f902362bd45b3c2cb067e0cda512ca25131e262c5e28ac917462c8c8c5836d0b5a16dc2da8743176a1aac36386bd019e2f2433f86810896084c5b790ef1456085c86b8af4944b466c5608b1712de25cc5d5918b06da168c2d485a70e862e7c35586c70d7a033c5d7867f0d02112c1098b6721de289410b8aed21af0cfc86b519ba0363cec2d282932336242e8c5837115a6243c48586c50326033a8cdd19b20363cec14986ab126a2cb449c8aa50d8a1af41bd8373019e2cc456e867f0d02112c2208217161628642c284ef01161a9c250519b9e761aac80d919d06da2cb458e86bd208e466c598519d9e761aac5698ac50d7a411c56b919b888219fa2f8c7dd0fce1d8445a85f10e513ba6160811b1dd146662b0884f909e051a6e7c0811b9d465e19f8736a32b1c643a05193876a46462ea85f4a31f1b8c3728edea3171c741b68744a313143c2b890cd0a85461e0b590f8a2ff0ed485e451d8dce14742fc517588be128a8b2c5db230d45064178870a18f1834305804f218d0f862ea83e10cfd431635685d70cfd401e1a886a7012209927d7c3c1079a00ca6e7c14b1dea148a6dec01b1f5d36ee026809a9b6f01e403b90069b6b32f46f984131be936ce6f68df70cfa37fa6d7c751132d36b62ea85f71afb43144394d0d80e601dc35281db04cd30b60398077055e073c12f4387870e26ae8a0892692a3387c6a582391c59244e1788dce870f46240c5891322fe23b44688d0d0b0a0e1c8b2897e870f23b44dc85850316234416080bf00ee00a403a811b12a226cc10b8db51afa0bcc1788daf1b6e07f41c38dbb0c6a080c6de86d31b650e1e03b8075042e30b436c86cb1b6645341c385d50e6e1a8c4d149518b0a23b403c8073003201dc01480751ff21a7c8ba89a31d5a1a6438384eb0bc61cdc4a889ab0cf20d1c32d890303be06fc6d64d0d817e01e40398077005201d44ae80812316085c4d9917712fe046c68681fd231b178c35e869aa31701cc03b80751a2e046c8bb897ea31345fc80e51878ce2182a8c2c2f11de5460e1aa8742a3030e5c3c04913922645fe0c89144a2eb01e403b8ff900e600ac00c869f22e9343668c8d0d05e634528bec7af22f7210c28f517990861eba8bbc57b22c945d625184a109d60f728b9c5f722e321bc3f1516f85760b7a8b6c6bb10ba1e1a8b5c443088e1e028b4c74b135d25ee3a5897aa2cf17542fb516580f201d42d18574a2c7112c33f51618baa085c340515f8896157a8aac07900ea15f48aa515d8fca456e42190d2a2b33b8c29051578fce21128aac5090aed454e2c88744a2a316442b0514f869201cc03b82af04c9453610b83270d02452e44487f8a03b40744cb514990de17d2832c4b120c9425628190950fed451e28785ad0af145163a6874b131d450e01b80611eba22528a0c74b124144fe3de8f191e2544f60268096a2771b843738532a27306cc0da8702a26f432c1a880949eeb12c41cb83f11eea114a3abc05703321d5a80fc399203d44d625a83970c460fc2899c0f1101d44c613d81651e85070e0cc81c2a25f05bc1988136a25b0394895c16b019d44a6072912782da033a892c4cd0811448e25f84f6a2430a04123911f834e08aa88ece291c72446e0b5828507160df288cc6670cc62d6a5aac65d0cc219645aa51178baa17e288ac47708ea33fa889c74f0ea62f7a888c753177d443e34d869f08d144362668740a217039c06f8d048c7712ac20b905507dd0e9629d83a50e8218ec2025109846e0862883c67d0f85441601b84770109440e32281fc8243056c0788120a2030a141be50ff9ee2138287ec0db1e3543ee33e86b8a1f301dc14580cea1ef1a7c34a50f581b2017a879c0ed01e233c2407c055101d43c60278032a1df0acc1a486a701160992876c6110d461a9404d50eb84da066c11b821aa1d312e430c83eca1cf1b5415250e58a76438e2658408a19b131486650e185860d3c17350df82de0cc4145837ca1bb0cc476950db84b243660708096a1af0d941658334a1ab174c2fb50d38a0214827a2c5d31e8943462878572a19f038c27c50cd874210121f0c5f510da221a1ebc3d7003e0f82865c0e3012d4326026848d218f0e6c1ec50c58fce0b72861c6ff0c2143064168480a17f0b1419d50bd907a21ac2fa86e70a3d42ee284852aa173) (q (ReplayFast.packedGroup 6 0xe2c2a4830119a20bd44834017820210346b68cad01da47bc66c84910956103c66982f702c614c42e58cc909161e4c3c6905717de009400b83d907b6146c29486050c0e40cc65a804501fe05042a98ea28f1f122c3c9878d020212448f78cd9081e334c6b68cad01da103403580011182329c23992228b9732b402d8cbd004a005c13780dd101e230c460847307b10bde080849123de33642078cd320ae105402d8cbd00ba336c2e291d705ee2424180873f0e7a337c18386230dfe194c4c342f79326336c656805b197a017417a82f719a21ca4457873f0e7a21ac66f8623130e2604329448b820212448f78cd9081e334c82b84151ada32b4076805b197a01748248cd11ad6336c2e291d713261cfc39e8cdf0c46261c32986ff13020c1c437890911660bdc3944309808a081465a41018922103406380b500ba105c20c810101a60c247228e5b1a96124c2e784f48613040406c80d30922105c209840d091638ac71383091a75122e20680c7016a3ddc206805d0922105c8f3810101a635242458d6d1b2a03b402d8df918fe00e406280b5040a377c0cc85cb093240cc81e45cb816a009400b83db012e488c2f782350f1e1ecc0e2448b804a005c24b9220820335b401c805f0922106420b8d6d0072103406380c5016a017402d805100461dac3b688050ef204047228dfd1b32396c2e780ed09ea11cc24284931cae352c2588397089e021c90d867b046a08b470f41018ed61e443b68491082e35b42e591ef1b2a03b4080848b0b8a35ac72c448b9ada124420b8d9501da10348fa878d0ef200e406180250042005c24583d907b6488c28d85290c0a352407f9219028222fa245c0c3004211cc2458489091a35240428141028622fe75188bf1b8504066b68491082e3654076805b1bf21db43c6876b007210340288025002e395403883970eae486c6ef8e1d1f8e181c28d852907b603fc080814105ae48748e084a09ad7058c497c5310211172e2488417082639242e784910826105c8da8e488923103406380b500ba487c24891cf1eee3932248d21f1ada017463d8039081a031c06180b50042172c72884211c9a12442e784f508e6123c2498d4501a6017c3b68779010a05040a18ea31b8222fe8cb81368b9735b402e921f007210346b58e4d01b6483490f8d6d00ba3644076840d1ad6393406d892f0b8a393c0b184ad117e0d542e58c7b016a005c3c8879d1e260bb49158e29223a0e2c18d92270e6e485c1a283431b82024c09081431a8948ae02e805b1bea0144011829504de48b2497d21f00ba10346b68d911ad6393406d80ed00b637d40288023125e393c0b184ad117e48ac714826f1e3e1dac916c86700de01ac0368e1b1a8a3704103824f21b948ae90f8d6d00ba3644076840d1ad6393406d892f1c9e058c25688bf18f6031406180b50716489c0ca814124560424789852d05da0df41a291e10ab148ae90f805d081a35b401c8d911ad6393406d80ed0f263af43c6877101fe3c6c28d8fc71bb922fe02e8d9100b637d402883011c7209ec17a88bf1e5524be02e840d1b2235ac726805b1bea475c4c9922b125e0d5417a8301121124be02e8e291c720e2c3a7892ea457487c6b6805d1b2210346b58e4d23ae264c06d80ed00b637d41378f1f0ed61dcc3c887db209238e43a7873f21ce394a911c0b5004a005c04a83d90282488a184d1f5018e02d400b8309092644da914d229083a107c73652299cca10847335227818a02d40128017056e1a9c35283daa44b058432852238a3603fa910c52907b1487e02e8cd4a43b02d400b824f0125486e037819d0eb5486601f814301fd485e0618021029e0cac09b52158dfa14aa909c06b04de03543c4521180ba016c38f864e9967103c6594ce3882a338a907c6a30cf148363b5805ea41708f404352098c2a19e2903c59d10be1e6a902c8450fce0b8a6b6cd6d23df10346b5c0c7016a3dda0d0ccab034235aa6b6cd6d23de105c655520383121ca27cac0d904de219c407876b1f2948062398894a3ff324c20e8c8aa3fb067445e51fba2e217ea794c2751e51124606380b5092213da8fcc7db054147de35e8742a3eb009400b87070e0a0f728f9d13b0c4d47c6012801707ba1a8c1ec498b93261d2c4c551ef80ba35aa0d0c4171ad9067e0d0819f0ec147b638c865293030eb42e885fd0bea2602671c41119c547ae2ed860c9f0b20843db465184f63e12326c6510dee19328f4c6a71d813916722841f08263942722ce450832392a8f3ce4d23cb104c7244fc7804a005c7e351b5881a46d28f1ce1b047238a28f0c5290e6d477e3c88f12a173162485c51dd88be1a4a8ebc4db23ad476e1cb844ca267056c89951d9837e17ea8ebc74d1369230603580711182329c2468cd69187203c2a488c2a3ab473c66a505780ba335420a8cdc9013004c0029056877b00f403083bd10121db28e9c5d30be947462808efe9dc7140477f8ee321a5473e20b841d1c8947363b5880b07d5472e41c84df0ea213828e4c6a51d81471e3528736a0b30e4c82c4d7d9afa43528e2cf630545470e0f68797021d470600b80230d461a9c0ef47ed909a1fb28dfc5810e6d46f68ae8f58a377455c7ac51b985960c2a8dbc5db0c9d3f163898fc51dfd46d606380b509f546ce1b683009e5f1dc440884171e5d46c613788bc8eb3) (ReplayFast.packedGroup 6 0x1ea42c888e08f5301c42a888dd0b7a37aa0d4c09d0a3a1a744cd8e59064a01ac038806f0d42239c0df82430fa220bc24083b312920edc4b3847f0f923bb433d806d0d1206a468b87a90b2215bc2b189788f5301ac03785511a6e16f446e41a9813a1a2428e869d13363964192806b00e201bc35088e7037e090c3e8882f09020ecc4a483b712ce1f243eb894f123e3bb433d873300da030c2c8856312f215bc6d481a9049b012c0ef40c380e201ac192806f11ce090c3e8882f08fe1f243eb894f123e1eac776806d0aa22374061895f12f216f42b140c380da01ac0a388ca813b147472c832508e601b4038806b00de24b44d688d30f5234cc68e809d1302239c35480c312561fe44a7891f066235443a2871d121a0bd4689409d80d601bc0388d33064a027400080a7046a1a94126899b1a7a41f4151888b0fb220bc3b784810766018465447a991a6396428e892d135a0c94239873100da01c4035806f12a6239c354892b0f521fe442a894f123e3674465893112be25e4763846d08de159483a8d31097a0e6c28289671a6a34bc4b8840f0a8e25224b1c46d08d614241cd852a926301b4035898112c6033426484c5045a08bc01881b508de04bc2b98d151a3e346c37c893092c711b42358031074e426411849438c461d62469ce590a3a24b446980df135a250c19284730e6201b4038913d0132239c354892b0ff221544a7891f12c625e42b2907509fe14ac4b34963825e15d24a1c325013a0004053807100d601bc11a86a504b2094c4cd8e1520fa222c151882f0fb212043b783b300c2331a469ce590a3a24b44d6832508e601b40378965017611b4235801f11a6250c4b1809a92cb26b4192847300da01bc4a98099012e007400f846f08d60334116896392be239c354891f12560af43fc832692bf1ccc398812f12af15cc380833a92a726b4469c8d30649253e036806f2101250e05c80bb045a00c4235492d8a3a26b472c851d125924ce267828d019d24c63118653134924b6192859111a611cc036807111ce1aa4495885511c3158c4708978925701c4035806f0f9e20b4444824309021a140dc83ad0ba2175c30786731349238647089b69237132c29d906891c31d342d1898c91a701c403586a5133641f4445882f09020edc1d98967129215444c6874d136d147672c851d064a01c4035892b0d3a23842dd88d3090211fc26b892d0ea6246a469c92b0d3a1a8441887d30ea601ac03788d3118e24ca470c8e1126124ae470892a925b0edc496451d9cb2238428e89318ea2237246bc6fb0669147628e8e58918f06fc121451d91c224c4463851d125a1a74495451d91c20c94038806b076e1204415886d107e149428f86e70a3a17d40df866311d61a844d848c780da01ac03789650d421a7446b8963037e090c3e887ab0316051c463493191c20c94038806b0aa224ac34e892d0d42250c4a784d7076611fc415886d1261253e3a5894e92871994331894e926317ec0df9038925b1d2c4d0492b8e9626c246ec32500e201ac03789890d421a7446e8983037e090c3e8882f09020ecc1db89430aaa257a48dc9311256154449648e1864a2384036807100d601bc48d907d0d06431434286ab134a1b9c8ca89530ea21b444c1847f0b46209c4bb8eed0ac9254e352903892370c94038806b111620bc23f84d709021d2c71d88e11236253c4d08995076e15444b5491b8d4a23aa470c07100d601bc4708683111a222c3e9882f1f8e0902470c06b00de2384369824091c301c403587d1105e1b4423f4325864a1a8c81e8956864b26a4399806d00d601bc4a986a70d3e23844cd89992006090414a829d12663b4444687fd071e0d541b383251235400e036807100de1f2477688830d06431434287510d5626943738983232a15942d18976935301ac03790032092255c34f89ad11ce41f40df89a9111941263538956a07b1d2c4ad50398e9623aa801d0030e9623ac353895aa00701ac03781bf04861f24441907d0e96256c34f89b09f8f1b7423f4ed180e201bc36986829cb3396447d4ea386ce1d0a72cc74b1201393e1b6919a82a7037c0a94e458bba1a743064e29a21e1a52713c2f301da00e47138f130156027c0f58f1700bd389e01c87991d7a3c3c3b881eb0142017a6efc4c9051a1a3c364475990121d62560c19d158137062d690d09b23140429b4d6d8cca197c3348bd09a57105c9144cdb8e42176c3244b5d8cae19943318b5c96a32d5c5aa8b5099af1e5c0864cc9833209ec0f24cb58a1215ca656c3991fe1264e1ca84750899261e31991a4930306b47684909a0720df2483c69f0bd2117434948c3807243d2460c1a503f922fe11282608f1f0134049478d8c4646a23adc26f1e49172e2c4852a8b931bcc37785428923053404a448b8a06147a184c7b703cd0bde2e1855b0b7104062b7813881ff0bb486f40c58b9213ea061c06b00e234aa028c5190e05011637c87010615005e2488d6d081a040465680ed23de336420784ab20ae334c17b81630a62172c6648309002e11cc3c78101081a35b465680ed23de336424884ab081e334c17b81630a62172c664848b0f261e343bc905700b632f45f780c5016a014402291f11f8e32d40cc875b072e335c244848d2066329c06b9003010d011665680ed00b632f406180b50a3603fc0a08553032a)))) (q (q (ReplayFast.packedGroup 6 0x4b9e7768560a5cb1cc4963804d02ad4b8e7d7860a9dc30d9c77052e1898e11aa96fc3b11d9d4b763308b2ca5774aec53e52b98e9a4ae296dc18322f14b4e38f92d2a5b3069c94d52d78bb6183a8f7c3fb23dd4b5637d8742a5a70fec32752d18e364a3a957c55f255e1592967c5910abd4b364578728a59711f44168840a593140c2b052c782ae037c04b52c58a063a0a961c01d00620f6254cc1d90c2529561898a98948329541888a40a58317840e58610a57f0f2494ec6770c152a7e15d871105f1293e31191b0947729b45278311147523d654f929c802f005c47a52bd8e9a4aee3a88a8ca5731d2c53d52af82224aba95bc5d70d5a1a0295ac66914c1297652e866914f54ace3a88b62a5630cdc19c807705a14abe2c8920aa55b01d403b8338a557133c75452a9817616e2168c2d105a600ca953c07500e6055a952c5e1036d4a8e1b39178a543162c2954ee186720cdc03b86fb1dc1482e905928ea53f0d543a24d1f9a3e128a94ecacb061a2c9294dc28104594a662eb8db89dc30d9c7708339252f0a343a14abd8e1e1c4455e5295899e1d0a949c0cd0b714a4619a81a90e054a3e1b38744a51b1c0437c928b86e60c12944c39b08d54a1e39081f90bb619cc325528589fe14aa54fc30f06262a7a941c64f0c964a062668402a1eb1a8c87a527f8e0a1a8c747527d82221592927c2cb06e60cda5e9c2cb06e60cd2237c39b08dd2d4e5e986630cd22d4a5e9cbd30cce2d7a69ac33f1a6a493a93dd17121a92f462eb8bd0a4f31c842f38702a4ef0cec19b828b045949d637f8334a4df21b493785f8a4e717840e5860ca4e30c3450a526f875a14aa936c57d0e0e423a935c2ef110e21e431452698afa1424027852aa4cf0b2c19e517ba2f64642932c50123270ed48c9917ba2f621c2931c50324c314045d0525f97861d545954b218e9a1d3c590525d876e3bba92dc1fd040d496602783dca4af0edc85e522b83f248aa92ac0df0125494e37786f10c9149462988d06a49f0d9c46b521da43a21c2099c13306ee15cc926c6f90e893b2e15d8fd31d95492e15d87150ec1425e309860d07a6425a924c2bb05b9491e3d5888aa48b1c9c2fb524385760c3416e524185760c340df82dca47f012c04d523d85760c3c16e4aed874e2bb291dc2df243a1f9291cc081090148de3798736a46b06fc0408242a4671f9c170523185760b82917c4c9019d48b619f82cb06ca0cda915c7212371489e0258094a44745c4170522190e221cc3f388430dd60b8290fc1d304c11bae3758522a43b210c292521b81fa0edc2925219961a1d545b8521786aa1fa417c52138a2e04d42b9520b8df61f42745c0fd1d1548161b991f58e3a1d128f8c3b71d9d47be38f8648a3cf0e84262846a91af235c3a251d79d860cd40b781389deb3bd486951c18e361c0a8dac4bd09f546a638f8652a2470d248914d1f88e212f4252494d8cc619945b043d18b120f442954929861e2b3a488c94d12220c3400b4905927a241468f8928a34f3bc41934d919b221d443a58b8c9b232e2c3a68b9c961f36445875179a2f21d4c3a78755179945e68bc874d0e962c8a8bccb350ea22c928bad1750e9a1d3c52a517594fa1d5452d5137911241e2898c313061e2a82896c74f166113b627680cea2470abc134417582ea033a88ec3730e3a1d2288cc7190bb6194a0d8c1b11fed443e4218870a2070ea41cd860aa1eb0f248b250ef8bb619cc32450e7915e3c0441e82df0dd6148284fc0e709f534d61b38d34a1334814290506183a6184a82bc2af03a609a2829c7151b71412e28987029ddf140c83a8eef0a3d412628990b49ef303747bc503d8dde1cda81cd081203306c47aa500387ce189a7e3c2bd22f13dae44788870d093cbe07e90d29daf0ed47674ed187921842765c30d22dd3a2e3f3916e9c2b0f4c6f5c1dd0c21374e50480fd173936e644788869b5305a40674b0f971a1d3c5874d9da40a14926c8c7550e9a2c4a698c43d1a6134de0d68289046534d63a387450e32377a698c4310c9934be0b481949a570ac41344d1f861e005a68ec6571af9346e06d91a6874b14f41d247c180de1f0268ac0db1e5d344e06e90e69a1b015c898463b81b618ea671c16320c1331e0b89052995309bc7b548b7895e22da4d4c70f1b2126662698d2a917f1a8445f40418082482a4c9c0572425262602b921a93071064671497782be43ba4b8c57f22e9070e01d81c292cb196488c495f81d2448a4a9c285225925260b0904a9263035c80c48a9896222a2452c2791149228e02c88a2913f00dc44f492d8952264a080c171020124ae1a382e691c3195c86a48dd8522440a469c0e3226d225606988948fa30cfc76547a98d3a427a28ec34d1a190c960b8904e83531a3476b40c385123a2a04ece590e6201b4038806b00de0c9428e809d0d421a74473899b037e090c3e487d10fae20bc4a78481123e0eb41db89670352030c6998d1d0d0e0cc429586f90e85030e0d4809d0a3a1a744cd8e59064a01ac038806f0d42239c0df82430fa220bc24083b312920edc4b387c90fae253c48f8eed0cf611cc03687a91b72374c061804b0b22026c2b1812f12f11ea60d4809d0a3a1a744cd8e59064a01ac038806f0d42239c0df82430fa220bc24083b312920edc4b387c90fae253c48f847f1dda19ec0368229049a) (ReplayFast.packedGroup 6 0x13141d0840aa7fb003400988bc87530ea42bb85730c1e4fb61cd92e0936b1a744da49898bb64fb2184c98906114fee1a4907a949b15ec2d185729473293454b831314712936188830f14994fe607e916ea7ef03648e280609f57013c7d581dea7eb0ffc9b59366a7e712a427045e5809e077a1ffc5e507fe193a9f8c3471df90ea637e85730aee0ea497053ef898e11a29f6c6730c194fae2338570a7d30cfc19c816927654f9e0279382a19f121c867536d8b5a4db2778cef10ac14f96311861b1ca14f8e56d830d15194f8656a8b2f061a2a1a799c16900ea039c79953df82d204da44dc05311354f7631c901ea7b70bcc78453d980ee0a24067422f89620e5c1f541b5845e08ac0da8692a7af0e2439b4feb82c63faa843c69d0cee421a9e3c6a10cee17740e9860c936b177434a498b93164f1c4da4cb58afa32d240bc83d102d454e1aa9152a7ab036403053d38ee201829e8c5e321114f3e0888ec49c031bec37c812f21360d14700478d897206643c653cd8d1e11aa9e5c1bf11c14f2608d8f5a9cd3104c734458b8b163b524dac75113694f1e3a6898aa78b143c2d68542a0870af43b04cd5997a188c66a475780761d5c82153c3887614aa9e0c09504d142161a19084a77f42241129274a1131a8484450578692415a68ac4ab1a29344e1398d1299530bcc6545051812241429dec34f05d54d762c0935c87ef19d41fb4e158d4e3852854c6a3215122fe1a188be8083035402049718d3e25c29cbc43312bd167e2bd859ea71b16049c6531f8d4a4e5a8b5c341263d3f96038916a9e570154795449f84ea3f9224ec49f0e62127275dc2ef19911e363118ebb0f194eee20e803d00c144ce3dd877100be00140f342b380da44ca155c2b30556033a9dcc1d323d54ede38c86c70e854ed630592731f5d2b6607e8f5895af2b5c56c53b381ce3d4276ecf051dba3d629d8c743051a4a5c19c80f502714ebe0c993a895af1d2c56b53ada7521d0c3a2838f27570a1c89453a986e20dbc06753a789861d029d2c6950186194a9d1c07300f2128a9d0c07500f215da54ed0cd2062126a529d36b209528fe51f8a53061e2a7251fc313062228fa9cfc6f90df603e26dcc5df078e182a520c2bd1b71241647a8a408b5716042d548ff8c2618342ef83d8802f23fc00b83131209295652a8a3aa73b1bfc37b8304a73707c40db46438c861c0a9ccc5030a454d7e13a87588b574d7c2bb85ab02e2033a9cbc5e1039a18329cac169027d4ac6019812b2561144628883aaa5d31c8c97450d1842e08fa2cfc59f21a14e4e6f08d4b0476387a371c6e30d014e461a2912c916b1f9c45a87289c270f1c285852a867701d403b833a9ba3384c6e8823d1a594e0e03c9382a71f05cc19b538d825a49fa9c5c281050e1a529c4c28104554e1e10b8320a70b069c1185383873600ca9c0c0cd04554dfe0768108a6fb13342a1537b851608ca10dc67d04354de61d384689c6b0d3c9ba4e338a6244ca667cccf1c66104c71a5377a5c215da930d33b24c22e22094c1290ae54dd69b782e6a6e71c849b58702a6e310542108cd4a0971c8c82542e58c1a1bfc172536f858e0b24019536b859a4daa7c4c04d1f114db6287935ea6d70b3c0194f9580ae3e529b4c7230a260b3c38153678e460c1a9b2d0b50ab14d8e3508736a6c30b3c1814175830205d2828c58d20a14d7e2c08570951f0af415d8a8ea4ff145c2b9495786a2177435082250d2a49fc097858112ae1cfc19c527fa4fe177435082250d2a1a6426484690736074c30851fb8d420d44896c5870e6d368e28a846a94ab29541878a3a9b4347ec16e4caf9b4632bc20b8da0951319643318a8491e71d2c89648ef8e962a2200bc8ef002e0c44479535d825e15da9adc399080d4d662ea867ea6af196c5ee4b9f8a0614045cf45f18baa17c29aac2bb261d4d4e3a7874b14314d463a5934f8e9e2c42920c3b724814d363a98b32a0071ab4801534b86ce406a9a4ca35037e2a32990d32109152446258905891ff244447f5347927a1d4c4da5311a622091298dc5d5037e0aec98d53459e2a23829a1c34506ee049c19b5241876a2ce28a8ceed22a13f4e38b8fd324814d0652d933f8ea62a3299ecb130ea62e72888d111163d2446488893ca677140c2828b86a52f0dd494b833489df13bc27380ce9217242c7415325a64a0b7299cc67f1216158a2f8c7110be14cde1e1852aa66b2c7c1868ac6a66707240ea803287ef1c840fc85e507ee193a998cbc3265f1d445eb532d8b6a1d022f8c2bb061e1d848be85f1115a0b742f98728a657455c29152e7a5ce1f72994c71705761eba993c187019d1d962828764a6474c8c4385325a2e2445a991c84309154c868879116a63f0b141735083a10611f298ec66523254c6e3b0886922cd3f4e15d8fd2a633141498bc2bb0e2e223a40ec81d10e149de1699276a62b17543405313837e090c7dc82e2a6231f4c439530f837e36b2276c4c915da11c2272c4e509d94c36485867e84c70174131530b8a46443c8c85309889611f2983c1bf24914c16162834505cd4c0e81b840aa6030edc245910f0bf53b7e15d85031dbd4bfe26b847ca5fb0aec97dc71325f314048be52f7819a0a3497852f590a64b12979c4cf0b714bc682685b90e8d4bbe38c8742a5db131c23652eb83ae183a974c5110e05)) (q (ReplayFast.packedGroup 6 0x27bc538818d290e297c54a870506fe2d5433c8615242231c45f68c230072389c31d8c4b0c7231b2908c61504e648445fc94af20021dcc3ed874b0549484613984af0daa344c3eac7d5103e1aea5aacc73193a03745fe9001159b3d8c6894a5f8e0a19545aa8a5f061e2b325aac16b0de21bbc9088b55019e1004a5285c896ab1bc4377828f0526192a566cb5512ca2b32a56c70503f219e2a43c6f50e5e1cac03b8073067609941c34a9594e227bc3978017152a0e3a9bec70526fa2ffc6518c9f007219e430a84010c76325a9bec0c70dde1bcc757937c952b06340b586ef0de60d9c1b78a95296e1c1437886ef0de6016c02e85430e7e0c546514a958e56453c1c34a7193de29863838a37832215624f7c1910306153c3a689ee802f29c42a78016939313242b8401794e2298416d801705da521c51b81ff183e0bc461d40179392005c53082db0dde1bd48ba8a9503fe0c1ca4254a59d5e1922a42c70515622b443328adaa2eb32746238c2b17fa03b408580db1d7a1dc468a93bb189f529464a4aa9882e32524e4ca61061e005c4e48c9d17fa036c800876b0f2252b461549c994c20c4c1878a7105b627240ff8a9597ce310c06d90010ed61e44a568c1e93931bd43838709189e4d9c5548a9503062722627c7050dde1bd43338669060e2b3a53fca8914fe19745404a61989e1c9c8ba4a5f8e0a1c24a428a5f0cb22982a42c7050e12199c3308a7ea2eb29c42a78017193a29c46158bfd01da036c800876b0f22042ca4682ed290e3222627c01714e21c245468c4f193a153c53290fd89b6153453e4c4f8e0a1c2454186650a9e2992613c54d22e92ade0768163021129c63848ab714ee005c5388c9d18562ff4076803901b6017c3b58791021652341888c8907162942538c70914ee1c14538866314e92ade55b8bf1a90a2fc40c28754956f0c4c3838ab718420e2c3a58b1698431bbc37a830497e3060ca424017802e2fc41c58c2105b61bbc37a8707040a080c60f830718662adc1798ac298431bbc37a870914ee29441888203060e28f25f8c0170dde1bd4384830518422fc451e4c218dea1bbc1828707156e2b0c5f8c203146d2ade1878313156e2a6c07e818313990c563298678802f080c37a9367040a1c142a79487146e005c1bf86790c2a2fc46278c2718660c546104c2784f6309a627c0ab02c23084613c1eb0f763c7475e876b16ce2f9461490fd183d2fc66278c271c4e2fc251bd4b3189e0bcc61349c9946e03f44e451a9876e29a200bc54d0dde080c37a93670a9e521c38480170e86039439687050de21bbc39786f30cf218cc2a191a902da4a9c0ca548781ca1bbc38486f302d60e2ca438285002e52de06785b5296b4df43a054b385e20bbc61047558eaa2e92a58c56f1d5152be06d80d918e152b6076810a83d306640f447558eaa2c628a0c483228217ea3f5c6e905b91f7e3ef87eaa83b121c071941ca957037415054a98ba6529e78a85f4a94b323ca51c04f28fd46a69d5820323515286589949f8e962c42a4ec27d04de31d2a4dc199293309bc0f35497891a0f7aa4ac5d32495524e07e8a68a9231de4042548f8e0a1c2454180fd140152360b0937ea7c71c249f1548b81b64eeaa42c7092909295623b8d1a9477295451d8abb061a2c4aa44c7070e122cfc53280fd13c5521e37a872f017e0cec1be548594ee1c1c5c380fd13e5520e4fd80fd1719520607e89faa8ff1c143838f82a8fb1d445a7547b8e0a1c1c5c98b9d0cca2cfaa3cc7050e0e2e5e5c98b9d0cae2e5aa3bc755154d51d63a98b2aa8e71c143839473171f19743318b8ea8e71c143838b83972219645ca4a6f8e5a1bcc06093a10b7127be383870913de29bc07e8b8293af294407e89d6a673112c99c5471857a085c193546f8d42178c34a546da3164eac7275103a20611aaa35cdfd1b320bd4720546982da05a4905432586660c9494854678bc61af434a503f8e0e0d4481f54658a763aca1d3c3a70ad611c283dc34906da41eaa31c367071d48ae1b9922aa3071aac8c154618d7a19227f6c01d1fd9517e33a820ca8bb074c352860c94a7294c01953ab899e4eaaa2dc71b0b6e1d12a2cc4cf098e416a9c7c171271d515e38c86bd0c95515640b848aa007197c801541fa83e3c6a4fec66313f9514e383857d0e6d51462bd858702713b9676785011dc9513e282915ea7731a949dc544d8d42089419c83350dfe03d40808698a8971d542714f73847a03547a487d91ee551263518612a88f168c947544580ee0a349d9544389d645e2a20c7090e0550fe34e929ca87b09ec0f54f0d8c3a09ec786543b8d1e08b24a1c4b9128550e60698060a86f1b242678744a86b0a341195433897e1022a18d3a90e8950be1d985f4a85b268c47681bf120517ae2f5869a810700dc041542b81e2042235fc0f10245089e35f82270d2950a689c822aa84f05bc1989044a84b35ec20b8d76a847131c8cf5421a2723b4aa0fcf630541507625e84f6a83710ac6565419872e12c41f65417816e032c27b5415897a4a22a09ca1f01022ce2a08c1372813006ca04540f85820c8aa06c171026d502e30185e4861309d41844f7d99f233cc7be8cf6a81300bc1ed5407806200bc16a8f6ca80b01bc13682371e0d500e13682a4a80318540cc81e69b03360c1778d809a1f343c1778d10a7ff) (q (ReplayFast.packedGroup 6 0x1843b5880b2996342c26784c91a0e5406681822f29ff14c467754fd80764192928ceaf24a153ee06d8060a9f3037436d84e29a271f546898d08a9ef105c65254f5846e0a8aa01c381280547f603791fca9e73294a78c0dd04fa505620b89429d8f1214a0a485d8ade3b1a35ac09f0c363ca43df88030d6a19f442e8d028d6b1b3c30d826f0d6953b6337874f054921760ac80ad10ba134c88586b7898a0174367861b04de43e467b8f290f7e3c74401876b0d6e19ec8f3848519fe4174652485d815a34143ea8d0129da2172a77c16502ba341c2b78cf090bb0e8426286cf1d2e11c4239867b09c23fec42e8836a9db53b4678815b19dd53b62b794eb9a0e53a60b18ceea9c3200c35d54df80e212a403154db8c663424652864519ea185439f8cfd19de246c17a8cff287a3c5c82e54d79e3a3e3aa6ac16119dd525e7a98ca49a27525c65247d58faa344c36a82730c3212aca6a88910d75535636a8619082a21f43a7866e8fab186413986d509561f52a65ccf904e61b5425580dd082e525c68494cb1f0f204c3b98f8721d1532e30c885d0d75525e13980dd082e250c67a86d509560804679803b00c21dcc3ba87db1072512c152547f86821b343678d0519f20a1444e53f38c460e4c25c83f0a14f429c762432986520d44769525f885e261a590cb2124bd4ee629e85390e0546ce460821092730d0c49c51639626277407e8a5aa2874dac85241298b0204a287dc5050abd35ce88a8d729af343ec6bc84791a0943ee23d84751a053f6e06d8fdb134d42ce1c990e8a0af3c6c78b91aa9d87013c1ef4ce581a6450a4d7c04d0e0a1c1c1cd9496934f11d49f9477d8efa13824cec04d28fd25ee26d841512d310845fa495984f243ea4a2c01107d524e6761816f0669247607a8136921f046c77948fd80763d2a474c417081e3392466c5d722c5147608d914c86830d044ce89452996155c8a24341921e537c87e851d127225ec4d7844b068211cc48e88cd2996060ca6c47698ed20b821a0c8e912d201e40398341129623f4466808129a9252e0c292da9273532ca6c94df12b2243ca658939070e252ca7094d69297532c4a58661134e3b860fc91b29273243c87e8075067e3b82487d4cb29b21a9403990568a3b537c28e855512951476a6d851d29c643f44bd94cb0cd242cc47e8939121e060c466490f935e256422588e900f201cc03a891d010248b44878d46a167532c32a86610cd24ee44d3451d817e02cc28e8d33056e195485954e783f208324ced4cb0cce19a44ce4945a996252c3318944921f0c3c487497ba99625eca6591772289539603c807700ea0ce419e87350e0215da48ec8e9124224744ac54e38d46538a699c3471dfa30b268bc217123b01e4039807700ea02046998d170896046c48e54e38b120f3c9d154e189d64512a6fc74b299553763529056930b1d344c254db8e9e532aa6cc74f0e9624e2986c07300ee3dfa2afc44b261a157aa6bc07900e60f2424e54d581fa340aa69c33f06753a463538e90985b0d046168386a34701e403b91a2a9a31bec37f8648a99f1b2472754cba9965292a66c0810905532e0c8901ca993175c914c5052495460632a84192451045e25891808227044c08b8780a98f01dc03a82cb1d85531605f80b3056d530ea6194b8a3c7478c6a254c386ce53061578386a97f02fc05e838706f952f667985f319fd52ee03b807506e6499aa5cd4b727f60e1aa5bc07700ea52b2a59c07700ea0d0c19c54ad867e0ce2a52c9410ea626e285fc7d71d890d0603b8075068242fa406c8a3101a25da490c8e9135e085c49054618e32178ca3050978d46425aa51d0cd20621282a44c031005e0b52a42c6a30c1551ee0e793bca7c714142259317110e19fa90ac589079e4854854537d805e1454835940d0ae146a622b85a10ae145d62ee802f044a0b4c8448ff91d86132409a8468a1fb01dc03c8ff89bd71a941ea8dea917f08941a188bf04ce038404a4e278bc207348544c278b5a3f325f8c6751d652d563a6874b15912aa61db9190918b1c1437886ef0cf2080c32944db97fa2aa464e401797e2005c4628707184e136c5ce80fd1412060c59a93e30a9e2d5226dc8c5002e2fc461382db0e0a153c2a686790c2a389c96d87072912136ca414e2797f2310c61482011c4e31527aecf5d1129309e3848a8d184e313e3a98a5a984f1c2454681910ea229f25f8c8c517e1005e462801717e127be8d48a6c802f153c00b88c513de0b6c6138c9d188e2ff48ba8a5f061a52240c18b04984f27bc16d8c2721fa10846278c42a1fb1c145b18b5729122d740c1820f03f22c141869484989f107c2108419191a528c6494c27a8f61c145fc8bed17ce1b6c5b18bd7076a10545f994a317e9297e20b841d189d27be382870915062994546866521fa3272462c8c50e1227bc3a78a510e12309a462c9ef06261d2c462854f162d23163a5831313de1c144628b290cce2c0a462c74b062627bc3838b110e960c4c4f78a5f118a2c5a52fc313061e2a92462c9ef062603f4462874b0dde1bd418390a5051e4df452f48c58e5a1cbc95388c4a6fb06044ed5211882e30fa5aac6ef0dea52b41834a958e962962314c1e10c5129c622c869293df1cbc00b838f06da27ba52fc6ef0dea0c1c02d816b002e033c9be94ad16a927be00b872f071e) (ReplayFast.packedGroup 6 0x3947c55555899a3e34680555184063422a97c4af04fe3d0a806ccf719fa1dac78e900d19f550f631188a6a4a30d046844f51850e3d427b4c7bf1e3a20543b583ed000e019266bcd091f1a33ca10dc27904351ffe3ff88a7840633d23ffcca51e32188c685873f06bf33f413d8cef02c21ee467d41e385ea335ca1e40639e1e2b02009cca500c610340098d051e32229c680835f19ea032c20e842119fe342480f906912361854319852d1a0e342c67787ff04fa003c1598cfd02de33c2031c0131a0a3c6403184ad1a0e494465240638026341478c81e306be33d40ac816902d632946788cfd00da09ec0314f1981b632920f1cca50c2a229c68081590196078ca978405219a0e646818cff00e23da20f1c35f19ea09ec0f18cfd1e325542a97c615114e34040ac842d19fe00f444d807100da340c67893ff02de516a7b4c03d1135229e4538cee9e7f103c80248a780263414255835f19ea05a40b6816b194a33c46838cfd01b614c44534013802632923ffc4b70ffe3402009c0132aa93c3601e8f248fff12ec2598d0b0ffe340a009c01319dd1ffe1d0898680270d7c67a82f500261ffa664c20519e5004e3cc8f0f06be33d417a80131a1205643288cc901b233cc1028cf880270d7c67a952f19de05b4683816b19fa004c7b48d0080270bd430e84190a623c340098f3e9e333c647a9554ba27208caaa1c48509ed49461af8cf502b205cc928552f81460d7c67a815902d6494667e865119dd43ce21890cc9ff71084aa5435faa861e441af8cfb19fa54bc3ff492f81b232921afd5430f220d7c0ac816f125e33bc8798d011ff60424685925111b955560b58cfc925f05640b7817319de43cc4978d06aa871dacaa18ca4a36309cc8d85543aa863424101820119f233ccaa9c0d91e35550eaa98cf903fe33cc01d955500ca1064aa18d00aaa70d7c06480d91ea63c6c20c8cf31a022304aa1c6451a163fec677435f83f232941af81ff040233e468480d92a861dac82e8f5319fe108420c95531a090d7e65281f919e600ec1af8cf904063424aaa95430ed5555602f806501b6107c20c8d0519fe554e74a8d00aa870bb43c887ff82d2550a1afcca500760bb40ac80d900be1dac3ff87912aa233f41af8cfaaaa305bcaa1d54319dd0d7e06c838104e2507c1af8235046e33dc18d80c2aa9f0804679554d8842036caa5c4ad113555260b88744aa8f12e425d84af096a34046838d051a0610c4a3243ef8a620fbaaa2c43d1eed3fee0b58ffb00da05a46784949929233ea7fdcca519fa09fc0b4816d19e2341c25d9545007633cc0ff8ffb01b233e2aa2c16d1a0e12ec0b490f304fe01540ac80cb016e3c9406d8d0519f6252475e87711f660192aa1cf2119e1483678d8cf2a3631b3c1524ffb81e201b40ac8f2b1f970bc467d46b7917a219c002920c8d6b01741a080cf21f209ac147828519ee33d467c806f033a3f2c0f380d923621efc35a880308423fec682867d0d6e340aaa0c27d094e1aeaa9fc0db113549460d68cf7034a33cc01480232a7e1914a5e92511a0154fe29680312a7a5494680553d899a102aa7ec341014209ac0748f8b113a130c25e8d011a16340c30c8ca503fe53f467950799a12105467782ed194a036c0728f530ed61e447908cf120f254ee0ff8cf2aa730584a865079994a0a0c1a0805b1b523e36255803b084253ec3ba88390ee621fc3b5881f1016036c7c68d0b0d9a186487484e10cd63dec1c98481104e220c35986bb04f241e27c6c4ab00761084a7d87751072036c2678d070dae3e32a81c203040218d46528cf919e600eca9b8d01082e12aca7d876b1e9a202c3c888052a0633e414886c90cf643ac67b8e7d1bbe0bb46818397045e114c2ad8cef0a5a14c47908d0719e205c42e285b8aa6f00ec31a84d3099a407ca988cff0cf61074a7d876b1e9a20148758cf71bbe340c6bc953589520e542275533840633e2a98c291099a1b22a97c2f119dd470e36d89a6a2db103420f8405073233fa7e5c3410c3a186c6808fcb1a1507b61448cf700de0a0c67c82911a16015413580dd095e1b548b6400f82c2015417a800b1e863d1c7a4800f03d9002e004800b238553ce14794f319e954b6037819d236154ae1358283050a33d467e819d05ea2ebe0f68797175d3de636a8f78aa53342c25c84bb1a02549e29d8d06a97b32940cd81b90c8a340431a8d090c2a034405d803b08320184832876b0eda1dcc6818f4d01ca1ec43ed8cf904da08dc87581c5054619eca5e86db07363414242846aaa4b14c4a91c73f1a0d54860cd827503cd547e78b8060aa3b09b411b941f1f860862085c28f180200b407a810b0e06412c38f81fc821703ac017802d0a5a0a3c02d863d03fa0bb40858ebd0ee2547439f9048aa3b05bc03a84cd080a033c20680d1292d546e40587912a360bb40868ceeaa3713c473e8d010c2a18d41f7951988323422a8bc4311a095456008801302121e5c0f348139022204c75e8f0f0212003c0f35513882e170c682551181a23d4aa87c41907da3e667cc8f52aa1b01bc13b8f429e133c2467b54db895612a425684af1a02340c6838d0b00f24ffc9d594db19f1542e2188eb2aa131cfc68554d7a9ae0792878cf6d21e1541e02d8c011e36017c6798035034a00f40198f6d19fd541639f8cfcaa0753dc67c80dd0076))))) (q (q (q (ReplayFast.packedGroup 6 0x12ac88580ce8c8f002c088865502120a4431f8cef0567056c0368055014e03ac0588ebd1f963c4a084d39f29a2192437e80f88017002c0848fcb19f904266778055021230041598fe319ea4024678815b014e01b431c8d090c8a342c0fb86470c2a0084013801328fe1aea401c4bf1a091aee3a086bb0996200c06780d10f11402607a80f701513f8e677800b158b0bcc67d43a7850a0a2c67c8cf7125e47f2084cca5074e028c05684a70566185467780a701d600bc7a9840d080614b40848ebd226633d432295471a150e9e253800b19de2b1468284a9095e12b46818d0b1a0e0e9c67a8f0f85ea5412562c02f094e03ac0568cef0ed61e44084852d205d21766778021004e004c56242b3805e0acc202885d2a2d2b1680480e919fa3e2c17a8cf490bb00bc159840b10ba549a512c6d52a1125de01e8f191fb6138468184731589217678c8cef02c612b4652802f05661014206840b0a5a33bc05380eb0212203c75e800127a50ace67780a701d6129c26584c5097e341c6818d0502c601c478c880f097e341478c8cef00aa129c2658d0702c6029c2628d0300e2219c3b5802f0a5a101c2168cff27763292005c00b0996341c67784a702c612fc6828f1901d6029c2628d0300e23caa005cca5001633e4017885d0806144c296840519de03ac29d8d0702c6043c75e892f0c2a33bc0538c01226633d4054864501ea342c67884bb0565002e0058d05005e21742018021004e004c51280e91ea254a2005c02f10ba100ca938f19005e217420286150806144c2968cef014e03ac6008163095a3d1c036800b19e233d407a80a890bb3f8c75e8771194a3c3c67a951919f210b421a94fd19fd0e9e0168c01095e12b46858d0711ba25dc167885d074e03e2a8cc027002630045128283113a5564a8c8d049e1f32947f18ebd0ee21e64787840d014e5554ab28cf901462892ab2c40d014e5386a708060aaab4f54a70c00503c93f8e677802f002630047f18cfd2aca02b40b1815b1a0e33c407a80f7194a555467a853b081653843208d052216342c21986b51a1153865128cf9014e00bc600840b0c2a19040f58d0b0f7e1b54a705555851e5552ab2ccef01d63c4a7f1ccef01d605847894a2599de015405380eb005e55941418285050233d467e8cf702c201bc7f18f431e3234142188403080a14b430a8a250f2f1e5c56055658042009c00980e5019d555601380210026033c677802f1802058c0ad8d0719e2418c07a80a90a76102aa8cc4a91a16340c32289770d913f2e7e58cee9fc73cc47a4810f1fc62b02a7ed05d1a1152f63d08f49033a412e17a81e49e9753dc4a18ca49d7f11c4235857f0ae52036345875f8e721c0a31fc021004e004c0688f19019e130c682410b89723294a65841704061d7c30c8d08815318fc3238702814f09ac054880d1a1600b4053810b0d7a07f2346cca508323d4a085c2cf05da2034685810b1a0202a405380ab014203ac6008ebf19f209b41388cf719fa1a3417f870319de03dc6788ca51e263d2c75e803b0ee233cc7a982012a313afe00981ff040633cc6528d092aaa53f4682480d8216340405380af014209cc67c880d1a060e5c1018ca51a121864a87480d84e633e408580a9014e09ac016880d03fa080ca30480d815209e467b869104e633e413f8cfd014e028460082ed059e0bfc3818cef01ee33c40ff8cf311fa3292085c0a9014e30040858d0312ee342c13f880d19f925de017802d11ba191434582cf1d7d203601380210216340c262827312a633e2085c0a701560284075880d05da0b3c8258cfd12ee33bc0858d0b04f209cc67b8cf9224233cc65291af80763dbc789410b99de00bc322953d0a26042c07c504b859e02a4053802f180209fc13b8d0b19ee19143468ebfa09654f24bbc373101b110405480a704d600bc00d8021004e00b40098c0103fa23742f1905b0c72191c68587a90d361a7c3508d0904fe09cc1158cfd19f20b44a3f889d03fe1c0c6828cf3194a39fc210803b1fb60f7c67f40a9814e09ac0758021004e004c0548d0b04fe09e41398cfd19ee33e469b898106620c6c1238cf119e6080c1588d09019e3294a7e803b1a0a10847c694fb1a021dac26584c50f3a341c4bb8d028c87203408740a9814e09ac075802d0152130c26684cf099234146808d071a06190c0fe82ed29ee33bc2988feb101b3afc11746438d8a02a6053826b0042009c0168013019e02a41198cf704da33e436494bd2a7502a6013826b0042029c017801b18020b4405486c90c7b18f432140a9805e009c010801b05a20c6c053826b01d600b428b80f719de11c46788d03015218543228d01235e2034a9151afa35a260419e40a983fa0dcc8d79266814f00840138cf504f609bc67e8cf912a633d413e8d0b0992340c2668d01072e133c683827519ee09bc67c827b19fa02a4053826b01d600b4360822d0466091c18d833119e633c40cc89770f421d7401d8ca4aabf1d0437b8692aa83186c13e81e70f7e200caa0555d99de1854aae81f319e95576aae8f19032e09f4aaf806f19ee069c6798ca503ce558e78e95618ed63c6aaafc27d095e3c640cb88bcaabb00a4011816302c2341c67e84cb12a52ebe13e85310c462ebaaadc05519dd556625784b9096a34146808d0300f22272aaac013040634241a095552aaf) (ReplayFast.packedGroup 6 0x33d40058d0119de029c311800f1eea33f433e828b19ed0bde066812d001a341c67780eb013e3c644978d0519f221741438281021e342c67b879310420bda096c10919ea0034683800b1a02004c296812d1e3224bc0858d0519f203342e1885d050e0a042dc8d0b19ee188c5608f8505ed04b60058d0119de14b40848cf5001a341c0588cf1014e008401383a702c233f439f8ca51a1604b47d28d0529ee250a096c5c501720334754836f025a34ba1d3c10919ea002c68083a719fa18fc142828b052633e467b8d0b00de0674527463f8d22191c31f8d0a8d23042467a869105da0e9c67e800b1a0200346838797021233d40588cf119de0154053802d23fa22f467b81990662437486f8cf3224208d41bf8f0719f11e5e31195088d230e9c67e800d1a0e1a44a8443a780163404677810919ea015405382f5074e1a4468586471e861dbc7a4879707ce53846524797814e042445d8cf48d23042467a800b1a02029c31188bb0c7f002c680810919ea188c355800d1a0e02c4678802f00de01c44d28cf71a06131c2b784710d2247b21d3c10919ea003468380b119e2002c680802f019a0e9c037807119ee340c146856f08e2342c348862323da26921d3c10919ea33bc02a80a71e863d241d38d0b051a3c221d3c00b1a02029c31181ea85ef02c4678800b1a02156c2b788a91a05042617b828919ee01bc053828319f224bc6778055051e33f40b08789104a0a4468580cd001a341c0588cf100163404084852d0b8a1aec7548d030ab622a2084c2f7050633e44978cef051e33f40b0828919ee01bc08442f7801a341c0588cf101ee03d467780a701d600b4600810b074e0bdc685863d0c8e07f41768f470c630584a8242f785ee00346838ca5001634040108027299607fc1018cd722510e9e652800b1a0233bc29682f7001a341c08580b119e2029c075802d0c7e0e9c0b08cfd0b8a1aec681873f1a16003468382f7016233c407b80f5001634040168c010e7a1c0c31881fd2996080c83c4631801634041cb800d1a0e042c30a86312a1e342235dc4c7296118fe0058d01082e003468380b119e200bc00980710002340c03084c70ade11a43ba85b908e620e42dd84de874f015479587891f420bb440a800703fa185444b42f7801a341c01080271f4a3412085c021004e004c0688f19019e1304682400d816233c42c883a7001a0bb4016810b19ea0a3c0fe8c0101ee03d431e91948213029c17b400d821633d41d3828f19de058c0058d010a6202c467880f701ea029c075802d18023fac3cd881502123d1c0378071001a33dc68183f10662185469b81fd0d220bfc381410980163404497863f021233e435d8d0a874f042c67a800b1a020084013801319fa3f2c1d380d11e3224bc6828cf91ea20a0c68581090d771864aa843a799fa002c68080eb19de3f2c7f5879b102a3cc40858cf502c614c40588cf101ea0154053802d1e8e54340068cf707e20a2430a81fd05671c74182410b874e33e40058d010d76342c311879719de0acc08547978016340467780eb05020a1467b8cfd05ea1e5c7f546bb874e33e467781630016340429880a701d60a1c31f880f0c8f02c4678802f005a01bc0388cf70c8e340a346c68f28690e9e497810b99de058c0058d010a6202c467880a7005e00b408586231a160e9c037807119ee340c146864789921a3c119813508e10e9e67780a702c6002c680853105ef03ac407410ba0e64ff41f840b185ee042c68580b119ea33bc0ad806d0016340405380eb0042009c00982870c7e0e9c06780e91a0a12ac7198f2b1e1e341a1d3c10b1a1633bc0ad806d0016340402a80a7094e132426784c30f12340c6838d05102a0e5c29894f707d50bde67780b119ea2b1467c82f7125e3f8c0058d010042009c00986ba85ef24bc0858d0b016233d4677815b0016340405380eb005e0334149828d19fa33dc17a831d297a3f8c09284b10ab6340c3618470821702c467a8cef02b6002c68080a70c4612e408582f719f224bc80482f5074e33f217bc10b019a002c68080b119ea188c677815b01d6004c140828519ee33f40ce952b063a0bd45d7852d114a402468387b71e321e7c68282f70249042e0058d01016233d43118cef02160ace5628108821733bc0588cf5158a4022084c00b1a0233bc0758021004e004c0688f19019e341426084bd1a0e338c68140b18016340467780eb0042009c0168013021202c40688f19125e341467c82831f163d447d381fd097a342c68382ed0406340c684861919c502c63238cef01620a3c1598cfc81631a34685806d19de056c05380550222042432380b11d7a002c68080eb005a004c0fe82ed059e042c7a38feb01f234142968d070a2e13042e185b88d1b01b4677815b014e0154084864701623af4075802d052207f41768f128c8f002c6808021004e004c25c84ab1a16341414893b282130444323828f205e33bc0ad806d0016340402a80a70d1a342c08484b904023294433956119e51a360888647051e40bc677815b00da002c6808055014e18d4684868d0ed6219c25b9522a05f002c497863f19f2080c08446478c8e3424817892f2a6540be67e86471a1218d46858fcb2013002c68084b91fc733bc036815b01d6029c795464799fa04440058d010042009c009865502120a4432386bb894e)) (q (ReplayFast.packedGroup 6 0x99c109832d1a02188c3128621082e1ffc68594fb04c6341c264876b0eda340c40588050f6201c41cb822f03861d5c297853105b21e2c376888901e64c542ae8452865b341478c8ca500761334685827d098a340c03884cb1a0e129c652805329d23c92062c0c51a0a1cd43988ca5014234241028cf30076043467a861500260cb4680805d203e1dfc67f8267083a0adca7d828520190cb60628d050e6a1cc465280a11a120814679803b021a33d430a8623082e1ffc68594fb1a0e40543b582671016377ca8040c5821a33d40508d090146342c062862308663402131c199007653ec0e287b30ee5043e02e810f019d07a630a8d090026028c68586231a0212fc44e8433021f00ac202410daaa2028665280130682028430a810f19ea016c31f81ff19e6043468086191a16008442e410d850632940868802821f02841a080130c3618746858d01050e098a050c10f194a017468084190142251c2ab898a825b07a401d951e8143043c050805d00b619543268ca51a021064677873f1a0e12dc09683ee8143329402d8cf501420d7a087c7991a160d0432a8ca500261eec1968cf50c9a204c3bf80cf19ee043c142806f1e5233f47a48f1d0ed63d4c652841f19fe246caa38d0d1a0d0cb63dd87991a160d0465280131f160cb46808419101a341425e8d03072e018c40a877503fe33cc01d8064901b3c64452953a865b129c14183410016004c44e84cb098a0ff41fc8d051a0e340c19680352aba3ada196c071194a0a0c1a08013113a341421086cd1e32014c60094fb1fb61dcc3ba876f19fe21fc41c866b09c217bc23983d70a4e02a46778163113654bc13c8cfd19ee0e2c17e832d06f91eee1a08ca50026203467a863f050607fc67987bb114a340444e810d1a092296652803b20ca340c25e885d9f1a3412406c7991a160d04652801304fa204c3bf80cf19ee043c7948f1d0ed6217468084b910192176652916d194a018401e8cff073210b4202481384fa0d046528013019a129c3dd880d1a02227426584c51a0a341c68186cd0842537caa0815f02ca06746788cfd19ee0cc4890819919e5203620c87588f7702846524799868232940098021050e34140678f19084213342648d010f2f340c7bd88150eea525a3c1c03307320e8467f8d030836269a348cd0b0992340c2678d0729ee0e5c03880591e32129c0d68cf704da53a47a18f4129fe0faa323ccf90db624bc26684c51a16340c32381a5035a33cc8838cf68c8f131468184cb1a0e1334685892f001653a465281af8842014c0388273094e3de444d9115006a0e6475b410d8c62341c78c8c0103fe33cc01d8647099a13146858d030406342421086cd00c23f6c3b58cff0f220e6421684070a5a14e429e8cef035e058c0fe82ed0219191e31f820324a118c6265891b0c6214ec8728cff08164ffc21a803d0056340c684863f19f21b6c7ed463f8026555a318c40d0842342431c90e489eb177430843a7807609cc497894300c233d43b5805b1e9a004c13990eb128633dc9ec8cf48653377c0388d0285ef33dc8978cf083c7039c26195448147342421e84d32216028a085c39924bd028e2618f7681430d044978cf91e323414009810f113a340420c80a3014233bc08585311a0e3e9c67d805b19ea18741798f6903d5042e6778341125e33e478c8d050026043c44e8d010832028c04f80a10216341c7d3805b19ea1874a8a881307d9042e6778341125e33e478c8d050026043c44e8d010832028c096810b07de016c30e8cf4825b106440888151d7a1dd46b5800300c9043e652892f19f23c6468280d1019a0a1c14182811a1633d467b861b1e521efc40a810f1a02018c1cb83931a0633fc24285cf086e13d2087cca519de24bc67c828319ea0a1467e82f5050e342c30d828119ee3ca478e876b0f763af478c8d05013e078c789852d00060194206841f195a33fa085c01301a23c646828341125e33e47a88d0b113a033c68084bd00c60e5c6814109870246c2058cf4d021202c467b4109896a54cc0d6828f00e2002c14a892f0402556c677886702b633c4897833121ba0ca411986a104d102c633e80b12a6503de09f8cf0816343acaa740a7872e12d440583ed00b201c4a1e8cf9125e53544334063883243a2013c01300b64f6467b876b103e0d040678f8b052233e468586cf096a2562010c0e91ea100363288cf480173004017800b1a0202c467880f501ee003425384b9096e12c46858d071a0615bc4068470801b00840138013001a341c03181091a16133c067910b00163404a7b81091a1600346838ca519de029c02a812d00c6042c32386310f050426031800d1a0e00840588cf1021e33e47d68d05001634040848cf50216029c7a5410f801634040848cf5001a341c0318021004e3e9465294f11a09018e096810919ea002c6808cef014e0bdc03183a71a16188c0078cfd050a0a2c67c8cf729e63ca468287bf102a44d49f98d031d2633fa031c0cd025a042467a800d1a0e002c6808cef01d6027c78c892f1a0a33e442e82870502043c6858cf70f32188c03143a7825a042467a8cef014e03ac149828d19fa33dc0b082f51f350bde096810919ea003468380b119e233bc05380eb0ade340c03882f7074e342c1498cfd02c23e021d3c2f7016233c40068d070ade340c2ad812d0212) (q (ReplayFast.packedGroup 6 0x53c420b84ab1a161d6430a806319ee33bc053832900cd029e0b080b119f9018e0138cf5194a008ca788d0b00c633f40538cef0163058ca9140a7804e33d403784ab194a105c011826f125e019e029806680c7009c67a806f0956329420b802304de24bc02994d500cd009e0118295194a018c1488d0b014e341401394cb1a01009e0538d0500c60a3c67e828919ee09ac0668023194a009c9ee8cff007a10740584027818a018c1488d0b0046029c682828f19fa0a2467b826b125e3294684842101e607dc67990cd004d031603182911a16008c0538d050daa12bc1448cf700de0a3c67e826b017e016c4978ca5081a03cc67981a51a26340421a8d09018a341c318861519de05840f640c5994a014c00581651ff6219c01a88330f05029e0318023018a10341448cf700de0a3c67e82911a1609ac4978ca502121b3c68484330872340467f84b9072600f4030889b0ed605940ae880b014e341c67883eb1a06171c29686ba821309ac1488d0b051233dc1478cfd021210344978ca5021e3e3c40f86b8821f0a44685828919ee0a3c67e8ca5125e12e468084330856342467f905d0ee61f6c0874109994a24bc206867b0cfa340c7638cff007a01843b5877310161f6c084810fa80633ea084c40d0d9e1abc3568d0908663f3c68040f380de014c01d8237033601843b587731e9a1f6c875821901e60a841ac86af10cd0316031828919ee0a446858023125e32940628d090d9e042467987c301e619ec33e87d91a061dbc763905d19fd04260118063018a34240138ca5051e33f41488d0b125e07dc8668cfb1a02042420c87db1f0d009e0d28023194a018c1448cf70522342c06680bf00b6002c681867d004e417467f804f00660e641cf8d010d36106430c81f716b10316031828919ee0a3c67e82911a16008c0628d010c7243340878d02818b018c1448cf700de0a3c67e82911a1609ac011892f194a014c25c80c5025a340c763839b090a3a4c33d89b507b653bc027878719e61f1c875412d80c60a3c67e828919ee0a446858023021f24bc14a867d040233ec1c08f7c818b018c1478cfd051233dc1358023194a33fc01e8413016324bc652820100c233ec6798773070208dc8fc406380b6004c0628d051e6a340c05880631a0102c60628d0500b6004c25f80cf00560d046848639086640c2031c0c51a0a016c0118ca50026018c68384c127b2033c67b83411a12028c685867d021e1034058410f8682028c6858d090982008c65284fb2a2602c61d3954e80c703146828023194a018c20c8d090146342ca748273125e329402990710ed608049064063896201c40628d0500b6008c4978ca500c634240518d0b04e602c444d803b2a9d02c6652816519fa02c47c74063872e008c4978ca500260d0406784c31a163e6403140c580b6008c14a8ca50026031468483410842033c08786471a021f546858691099e13240fe8d071a060bb4a748cef0a62190c1178003102a1dd4086410f994a3424011892f0016043c6808645099613146858d071a0607cca7481ae821f18546528421004624bc3ea8d0b09921e5a062c0c51a02008c14a8ca52996540c68540f384da53d2062c023125e32940298639040218c46798d07007612b40628d0b04e653a421a90cd1a0601c479240c580463294100953719e5028601e841d1fb5008e0798d0519f2008c02e80c5014234240098205040633cc67a810f0ed63c74a9091ab19ee342c266877e821f329478c8f1a81e733e401180a11a12031e25f8f968047028468488a70142342401180c71a0232940878d03025a33fc2098d01014234240638023021e340c0968cff0726028c0798d0a825b10e4aa1410f9a02028401180a31a16342406383971f6603ce3c68cc8804734040628d050046340c6528f7b102a1dd420b8f191ea5008e6808d050956329420b8f19018e031400980791f1633d401180f326be33da079c0c5194a0a0415b824719de33ec67982f30259008e063801300f23e2c67a8d011e32031465280f31a160a1c0678023021e33dc347823306ce0d7a087c4ab194a105c78c935e81e709f407940c79a02031405080c681e7329478c9414818f033406380c11a1232940098205040633cc67a803b01e6342c8d587bf1e3a20543b5810d1a0a3e9c25e8d071a06228c677410d882e53ea079cca50076028c2678d051a0e53fc31d40c581423424652810d19ea081467d8cf3007603140878d010c4603cc68580a3202a341420b87ff29f6341c3b5880b1e3a3aec67e81c3099254020e1c6231a160a1c30a801318021b2433d86a1093e1cdc1248cf6821f03140508d090c2a043c6828431272e3a54866920f0945043e6528cfb021a33d478c810f099613346838d0b04fa33bc0b187b8821f32940508d09040a33cc01d810d19ea33ec30a8013203e33fc20e94fb0ed63c7475d8cfd050a10d408740c5814234241028cf319f6043467a861500261cd417580c5055a0abc0f48d0501e634040e1805d203e043c0678cff0cee01e46bc849d11aa25540df88f683873c6425384cb098a341c6818071071633f46868f491d7503ce050810d19ea0ab40f48d05194a34241028cf3007633ec20b94fb0ed63c7475d838b19f9031639a8731194a0284684820519e600ec67d810d19ea031406684a703d2341478c82b7046a) (ReplayFast.packedGroup 6 0x1ec11c8dd089fb40dc20144f1851e402a24fc02d00624b0c84b83dc88a7037c04c445181fa36721f7c7190e890ea67e88744874f104c1d3410d821a12ac8e643a7a0aa08ba08bc071022d0e7e029875a870302cc05e819486d3085c95b436583ea0da4180435f868608948ba895723ad0d66340914b06410cc681b840686532414194432d8d32099c26491a0801300246b682f70cce19845e742f79ada0bdc5eb432991ea29f218ec67504210bfe34f91dc85fb1bbc8f442f78bde35b49ab42d9806208ac118828d120d0a2698885f684c7424c307421d8d4208941a1826684330d9418241eda76a49cc8498faf153107a61db85f483cf0d1c17541e59c82387c18e8dc683870e6c23841af8b6e42d202dc07900b60a4491741ad80f2131c893400b801634fc69382371a7104b6399838e821f1be4380830482131c148e341078102356207fc3e70c5903de35384f681e7112c841944e818b0af40df9471042e231c0a182e0816b03f48dd852481633ee416e40a98d4a1842052c6a10d25028e72283a880c7199c2fd405d8d42089434c402788be404a011c0930172038c27e822c80271bfc37b8302801f1a940e98988801b0a4c895400b8016385c11d8dd8801708f411c8dd480132d444b28b5d16c50016026938280071a7c82d40018002003c0728cf904e233f41368cf704e6342c1378cf5015e02ac6778ca500063404002876b2a4a546a002c00f221632940728cf90006340420b9510800700041388cfd04da33dc1398d0b04de33d405780ab001e034405d80b3194a002c600864509e20bf417f93030a5a541ca8d876a8003003c05a80010006340488594db095a549a001c00f0956442a000c00119de058c683800d000a33d4013800305fa0024680800f22163294a6595088013003c8858cef02c6341c0ad8cf1194a300431890630151000e007910b000201743b9887f0ed63d34677815b19e200340028cf5004e33e406880b9194a002c009800919ee000c67988c1040233ec30a8d090db61084393866e801344bc0c390de8007066ca8e4001801a001467a8001004e33e4677800f01a232940298f25006a000c01e803b1e5633fc67982ed01610006677800f01a202e4652800b00263004037807100da0294000800919ee340c678805f035a0cc43b590dd1a6e04fc3c886a10ad23c4c9eb8ff4800b33bc0118cf3033200143b58f1d158a0792011c00d00460014031876a800b003c0688ca500be0174000800480c73c743c88cef001e002c0c38cfb27b63ff417b4023804e33e40068cef001e3294011800502c6341c885805d0ed61dd478e883900c63404a78950880c7003c677910b02c6341c0ad8cf1001a02ec05a80b3194a002c600906300c6028c67f8a2512ed028e02783990066065c75a81e70a8218547f34063801e33bc88581631a0e329420e891b19fd01760078cef2216058c68380d1194a4eec7a98cff29ee246c6804005804e33e4677800f01a202ec652805310ce3d0c7928f950ed63d24002852d1ea6079c20683e70c2a1024680402399de003c0688ca500de01b40528cf719e203fc083400d801e00340728cf8801b003c0688ca519de33f40b0800d004633bc67e8161194a014c00780d100c6219c3b5805d19fe028c01a803b19e602c60d2800f017202d40598ca5001607f430a803327060e6468182011a0222c468440a399de33f40b08ca500a6003c06880631e490176652803d00b9018e67e8cef0002002402e876b0f22252202ec00f01a2017c652402399de33f40b0800f01a202d4652800b05da008c67a805d00de01c40048cf71a0606b40318cff27ce46bc67940678b8a1aea031c05d001233bc0b0800f22160bb467791df194a1daca45405d99de058465282ed004e1e5467c402781ca003a011ccef19fa058400780d10ca23292007c0631a02019c00784cb29d5003e0318d01004e33d40338cef02c233f4009805d21f233dc007876b1e3a4f6c67d400f8146003c68280631a023294011892f29163d4c67f840d014f0e6420140a380ce018c6808cef02c6549a007c0a700c6340402e8023004e33d41378ca5125e014c00984bf001e028c1a080cf051a33dc03780b11e8647f43b7861520ba3a5467f40b1801e018c680805d097e004c0518341019e0a4ca6a8cfc801f018c6808ca5004624bc07b86151d2a33fc01e800f1e5a208a007c0c500c6340425f80f70c2a10141c8800f1a06342c009805d01e602c487c8cf70cfa029c7c9844e81ef003c6818d0b00c6340425f801300ba031407980b121f233dc33e802719ea0674053802304de002c79487b71e7a208410e831b09ee11cc228855b023a03da079c00f1a0601c40798023004e33d4137892f001e340c0388ca500a6029c0318d010c2a3a547868cfe81e7029c011802719ea09bc652892f00a61ada058ccfd02ca02c2062c06308623402007c0631a0243cc01386151a62009c0318d010046342c0628cfd014e33d4137892f1d6614b40078cee818b018c68084bf014e01746528023004e33d4497801321f21ad467b8d090866433430a952d28ca53aa031c063014f02b40334063804e33d40318d05014e3294011826f00ce24bc3ac840d19de058c058cfc11a0d029e311861d0146342a033c023004e33d46528cef195233ea031c023004e33d41378ca5125e)))) (q (q (ReplayFast.packedGroup 6 0x2ed46858b6f0a0a3c32474c8e919da39a4736499984020c52491c6930d320a34a1449198ea228222e5c55312561c040f38ef9205e24642aa852b2542172c2a4857d1e72075c0ea809b12462bec5728ae913aa2bbc5788a17076613542c980811aa63aac6aa48e9933223a467449199e7224624d5c7511601248e3a6902e9233079c027902f1df226ac49582c9201a248c818803321622462818cef9078e1d3457d492383ce013c1d6902f1df226ac49581b905921c04806874d142e248c2aa803315ca338c0c18ae913aa13540408b53228140be77c900f95ee1d2c57a500d858e24aa805c3c92909402623b88949ffb06142ac4b5396021994572494d96a62f544a68bde9b5301d46d44e2b9c56352406e8d3a9c57035406b8e2a9ff702040004d21846e34827fac3dd07b21a8c8f54a6594ca1d2c5314b5b8e962d6a698c7c701fa34c27f5cfeb16061d2c5824feb8e9e1d4c5b14fe78ad6131c9bc4fe3a9b252927efcb2b0ea62f5a7edc74d17813f461a183349f9f152c8bc4fcb889649727e4c74b165122ce43788b324053f1673f852a94a74ba45294b5980da2d627d9c55722f13eb601781009f4f1c0c28bc5170a2a00ca7d0cadb166a0d5c5804f9b8e9e1d2c58544e3895e1b542714f9980ba13248444f0f8bba3c3a7cbc42d21993e561a182251efd3e4e0618f0b06053e3e26493cc9f1b145c07c4f8b81ba106c8e1493380ee24ca7afc06d1ebd0cbe0b7832f12393e1e06c91c520b93e1606989429f0302dc06584fa9ec33d843944f7d8e0e3f7a7bdc3671ef30cfc19a491385e6244a6cfc2f31b3d398673093e51bf93dd62d191949ed3030423285750aee3abc37e869a9ea31d0c9d587449e971c741834f498bc64ee279fc04b24a93ce61a681cf05d53cde037826d1e853cb607484fa9e574ebc0964569a3160db42b44f25876e48740f44f1989421e3c24d4f158a0a046c3c14f139d9e205c2114f0f83a602a2786cf070ba63c52784c4c9233d3c1e32d85d3285d3bc638e85a30e893ade1a8834913ba1d4c5044eb586f24eda74ac4fd0ca53a4e28285931f89096e70a835104a2096c87690c920253a3e38d83991a1a101273cc3491c8315348bc476380823cdc3b14e338d7a416a717c16b075138a6039825e91e323c418989269c43046c2818e179de2503a6edc04f0c0e3f224dfc9bf0626274a6ecc1c703a200ca6eac7531601371e8dd8ef69b432a5452d4af395ea19745794d9d8dfe0b3c971442f8c2210bc3064d83840634dc12f4d7d840e39f412f4d6da812341a51cca3914d22c341868ab484ef09ec13b8dec9a7f39f40fe8291136934e64b985709a63455c1704d278a1e16b46e0871b0e8a47040b7891c9a27143c2d68c270e3632942a191890d7a479a686c5b52219342e3a6874b1745342635e8e289a0f15042bb4d058ea22e0240ec81d0845340e2a485550806132c20392812329340606580cd01820b449b5837c8f2f178c3cb481f81ce207a10cc2cf043133fe13d904a91d310544744cfd88b64df267dc343289933e606c8f52958b03245624cf78962476a54cc431153133d623a95348f6703a43d948a98d4e22a217ec58505f933ce2558f3e99e31914a984cef81d24052671c589266d335e2bd91a88bcf178ca2b42278bce089a664c5dd287d06ae0d5940a995b51cca3c4a6f817a29ba38fc03728710ffe38f83fe995312f48674ca58afa4242600c69d201d2ebe1ba93b096bb0d149584b59896e38ca5a8c2cf060d2b161b792f6953f0c3c54f41338b6604ca560c2cd24f10e8e1cc83a30a552a6625f8f649517481c9bf4a4f9d6632b42504a4581be419a51fc42b1fdd289651f933514f1124606f849092ef1524864497182b650aa041c23901052596026839b091a0f6a4acc4bd2a852556146868f20fd252620890b2928f4754726492f8b0a1a8c27583c9093523be2e9865911dd242e40e8e78920b174c8f88657221e07a247bc6a71d1d15b638086f9251e15b43e848f5886a261a477c8031d9d23564018ed6918307c418341ed8cee07b245ec1f503f21b2245dc71d11630b2c94548a98792229e33b90608c7f19dc31f48a583f20c02451c6a7211d21ae96f83b11082206c739485d91de2a2a40fc4c30019204e80d800d1e75203632c85d3076e200c8f842638396098a401d14910811ffe2e9865b0c4d1fae3528349055e487a3eac7871cfa0cd23e3c0fd0a49051607e81448f8717dc8b887948f7f38846a682391c5d1eee3dd8a59151a0c4452247bb8f762a941898ada8f770c341878b348f7301ac0298f388f67130c27d47998b661e642ba857102de1be43a445af8b5e1e66398955e8b5f15d42b890450df21bf4947911d0e92437c34d45ab8b56033c2d994308b5716c480841298b56119406785af02511e5e35e905b0d361a840614795857a0b823c6c2070f0f0a3c0fe4309833a0c223c1c44b121619fa3adc5d303d11d662b487448eaf1a7c74746ed86ce15a494744f58d3a13d235cc33f28c51ade287909c8d6b06fc4358f010fd617da357cdcd1bb60bd46c14691887a13ca328c5d30e261bb2326c2bd1b41008e2ee80270d4613d44b881a70096093c01146478e32169c321c6c50e8118fe1e494488c6319646be46258e26211c43a91f28ad30e3c9d587428387131c0e14541826e04f40b885708a5f) (ReplayFast.packedGroup 6 0x190e38d85b50c85055e9ca8156a2870d2c73451418e8a4aac3a14749856e0a141438748a277522427e4e958dfa1c0474a51378a0241824eac56d13a93e8e15a8fa2a26b1d2c5a651338326033a7e2c0e10131165e2cb8fc49267165c4994da98b2e36a2897c59727593e9e2cb8fa68a2f165c28b41678b2e059a529c59714a53d462cb8f509bb3165c6ec4d018b2e34026cec5971b39204e2cb88128253165c094481f8b2e207a2d5c5970b551d662cb8758835b165c0d6449f8b2e127a895c59727e93cd62cb8f34800b165c00250f18b2e43c2894c59727cd00862cb8020801b165c00651278b2e450a890c597264d44762cb9372a127165c8494fa38b2e3e8a88ac59728d9442e2cb9430a20f165ca2242ab8b2e0aaa87cc597275143ce2cb93ae9e67165c7994e358b2e38d2876c59726e943a62cb93aa83db165c0f650e58b2e4fa25aec59716b905d62cb8174a1bb165c9c150cf8b2e4dba277c59709dd42fe2cb936a89cb165c27250bb8b2e4cca168c59705a1425e2cb90969f5f165c7d750b58b2e461a3bfc5970efd42ce2cb9128a14b165c87c49538b2e254a837c59720dd05e62cb81789f4b165c7d24eaf8b2e3aba067c597019d13a62cb84e88067165c0194e7f8b2e39fa848c88510ed42261b9901a9c0f381c34c508385960dcc852507999da4222839c5a32139368e2d18a4d1b4615d2838ceb30ca5419638d9188a0c70ae417450618ba61c4c9a25055837e1f0a825d0450ae93e168258f851fd5412e7f5874b032204f281fd257259940c62cb87190c8e50c26e3c0fd061e371a817c1bf01fa3bdc420884510de1f9c17082e30dd24912808c3551d894036119943505161d0a048c351012241440ab844124f9400e2f193a486431fdc1904fcba142503a7ded1510e8915a62cb85689f0b2d8c0c8947c82a701340a94f6983f2179a795c2c10e22223a18fc5d50896140c1db8fcb23e245f4420831f226d3c3622583e09c0f381c3814ea58a0245ea734c5970e3a15a23c0c11d023e1e0270bce970f2d381e37c93791fce4042701c1bf01fa1f0a6f1d32323a537762cb8733275a0ad47954d9f8e3247da5a3c74b168d362e3a58b3c9b0b089493a805c9b030f542954d559b7614aa6a9c09b1b76012c27a4d33837e34725abc57f08be009ca138574967f2cfc9208b569a33165c28b93eb00651a2e2bd85a30dfa1bdc2b8868b145133b62cb8fbc99d31af49e84a298b461d024fbc6c30e85275669a857084c7165c131499f8d7a46524c5c6a31d4924f606c91ae926b104c70349138bae400a357c6af122636046c242e584fa3e120edc1db0d4a0b92495c7070b061cda2cbc597131523561da85d311a9165e0c88596848b020412249198b1e1cda461c57d217521962ad846890971a9481f46eb8dd60b7a376c6ad10b917de1e48cc8813f027c03045978b2e1d3c9a345cb9e0a046c85f87a2885310a46ee4597927a1d2c49a44298c46378a177c2f105de362a1f2cd9f1c050e8e1e58cc886bb178c35e91ec8647174c32b85f4818b21a443987d70fa61f9c06242158e060ccca144167867e0d9c95686ec804b24ac0f38d330592154c012898b266504163278008804b15542a98105004a1d2c7ed8667027b1d345a64025820a154c2aa892b0e02338c79c8183004a152416485cb1df204f410a83230cca2ecc5c083b302cd0c8e2a4855519da2d0a10acb4f0cca2f320b3c4d5146a28240408483104e20b4776886527924f7c2df8591196a2efa09ec5cb1e72079c495870119c6060c2a98105004a15242aa81b90df60d1c77e8d3315a22f0c5bb8ba9145e2d5c50089d509aa020409e8483104e20c477687d32792090c5dc8213042e1d642be8bd5031a0cbc7b493a8827b28041d684110a5615f45dc85052792164c4298ee9109644ea082cf3903ce0754495870119c6060c04d83910a9215542a981b905920ae41a38efd0b963be41d185f706462b444cf89a117862ddc5d48a2f16ae28040408001020a0eb4295857d027a2ee4282811b0b261d948c28d18820b020426a8483105620c440c87d30852108c12282430072230c1f2826d01b208543b78f370226165c1ae810502cd0c8e495870119c6079c79c81830aa615242aa81b9068e3bf44fb832313e6289c5a18b6912322e924fbca1515962ad44e9891915610c8e2e58f3903ce24ac3808ce30306154c01281b9068e34cc67686fb05721d640c68355065e4ea4674832316da27dc5148bb712330ecc04084d522810c8e191811b0ca324644fd43238a0a0c8c70b87fd0b22164c32887410d8a2f1a676c5550aa6172c49586fb057234cc1a38b4f13c61d640c68355065e4ea46748b470b26243e282890e99d316c465a45f78dc227542fb8871105e33a45588717168533a6676871713e6289c5b48ce9174933b650a8acb156a274c674c08109aa0ecc24149d595a21c5c5d443a38a92154c1a38efd07461d3455e43a39256009437d83471a660e8c0c693ad0a53131c1fec4c90e810e8e4958701004a1bfc37d8d33068e27541d1852907560ff40c693ac8747079c495870119c63ce438386fb0dfe27542aa834707461cdc35494610d7a26624eac92b0e021bec37f85490aaa275429483ab224a43943a049d59df224ac3808ce3030615242aa855305920ae42a085770e961d345e08b4d178a)) (q (ReplayFast.packedGroup 6 0x37748f549f58caa004c30086690e4e1d3438c85db142606e45a492490fca210c4fa8f93204e1144767854d13e1409e32387190bb60d0432a83ad1bba182a7c9c9f916de0ec422849f58e0a52141d6845109163b3c4fc89f513e216145d3d4471a4d2d264e88451075a0ec4a428ab294271c641a0865525ae47ac1d686a31b76284c15d923b01fa46bc4fc4a13942627445598af9810203f40004ae3857a1da2300cf850cce19a48fb8f850cd2199c5c88601174e19a4333871902ce2be4334866700261c641a0874d1782191c5718b4915020d1c69cd0f30eb12d2657e89ff069645ea57ecad901fa4572571c0f9068e45ea494d3fb031a190c87c46019f0a199c2a685698e9a2d2207cc9291501004e1a0865523fa1c1438e801301f2177434e8c011b720f5485f870324e639fa283c0c925250e7657e866115c503e68fe80130e3a0d0432a839d01f236e43998569059d03e60ec81cb1cfe1c743829315217e03e21cec0130e3a47f4382834125ce0f541e390bf073a1a9430087031cfe07c40db830306e63e4a1ced1fd00261954306939d0aa6141a07cc703060a03e4301837b06e6230c950813a859f154c8bc41af8e0a180c9584013835e47f41a086550026177434e8e451802517493981d90bba1c1438e839d059e3e9c381802f060a4a3476989b51ff21b049038469079215621cec69d0bba1c141ce4a1d8cc2197450e4ac18dfa168c69c8a2894a70d4408441fb8e1e1c343a78b148027004c2ab81fb14a607ec32a8ac094a70db447fc74f0e964b747f5401383f647f447f8a530396004c8bc4ff5aa7a40843a04ac18e3a46243a181f5050e083a009c71d068249041b68e4f002622f45a88fae94a723fc38e91fd1582294a66dc74f15b9294e32a820d03e24b7c0fa82110e0a51743819027021d23fe0d785588b4b0f14a4241fba3fa4a1c36386c5068207ec8a48511831e033a1ffc74b241d07ee8fe86550e3a07e41a081af07fe072c288860903f636741834511a3fa0d042ed871d0caa169430543ffa3fa195438e83410b4a47aa1fac9b51ff21b0423440138caa300438e83411c9e39a48c482910e66004c30541fb8bb646dc1cc9282835f06bc2a58507068247f40d781fb2252152c1fa83cd078242fc18543f5835e47f40fd850722521c741a0865507fe076418286ff217e52141fa87450a2216b497643ff8c1e1bfc18541fb835e1c748fe8705068219542ed90f507f6152c9b48cdb236e1b140fd8faf25c610fa0d7c549035d0c2e38e830b03ea46220d7c54d07fe47f4382834111fe07640e5860314a61c0485f839926ca06bc2da932722f123fe1ff91fd068223fc1e983c50a0e449a47fd1fd22521c741a086550b4a1c74382860d11fe42b49ce804d06da0de41b982112a963a6c73c82668c271a8c84b43ff8a9a1c741a083ff0b4b1ccc2b4917887ff0ffc8fe83410caa182c30985df262a3fd479d85a5234a41227fad1fd0caa182c560c6ff0e3a0c14283c36d22f10ffe8fe87050682176c1ff850715824ba41e3911c950b0f3ca4243ffa3fa1c142ed936906821c7432a81f9250e003c1ff86c726224c5439992d71fea15a474d925e94c7298c32e92b494c7298c3308a84a68b143498a52e78caa183c30986fd25cd229e35288a6a66f0a3488f4ed58b0e3b5299ac73303d94cce28b8570a5bf0d0432a86ff059e3ebc30751298e461c141a086550bba1a747228c0125be5174939839da62a44a4878839d0596248a993c34106ca4c8e0c680cea62b07640e58032a6230d0432a898924e6076401952f78172033427c52e98caa182c973c7310a5544762ed83d522394b8e07384f8a5bf1c142ee936886d70dac18052b18a4e1c0a956d22704c9425e1a086550c260f1484b52ab8176032c0ca51498e3a0dec8a4528b8af61cda0dac1b50d2d49f64619411196949e638385090e0544763838e7f223949d62b8872d0e0549a61bc80cea4bf013c1054fdd8a123f7292ec173019d495e3318659248948be3a78b2ca3fb48bc8fe866724a3155c7c2522fa3fa198c32c922f248b1d345e25241a316133c727522f9dc245e290fc74f14b148763a689f8a41f1d3c4ed520d94d60c4c5885207831e00328ddd1bb1eb147f68f6819123f31d2c8fbc74f165144862679120a3e71b1c36280ce9fbb1c1c9348fdca3db1d2c7ed51df86aa0d623b4c50101fa1da28eec1d521552d265a486691781476e1a193be8fd31fa454f5019a0323fda8ebc50326563d62838c4670d2502462c68090a0b741c482d51d58582469e10b91a6a39b44e411848b9a06e22e2192c367067e1c748c583251c9d435e2ea87f70ff221b43e788890bf2231c23c8684864b0c9486b4f6b842e3daa8e3c2bb0c61162e383858aa34f112c282811b234e15925a5c74d1695213e4278564a38b1c6c2d68744a3871d342a98b4ca377046c97351af8c8e37728d4d06f04bd4626a1b8742a30f21a44419314a30b1c640b3517b831a44ba8b6c50529293bce282811b0b223bca832c5ad20c9455e15482b1019d0f461e890be86af2b94582835715613a7605c8e9ca2a31d1c0b589089ea3154c0ca42ab824e0aaa72ac18702ee3aa4499812f295939262da80ce9c8f0e2c7a84d479c92351c23b84751a85351e723847b1a8d39266a48e5508f239228a5c36d297e43e28a4c5a90e89) (q (ReplayFast.packedGroup 6 0x1d2c2a28b168dcb0b7437287289d2b2c4481f8b0a9d1f0f1c8674e498e9e1d2c552410d872604322dbc5b71c91392e73e820685070a0c0fe43a59a1a0e92363c6770d8d38d61b3914a89c703742714e2f9d1e4d6a041c0d30105127e014849e94bf103452f4025868e009252ec6fb14b936161a18d849a1b1c6c6864cfd8afe33f2671c50b19c5044e03681129c3709bc7b9432d865a1a526eec7232255371ea5b90e4822f016408b439f81b20e7a5d7c0c9175d04a62878128821b105c08643a7807a0e9a297c2950a5d127e00e849e94bf108452f48bf8d4222fa4a1c0d9283d09f613e89428cd319a49f049138e26244a2b4c6730ad1362e3a5921e9a87392c728840f1cb5009685780249a7319cc96b4d2d8d461832695c6f91d290c8679c832099cf1a9c0458d2a8467023c1348267055208ca670ce8522f13316154820894bb1c0452e8a4c97b3032c93e4321864219cc0eb91eb0e660baa5e7c6c5225d1436380850d0a1642ec174432186422cc639082c303f20c1a190cb31068e30b45608b31004a30b43a58bcf22d60d1c38c87590e9a36446858355159228ac5e08bc915ea14042ea8320979f30b45adc34716b52eee2da8a5696631d2c09e8e4122f2154c3a78b2916622e9e5888b170a02464c92845458a8a45e25afc4fb09392d6e3218a5696970ddc9c783ee968b38bc3a24b3ba09a16d487c49cf86ce46222f8c3ad012104f63a5813d139e4b6a09ec13d0be1295e38d917a8be317c44e7874d22f22b840128a56827b19541a0813d0be21b1e0eb8b3b05d105e632391950d8e05e259dc6ff058e0b247d792ea966f095486c4af3965219645964ac18e32191c69c4a579b2204f42f8854f00260d048bc834714ae1d346858ac917922f04515871922d61d6428085d515ea0d54190c2c11e56085c1904abf83aa079a52bc2af039e0c724fecac10cba27f22f8c9cf0be127561b383ee8be31d2c52b8a650be204f400989d5248a1c343a6872722f236445578ac9179203f49fc82bb0bae1f8c3ee923b0ec222241d685030a02229c5da8d0b145616b461392d10d562afa4eac5f10e0a04f400985db0e9a1c9c8bc8d91155e2b2407e93f905761f9491d8843075a434c77b91651a162ed439885ad13aa349a570cbc10cb22f122f8ca5714ca004c7ed813d0e9a36445648bc90be214042a78d0a9583280c32c89fe957f1a0410b8af2955f1d2c90e4a658e9a29ea52bc5550279292626093a694871aac8ca45438a26150a0e3c01d038e4f02518d1b3041d2876160914c93c31c344f049df8a06457a4e7c55702791b9e9ff843e8cd319a4187831114ad19a65518313148504d609a92768cc30cbc1734613a77a075471a45278dce17e21cec74d139d08c61fc85b8827b1954293813d0012076c293813d0012075c9de82310a4e002409e87090caa277c1ce865d143a2d7c3098b3701021c9c7f58efb0e021bec37f82c5239a4bac5328aae8c2700240eb861305923bec7f5439d8a4e2d6c118c527001204f432a823103b70d340ed42318a4e04f40048a490cd219842938a31140604f40048bd9157e2de404086550e9e2cb477d86ff058a0b1c975839d04621c9c532cdbb14c92afe334866103ae184c1648efb245d2ab61608f6a93c31c3c3888abe827b27842a9813d0cd2198429389e10e9a154c5e24a858af62b02531d2ad04c127867c2852714c62a1429389e125b6062c47f49e18cd2004c3308ad305760c3c5ca8667179e280c92280fd11fe48ec19f83b116922de24efc9df0cba2782542c52714c62d2c5428aad03163faa560c6f715812ab65a58a850a4e2cec2938aaf155a0c3c5ad865d13c2371c57e8b45174e2d02557c39d0cba2b82556c013155a19745574b4b9696149c5314b4b8cc219a4542852716961d3c0c58b2c969719843348a850a4e2d2c1878a03073a2e546e38afd17762eac5d3c57b20c92d2e330866900262b4a59dcb3b0cba2cf2542ca85027b149c5a5865d02792a1629386610cd249122d2c0df04c9149e29385a50e96470a52ec5a3065e1d122b4c5db1509149e29385530b49149e2b4800f22f246142b490b10caa15a42d285db150a19a400981830e9a28ac4fc8ac917922dbc57a8a5d0102085c187852703b24e1404d8d2c8a4f1c6432a85db150a1c1c1a092e723d636ec3998d2d0eb2149ca1045698cce15a24c1d1811306338420d8ce68c034dc466c84191c991696300800f0b4a362c2d28669269e1694334874d03222e2a506c647019d16962d28a0d1fd52d263828add8d463a122d2c5a50c02075c50686550c02169433492d723d61a8c961874f0e4e4d4c9de8b0b166236ec4ed80811d7208c456e8a65842e34b2524c1d72779283630090b10b4b16947f585a50c02004c32a8669141a284e0c29178941b487c3dd85db0e9e2a944ed82bb01fa48ec1d683b1290a2c2a305c3550eb116960c185a50c02004c32a8a650e32176c3a5860a93eb064c818460b8e0a2abc4f0830f057603f49fc874d24761f945a683ad1086182c77b90d30e622d145d38b408b4b060c33487190c021c14009874d0e4e27d44e08a0d14f6284c0ec85a514ce026c1d8808102ce350ca0383d88b4b072c3238a0d10ba176c38283410caa1a8c2d28e85067e292411882171692100c66284191c352d26879901a9427191c38c83410caa) (ReplayFast.packedGroup 6 0x41c401948038e3a0de40fa83028757072428b83ab21751436676803315da1a4c34c86c304550cc67ed82c30e12200c19887210642178c3818efd0a1a1ccc6db433190063be41984b038a1a165ca2085ed18590cc67ed871d1006438400982c3014a1c2481b854522f21d2c3a78b271d7245242a88b03163a2cb44ed83e7027619e4198811b1b9540de81b81d51fb643848785037a1563f6a401cfdb21c2200a809d34f163a4c045854803a2d63f6c8ee82c30e121c7440181f906421af49b385e70bc6468c33a865320b640dc39990ec9007404c7ed8e8f002602943a5874f23f22c745888b2d0ba641dc401848aa0ef0ed483b50f1814a45e4345c68b20e541de2ab8b029d2b1d2c3a781891d2a47e2809cfdb014a404c8bc90739de245242d190970af60de483b904aa0273f6c05291dd22f21a2e38e82c30e1245242d1909722ee1a2c2bd904b1f4e377c0e4939a9fb745ac7ed46138b0e168c8bb938d0c2600c400f8d189fb73a3c2a980a523f23a3c05281db15e615342ab8f850e961d3c5968b171fb62c4266dc3b729512c9e3a58cda95e71c6435e85e3232a4bbc5798f3b0b52192c329837d0cea3acc145918c95e71af438c899f09e21d0a32ecaf30cc619745934e75a8421d0a5f8c5511f09000e34f87190d7a000c73a8bf120052d5e2d1868b20e62d5c9264fd98d3e3a12747c0a522f106de2ee81b7229539d62f190f70186192a6b6d0cd1fb21a4a66cc0cd03f9055e0ab8d6c995f0ba41638282985b1c2487882e8820304042a04bd987aa3a3a5bdc1d716ef19cc722494d929a17ea162d1b50945055e23793ed17b2258a09fc2c902ae0b149638097016e04fa5adc1d709e90b662f482d92385292628094a8926b251c6578934923324645248b9296732e0c5ce494da22e2532141c2110506083255fc69f202643cc3494a4987620ed45bb491987660ed45b2475991da085c49346c79cea2ce2330c4f50d3a43744914347819202dc1a344618cf228c222ac3b526410b1616290cf05b247321f9c02f0afa0eae2338d06868f0adc92d41e788124e0466c40a5a7e2079c2ab80a4839f17ec86a83b716f102960c18abf068e30b487681e70d8e063401280a50756073c04983f3077e46dc8978a4908aa12721f9c1e7004a0d1c0c686c7157e43b41d581cf00621c2448c8517236e0d1c3ac912f0cc211821d5c34703ce1c245bd8b5b0e021bec37f82af0eb244bc33083f308c20eac48cc6a9123111862d88460814b30b41a38abf031a43b405291b78df60b9a052c5e9006244bc8db86c108c602928dbc1670eb244bc76986c108c646da8f2c50520c1473e38d86c12659473637f91c3219d408e94d8981041d2d6e1a3902303ce0c745ad4bd1a6b22f4433f51c388ba404a8dbc5e90d3546be21d820ea2570edc5ce43ab877e11541d54e318ea22eda702c25f04d21a84aa541e7a7e2079a6f4c2110c72081a5adc3471c09079e1a38c2d16b60b9c1a382c703ce075c33c89830df6391a5adcb5b225536566ca8e3d05ea37e2660c3d7198135e62098de89ae7107420b8e309ae335e46b98d70a303126c86688e8a2f700bc1ee4b3996c62ce426c8b4ea2bf207c1c7512b804a28da893cacb0ea22b6a66cceb3225532ce75991250f5132c68938cbc995f0bcc6578cd9196632c28aec6a12245394e8ae861b0c3a394a8aecdf50c3237fa8a5c4f521ba3fe2895d1250d3544a60bd80cea24f37d420b8df8a23b3acc31987a8a1e70a3411550e58d2a1a5c03c8cec9e5b19148924e5b84de330a230c4610af138165bd82c70f19330e06c82a51ec6017a65fd125075524d649a8cbe97931d2c3a68bc889fb18dc27e4ab38e962aca660c8e91f09091e12392d8997712fc7964cb9946a1d445164cb7997232ec2078cb6997f330c65f840f198124d649a841d082e381249ac9351c15333601c80370001332e665840f1999260e1078787071d23a64c188e899b310742098da48f1b1e341c74cd39fe6400400046018c02396a4a3c94719a6479466c4e1b8332386ca4c4f7d8d463df272dccdd1cb6105c72850d988964b2a861c875107542c68688b0089ab13545c04b4d978a2e8c1f38b4c99a7473c2078cd2a15f0a1c36450ad97be389e3a88bca9b37366c6ca86d51b1921ae26b886a9a3f197c26b880787623c4a071d21529c60f3c2c486a31c26347c02585971c4e024c05d80e308e2201a6d1d1490e3a15ec85685a31452412c264846b1b4600bc09b50ad86e63bc284bc71d14513ad68a486471d6a1442795c5091e560e6c2bb4b158e1a1c3c58a506383f2517a826c1b90485076e0ed8e48a0930a443a1503183ae430c85b502786262a6a7edc3b511dd3f2635a92cc83b7076c47945f18be2122a781c07700e6099a0edce4103b53a2e7458872974f2c445818b0b0b9a2c720edc74f03b518ae86f874683b73f6c3889179174e3c0c2a9813d0642076c3a58feb16222c5c59685011f92175c1f3884910ee18ac17985369fb71c448bc8ba71e06154c09e874b16222c5c39488af1f930c840eb8b2d0bae3f6a0edc1d70cee1b1c10881db29893c0e5098711027a0b3c3a587bb14b22c444ed87291e064fe25d3cfc9059e45e409e874b174d3f6e280906311413ebe2ea94a69f270f3c4614f738e961eea7b5c1b913113cae284937719693bee1db8f0c9d73)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2c42682c69d09ea17749618ecd195e1b0c775822b2295333e73e89b499971954722813c99832d940408a229517058c545499382b2264a657c9b50f5208ac066919e985b23a45edc43f1f092f66111832c80a31a742ee8050835f06bc4614af195d2112c578437b8e3a03241bd9188975b1d2c5964b5b8d7a26d25abd0fd13e92cfe2e184ef06f21d1259bd35317b12cc605b92a88d2f43348d28696961f130c260874696071aec69a4ad58e962dba542c5e320b529268c39166927324e409c4a05961a2ccc2258b1e93eb1b0c36080ce93572e345e18bcb174a0b9c752495d8b6e442a493c7511739012e0258b3684631c648ca91ef0e8619240b9823092471d345154919a2724032468c36f276d1e6638d850f0b5a309c3a28293296a1b223aac2130dfb11047fc46a98e321a8435e8e33133e1d0c26383710b7119868bb86608d170b1c0ed46618b4627d2315c6712239184e5e3875117b917b63a88bc28b0f0edc524452b8ea22eca286c9ab15ed0f6e3a98aa687570eac561871315a90eae38a871717590e062dc874081c73e4c071434f944e02045b4434d8c5626d21a3cd0516e10c8632a8c0102790bae562911e85cf2e341db8b70813345ac04c40a58d9e434204cc0a5013245e2164d1771d6902661648b3101310b2604c8719014a2d12163c6bd28de267c97782211da50b0e2828fae83af333c6b98cca83ab13bc75641c98a1e470204cd16b0132438404c80a5069e0b9c8bc86fb168904fe2d9813124fd026604c80a50e1207241a6813e839302947208321014a07248bc94a50aa645248ee82c310061c7404c87091dfa42dc39985850aae13bc7c286791ffe4602028c0510c21072604c8321014a075c163857f19fa0b240e481d522f2168c8bb855316ae297485d85170bda29342b894410222110438582e905d61d4c50d8b2b154e2cbc59985d305821ab48a642eb97ba2ecc5ce8a3517ae2b6c5ef85010ba62ab2174cdd515bd0b2616381d705920ba2163c0a522f20c8437e81d7014a155c7c28009058e1d4c5958b2f1632235458942c7973a2f5c1da82c685931e6465742c794122ecc5808fa1173a2b6c5df8ecf02363f2a0ebc0990d46075c38490b720621c0437d86ff058e0b241e283d30cc23be209fc6a719c1026604c9305013251ec05291790e1202641a7912d027e0bac0eb86a885d74ef404c413f827e3a3a0bac6c302e904fe04c8587069e1c24309912d0d420d3c17382eb03aa04fa04cd16b0131082e48c8b3e81333a3c2a6809882af2ea48698b92813744ac5c040998642029404c820b058642ac85b809b02ae368c1a3409b8136155c747409b8132082c161871d23ba42ac0e48efd0e6a0e046db8f39013642dc190852a870342dc79c832111a22c0a1a3c1b916423db45ed8871161e210c7678754841702947d9820a85d302941c08f3905d21bec1638787068e081c1d485b11d3a42ca105c09904160eac0ab80a50ab23e141eb86790b4615ec5a286f90ae2173c9ff88e882af1554284857d02ae230a1d5c1d7216e0bac38086fb0dfe0b2439987350c22341c1cd846b27da0ff2105c099014a3ce4190820a813302648ee89230d1642ac68883db1dfa1cd46de855923ba1a2c77e87350e6642ac0e4871d05863ce40528709075608041c092ab0a1a4c0c7c6843f01ce34ba1d5c1c923ba1c741618b5106060eac616837b0e7e01e482549239d1e3ce404c871d1b6e34441ed91dd01360c842ab852b87ae3e1433c80091232249c6ba8dc90286355a1edcefd0e6a477438e82c30a5615541ed92788a570b0c2aa852a83cf1bdc34a40999d1e248c37e8f39014a0264542857b14ba168c2ab82e9168a19e40e486f903ce15c42328f651981026649186fd1e720c842ab8f8512320f5c33c8009013235d46ab8927028637240be813a924f28144f989ed11aa2802491c6fd1e72029438481d7210e177434e8b5b216e248c2ac46fd8aa63a3a295cf390e120ba417381c903aa1ccc39a892713ee381c1edc6fd0bd20f6c29549278df21bdc295940921ba23b634c86930d86447a468c9b311a2249c476895d1a2e25fa105cf0b0ea6082a80ac3f507363fe26dec1d51b7a0f7c01583aa9fb7405481487469edb48641db8b0e97b717e488b85d317b51e1e0fe878720913c2e50d89dd154e2c3458c8adf163e4754599420b97be2e0456d8bb3146a28245df91d51601026691f8fc50132026c10580b9003a07f277cc033017e52fc8c44ed38b520df25a2c5c516893a367468f0b0e8527de1158ed313ed04fe953813e9ceb161c8bc46878d0e39d2775c01f003a1b0c360822b08d21a626dbc13b02de5522315c7350c5615ca5ecca350ea6286a190cf3906411e662ab867888c7118c36086928b5f1e642d74b7b8e9e1972198c74b1b6e42843a78ba686430cc45ec8b7b06412f6619881d721562f62688c1d721552f6619880a503b643f45ad8bd9078a0f4c86790b696b309b45ac4ca79a8234a46889225194d3a6e72286551d353ae61098db69d37480c45787f51b6f1d2c3a78e49164e2c744ed82c11dd501467b6805092471c0437d892307362974234942301960ea25ecc33103ae02940ed8b5b21fa36dc5ec82e89b971ce49f786929b6f02940ed833103ae421c5ad92c31a7e177434e820727163a6a676c4c9209530b6872807719da) (ReplayFast.packedGroup 6 0x64405182890e9a29763318013027a19545708a7b14562b2438c85e70d7a06fc388830f057648f40f08743242e1f72144c74d051118a64fa85af8b6211942d74289813206446be82890e3223440b3862903f249041b58207056a2972314cd9d07971d2c57a8189065a3d82144c19115aa35f40c880991b062abc1e58e4f0d5606fc040874b178a06242e990d5051221a414a88750c52081a6c1cd831b3b06fc1e54d838e962f14564832d238d35f604c8d7583224ae26b9c2af1afa063404a4d6d855e08426b1c66717e119866cf94610bce19841b38e169a5f1af479d4a67831229ac81f8a669a3342d48d44d1386ce367a688c2b5055a530c0674d09979242b21f9c50907e5341e2be8f2a84c7007413144638bd2118a682c5e923851e06036878099cf133c72a4bcf8e322f3a12dc5dd04b50c96192922c99c306fc86b48d58cca235258acb151a31098e0148262999f03f484a4bd98402360a5d3c5e31a112dde1668d9c8d0f38cc8c6872b0d0d2dbe1a494c71cd12d762d491329273089467d88d6917f06fc8e34469844a22fc0db801b003e230c23486ff1272428a234c05d1f3211a2155c2251b0a52b48ed84c905552d161d98f8495db52245764b1580ea01e42ba40a3814626a40284b0b8e9634424d4c67329cd25761a886a50e0a44b247ed0dd266522961bc82b383ea0c02028c051114907ee0fd872880a3061415991790aa60142185c2cb06e60c2a45dc3d5078e42fc95840518566028c04c895d00a22d1438688bb0e9645e447983ff0e9e2c9c6d18a5916162cb458e82bd0bae046c9a88b9f111e4bd2028c2b326a202641598b45014601443528b1509ea0eb42ee82ed19961d2c8bc83ff0e9e2c9c8a48b1714b22cb415e8ecf01fa34c4420883b1036211c8438d6d1d9a3fac09b83e71ce626a42138d6301b623f25a2c2b31c812c560db84f494e71404821495d85660264665870e80a30acc8bc855700a11c3e3a583ff0e9e2c441108a5880a3014415980a322f2368c3a593531fd623cc1ff874f174e2c445858b1d10820ec4040844b21811c36387870d162a0c4c539405180a22296159917880a3421c02846eb81fa1baa028c2b301320144452869d0e0a0d4c9458d04914b0dcc051405181462d1405184f51d9a1c14165871d21123bc402842b38566028c4ae836d0e3a393c14388a5286d29768a280ce92bb0acc0518e4f248222f4103458f8b5a462a159c0a30b1e13d41e390fd07aa42fc1b682b28b1f028c87e914312ba028c5ae90870b1e41ec52e4b5da10e2574051869d09ea17744c485591ada143c2d69364969b0d2c8df495d8aa61a743828ed509ea25741578349148a09a24aec69d0e0a13d405190871d9a25741b68b459de234124aed197245a05fca284923879a0f045ae40a38146257449181db0d4a1c1476081552245248e491917901462574352870522ba0554760495d92ba028c0c181da92bb2574491917892bb43f434e80a30e0a0d2c8df87370b16421c6828367030e05dc0a889f525aa1f42491c18501451706321895c8a2f1d2c49143cb8e9628aa168c74b14cd088607e918f21ce1ca2098c5ad25a1040607e932b27f1028e09880a30fd6003c1578e4a8147028c04c8ccb020208763a58a6516aa0c3c90188af155e3c0418793f91b2104060c881308147154c3a580a30e9a2dba051c5530132332c051832d2405028e2a98aaf115a02643a58553043a04042be80a3044217043a68bc916aa0cb453d8a2b178a2d3404085d724964a146dd8e2f1a8904064578829115a02643a68bc916aa29ec5158bb5089648e41d68d390a922f14a648d0a814714242be91550bb619cc38c8d39014649e41e383d5065e03d4168810107dd08861e588c2843b04c404c87050bba13d484382210a2e08749618ecd168a1c6c2d681c9251e0b525a2c1310b1e297634e8705232e34122e0c57d1a25145e2a68221843a421c51b8130843b0884098869d28a63914339838d043a26d21c6c17b031a2d5a110c131210e1a7427a87050442341476691970b1e51a42e081392415088627a87050d3a08848f0432d8e9a1d2c5aa830f14f5088609884f51c8a19cc80a821d9cfa0e34103413183b61a742ee84f502620f244c48d6d078a2ddc70a90fd01321c1428b8f730ebe087438d8e7919ce0cb45ec8221006616dc2a1475f86860894196451788be0bfc01382230066145c835909d01ea1d7a10ec1db09ea04c41e483cf0ab208740ed869d02621c14670421d8262076c2ee84f5079e2ddc1e4825b0d3a26244f08ccb0e5222bc3fa821d056209244da834d82fa2d5a198cf5d1fe5087675c825e8263076c27a8b77036e4f1c09841b7917e013410e41318262076c27a81b7136a1b045bb8ff92192097c87e915702fa45e20dbc1db09ea04c476692c3036e45e434e8705251615ec2d18b450df2341c346834c836f2ddc0ed84f5202a08940ed8b77278e076c27a90150262084c198413183b6391433981db16ee333c8bc85090bba37ac34e8e4509ea43f4382928b14ba168c5268ca5069a11946ef8a4504be080c8ab8131036d333e04c8f7316ee076c2ee8deb117e13d41e383f504263a6a5bbc1db16ee333a68bc4c31e31333e6679178970b10ec2ac4b3d972a2e141f38b3c999f076c0be818f0b8a3f6c5ab8ccf040d34463a78b171d9e)) (q (ReplayFast.packedGroup 6 0x1d3495c8d91155e2ed48178a2a8e430b342c786670a2e0b340fa8721067e39a2390c74d0e964ae46c88d0b155e28ac57a86eb837e2b8a333c1f50a92145c16686670d534904754918a8ccf17bc38e816706da3f741448cfd0591145e0c182cd9c82145a0f8c2cd03e24d9a28bc09922f2494433382cf03ea004c28b46678e960b3c906464d8d561ffa28bc3b51b164d4c585910f23b10f463548a7a83eb02640fa430580ee01cc13242c9821e0f4418241f5a0f645e40c2917903ea17bc28b82c90d4e16142a9866685930b3c164451783ea1c840fc8b5107ee145c83141f5a2f215348bc818529b23ecc8bc86eb0b0a1a9c32680130e3a45247c2872503ea144427785a70e8244942648ead0422136c81d4725a2f21bac0c78a3d0bde3ecc7c282cf0c9a06e43928727075a2534438884316151c9e2c286a723011c968a4871d167d1c4653a8313162d1bae8bc855300261d3c4778f9a83eb07d466246a986262c8a326c64d0306284c3264661806e4fda326d07b0c9a17bc167866122f20b2435385850ccf3ad422ec01900560f749d142c9851206e400982c90e961d3c80943c38786241c22e8cbe8cc317bc32686788cbb16149d08cd7019d196618989db162e3cbc588464da0f63eca2f3c0771c51145ea6c8dd888d3155c1e59178839f1a7c2c68345246e073a1fec581271a2c521e5c18300c50ee60d683fc875f0d2c1b39343252e4a3c89087428613132c266874685f70bec6bf81631b890bee0ad815f1b2d0b462d886c523290aae1558f94839f117c9ae406380c6073c04c82d1061e362a168ce49039f02640e742c386920abc986846884631a7c4fa8a70839f064419680638132018c0ed85ef0462198c32c874f1b1645e459682c7039e06fc9a942318462018c16191790aa61d3c3a5822116210b0e03183fe8463362c031c2c3027a199c32a80631f0a155c92b86bd0bc60bfc35e85e304610b0e04c806305a21c1c2c491e905f60b0c184874b0e9a2d549aa8a2a86134ae417dc55305a306441848d748587018c16886a705861c1c2c48ec085870b0c0c8830885870b0c95c42d185a20bec1d78bc900c61624383869f232e145c0df874d07950ebe95c82fb8aa60b4616882fb06132abc1108d9085f70b4495c42f9867e16147dd86ef0dea1f4494b928f0326331a168c2c305a21d2c510822113750b4635a88af24050b0e3a5920314d622bc8bf925082070abc1a48261063a392a031c5ef0132040c03181898e9a2b52081c0631f36040c09e865500c619845ba410380c63e6c081806303120b0c14481b915660aec3a58dad16f90626081806303120b0c14481b90e96279435e87191b3e28a41aa836716d63d3c57341898206018c0c482c3861e2aca0c4c28903722acc15d86310e962de2081c2d100c71d3c031872700c6198c14481b9020606240e7c13d0caa2a9432e92490bce073c6cf41898206018c32c8663027a195414481b903121d345aa8bc514ba49242f393fb039f1f740f083550fd1062603182c302061964331813d0caa0a240dc866115a649243f288432436358c5c1410380c6198c52c80630cc604f432a8a890cc22992031c0631ee6018c16181cf22f20a240dc874b03b639240c482bb249218c43ef87e3165a21bc3e782c71b3e34bc2fd8a1906aa2c5c1dc83af246a0be417d81030611073e54a806380c60644196406385860a2403181cf03721c445aa41cf8aa6073a1cecfed0bc9073e14481b90e960e740e7864d04422ae2326c2bb249236b43f1886f0bf60edc5a28b990cea19820e7cb9515a63a2c0e7439d8e9618c486a82bb10e221cc55c88430fce0edc3754063a5721d2c5338bf1051206e41d988b300c50b0e161866313b62abc09e86550cc227f2161c2c30c9a1aa4187855307391aa6161828903721aa4388c2bb0e2222d416e46a98e962742326c2890372193418789cb073a0edc2a685fb139a0c7c438464d851206e4392864d0d52271a392c39d0e221d3481f89e88c9b1934354d2490e961f8c43785fb076e27aa326c9cb076e19342fd89c510e24d2c42191f1139911a68e78a56863f210c8f842c38e962702144c289014647e41448f9b08d2154c3a780990d520b0c144874b0e4a15344eb922b05922c9c58e83ff26a22c5c52c831f205e23cc50c86a10fd9275e04c82c300260a24477c74b26a22cb41db85d311de275c7924a3da2921c744fa87412336169c934498f876e148a3f6c71d0d7a3da40fc867515091aa614482cf01460a2416180131d291a2e2ad8e96858f33a416342c3858611a61449178858702641448f7305850c46188830f204d0c46528831114790b0e1448f9b0586185404c828903b619ec3a78e490e96263c52c87111b3e465438c8d2f14520d542c88b17163a141423486550bce51840f083e3153e1fb4299446985121d2c3a7809914b23924388903f26a211a47e4935288d30a240ed84690d150b0e1448f9b0512028c5bd828905861d3c5d642c381320a242e9874f1c920ffc3a58a5905861aa42a893508d534fe48b881e885873e144598f068513028c0c891ed05120b0c32a8d6c85871d340c88ad505122b246be88d1055e41ec0c8831d031a4fec35c8f8506e2346454783b30d8a190c8ca8abd0b621aa43a58bc91a160b0c5da4ac9851241ec15783490f1a00746b942898132) (q (ReplayFast.packedGroup 6 0x4c22477c6a31da12386759943326b6126a464c1bf1191237e89d84029193026452348bb817202dc1be48b58c664492458c0d51e6d1f7e254847511551e16402892c8eb31e444058531096e25146b5401b803645ea31fc04505da32ac6b28d69127a3582028c63f00a11c8e1e794488e2348540284653913a194a386c4cf0f091966016801b03bd17fe6fa84b71bf516964788914817b1d644d94045817a3f8c02240bd9dc2064402280bd21fa169205ec045017a26144d145a5818202fca674045813201122c6c7050b1908ce35285dd212617fc11943d58d4a17840e6861087a30f5473f43658b4a298a022c0450a9a1f7a0a2c72316a101160a287df032201143a58710808b01141e881d3001e1f7c0c8814501464854458870d0e964834280830b030a1d3c1b28b2c89db1c74352800f03a61c1430886ff09d90d966c588f3164e0d9432c48b1916a1f7a0a2c7df0aae01143ef83d1001e05145d98a8d17ba1c4c2a98b9d0a0222d45ef85d706162c04821883b0a4206146e9480384264ada276c18f0b0a452439b81851006033c27788a320da41cc2d384ed0e8105163ef8045032222c41e8800f030a1d4c0a28a5a916b063c51e48b18aa61f7e3ef9178914b1c7438285fd11751f7e3ef804487a302f41e8819106270c4c2d0d1f928e90c4e1898bd689d7164c2af43d1808a02f43ef8b20808b01140c283d109d601142d0855326a20a2491f8d8b26a60ffc57c8f9a8b4322941e885a1008922961e884eb017a47e2275c4eb0a9a0112373c82d0ece120c11e86de8c4b2c1450d916313ba229458644eb808a13ac31292872292063c8f946258c4a2a341e88c4e8c4b189402284eb07a2155c3738b63030a2ecc5ce8501146a28246e985a1170222961d88dce8dcf01140c286e68d531d4c35447998ea62c4a373c62507a20512354cb05161a0f9c68f45a18e3a2d244588352828b0bb47f5875316262cbc58c916313ba14041f387130a4220ec42288470f5a14dc2d0814487e719dc1f946258aa60112275c0bd07a23f7a1f9d0f507e50fde7e2923f04210fce275892f07921b9a1e8c19100890f3634e8ed486cb175c7e341f18d46177427a845f11d90116022854f22f20f341fb804586ca07c40229134879b02f48f681f086cb1d340f8c365008a2d3c2a7836514fa01145a780bd17862e942aa83cd171a2f2c28081f1178e0c2c1e887130bae290457b41f18e3a07c483143d197962f345168bc706160da457b436587a20d948bc43cd8cee1c1438e8cc9210e177434e83cd0792072c5bb8fa70e06405494689f687a30f441f9917907ef19dc382871d1cd2393c1b692410e6607b43548b7724e6006c9b08fa70bba22f21f9c04525650f4605e932e83e30fdc0fc8b51262901163cc81f107e60f443cc81f100260fcc05e8bc114f60dac5e28e4f2316450c1b286ab0b2227e45d1804507ce2e2c312883b1e5d0c4e540831316511e663a681f187e62a3445a83f3081a02f45eb88df11c2143c2d69365114a07c44649083045643347fc879891c30fcc46f8bb322f22e748c5914306d616446e98ee317b9237e2a483f3017a2f5c0229178916b45e41b286a88b2f485405140458d521c740b3914300890fce3a588b483b30f3c2c49215258207642cb404587e63e4c02248b58ea229f445a9178919319cc4d481f903b2377245ac365017a2f0c5d288b5171a14048c5914306d616444fd8bc71dfe03f48ac48b58d521c74727836d02ce49048a183f3116722f418045b983f21fb435e835d0e56465426585b887e714242be85dd24f20fcc6c090be8b1b16347db4871940e03f45cd47ff822240423f7ca2301fa26f23f4c6bd20051f7e1a48e68858b0b1427947c3823629e2393c11b1d891c9635087250f2a06e4134826100f6084c0a5908b1fed1c963ee87e50fae1eac7fb814b042601ec7bf47218176116468b81b48dd7488c47045a1862e3c9c79044578b42115c82544e78d3e02ec22c84e71e311a1e2e990548b7307e438e8f690fda0d7435e86750d423acc695868685930ecc4858f06817b16e40c880bd059226e416480bd1b5d16e67f182c98b7206442dc855705911b1e3a98bdc8c9b06fc83044d5951a195c54342c98d8e16e416480bd0e3a3e142a6933d0c9a0ed45d984d517b91b1e75a85b88ccf0f5c474464d8ea62cbc46a8b188b7345e4164809906d641ec38e818302ce0d9405e8d910c26174c2dc86570ea229f451689fb1c062bda2dcca8d17664d245048ae31601145e2e987c286d707e41b58e4f031a47ca26ac3e70e263b3c77288410b2221ec3268740864b3acc52784a285ef37946f38417196d0b262a9917920f645e416482f722f24b6c022c7070e3a39a4727836d2482462c19283650e6a22f4181804512c60dac48e85770b710bde8bc82f705930db438e8ce305910bde2aa9179017a0bb41bf83170fde1e442f784f3059a393c1b68f850d7a0bdc33c8d7b1cc62d9c6d343c38a160f0a166c6c7179a13545b141f585960dcc84240bd817a064416640bd817a145c0fa8099059a17bc00c802903be0304059807900e600ac0c182890cce153c1ee8b5e8ccf01d4916874d11be23e448b88c912da1bac4b040bd8a2e0b342a49155018202f42dc918a8a2f026416681910a2d0d961b2836d2482516c99145178cce145c39081f50e96) (ReplayFast.packedGroup 6 0x12b409d8173106a1dbc0f78def01c2051469441ef827633e465e41e1a91637ca0b9c13b01ce37e406884df08ee11d46948df301c237bc1398172832b06540e1c0df1a51068609d80e71bf2034426f84731d2e04ec0738df9189a138ca7c8dff1bfa18cc4b981c927fd06560738df91bf612b409d80d1017601ac6c3805502c6219c3c4883310be137c239847b08ee37cc6fb8e97030f156c2ce852d20d105cea7c8dff021637f20b7ccbd006e039c6fc84ad14aa04ee0738df9027637f42108cbc827705bc07380bb02e618cc09d417382de02ec0c381731be6407c31b874082e7039c0b98df8830f039c6fc816f123637cc0b9c41d197905be0738cb0828b1c7c65e413b997a37e4658841d203e37ca05acc1d0e6d02a635391e9229e061c0bb86f113ea0bfa047c1ef0f0d022e0e9808b2892003c45480a91cf24d6c38286a5011e0eb4a2e85d10e4639144ed8099016a332c0ed804503f63944457883d0e963e1459e813b13e20f9c501413b9d9e1f1c53a40b59cf24d6c1a183ad046a184c75b8251027602d41d6879907ce197c280851f1e262104269881b10f6109c4898249284904ee7588b9d151a2ecc15e92fa81531a940e9808b28921c145a49179011f0d2415781948117074c00786a501521bdc2f0808b069253741578f03011e051484982190f19022e007813b0c2602a42fe85df0bc2177437b88a903a61a9411a8705242a05bc8bc82e90b0a2b7454e8eb702e61d0c3a08a2906aa022c2c881e10ea62c4c5538e21163d05ce09d870522f22b7475b800f03a648542a6816f05d202a42ee85e10dee403437f85d1046a05cc3a291890b22168c148926106060eac0f08753154e3ba458f41738bfa177400782930d92032c26484c320da05ca045c473046a0114045820304ae275a0b9c5e10dee074c3528f0304663ed41018b51220105be1a181c2828b17842ee87eb26f64fea09dc13b1cf202a42ee86f70dfe003c0a2929723120d9c1b981da828b1a940e9813b1cf23c0c05485e10bba1bdc119900d0fd63ed40ed8203028904ee0e99215115202a42fe85dd0d4a15642c28191274613b40ed408b86f60dcc1bc808b26f624247da86c90992130c836408b8bce05cc1b9837926f6097c7da808b1382033c263906c8153074c05481a101161c14352816f032a42a409d8e790bce2e142e2817d040e033c148828f0e8d096e3a98bb2816b0c4405a425186923faa05acb8715de02d453b41e19d623e845ce8bbf1c422b6a0d0c00f03a605bc12f81a11c95075685289330e8506860d081d302de097c05487050d4a06541a185e7031e081c51e8d368343074c0b780a90e0a1a940ca834922f104ee38286a503a602a40b7819506861cd409d81a117b2081a0d0c4591f621ea209dc1d30152124c24687050d4a05bc0ca8251215222a412d80cb001e39e49ad834306921cd41e283ad1c2a19544ed8099170a115c0ea86ab040e078409d80450cd23e1451d8311144a076c1d580ff2186122a09dc4cf0686032c09d80cd0692179c04c82fb034234041be873b11821c0c07584ff0c7e09a4901874f115e20f428f949e84d3458c3a98222849321c442e42239ba62a320d0c343069250dc38e81db04460d5c7d081a10ea6458a111ce3919a238f46c78e191b7e38fc71280db16b107562d384d0832b1cdc24b826882df0abc8bc816f0d4a1c142c28add04ae12842e181d5032a1d1a0eac16b03aa0abc7f1915683ab06540b78203055e074c05483c521523854454800f0d4a1c146808f4b0196030415482af06fa38bc0ea908f091e13442da8b84832b05bc15882a9055e276c352870509121cec39f82230182032c0ea8194844722a40e980a9078a261c0b782a92152385400786c921fa3fe41248223169200cc2a18b848913074c054816f05620aa4854800f0d4a1c142448b57215e50dc060871b170a07562c2873704ae0752244c16f05520abc00780cb0d923fe412481c3969245e20b7c2b103a602a485486a50e0a01e424487371cf209240b7869513ea05f45c2416f801e05bc26490ae82df1c140e980a90912228c1e289e500f20aa4157816f0e8e070c26385b322ad05be37c873d1212032c0b78ebe93cb01e4154800f23121d04263817322ad276e3828e9093af275c66f83311a99275e66a83311a8a188c694475595b21f7477687d720ea1d5484046c78a0603f476546138c261b1c59749d19b0a33ec69a43cd8e0a0f32309c1910c251bf610986fd0ac927367b1905c9397181c1eb49c7808a28ea4e2c9d301fa2aea188c045062229dc561830d163115be2b793ee9383130492e44d589aa2a0a275c50509d50f9602280f917ad0bbea3582ef07c926f636684e093772b6c1e58ace93533e8c10349a3871a393a460c033217e23024abc33f0596534c734475f9a8e17943038e5708ee352a2c6c00f0fd60abc0e98e4a836f0d2c2c641b183623d62013c6a50bba255c11284f50ebe009c0db498596821d2c5a1496d808a2aac1878b428dc7085c3718f5892c3176c3398d2d0145251620b893d999a018248bcd0f05e20bd4694491580b201c42588f429217185470d42e59be2334471c8d4105ca390a47cc0450cd1069e0d3809903bd0aae1a18367055624e20f8c1cf08be41440f848f3a1461bfc02e48f18baa3a0c3c1885310aa21b441685f50d9a)))) (q (q (ReplayFast.packedGroup 6 0x35ac6c3408381ae01ec00881451bea25143ba883909560e6c03c85c503421aec041414d88e600440a28df5073601e40218f85029a10ec6fd874d1bfa4b840b689f506ba394c30941fb9bf237cc4988cbc8107156c0418db0829b1d646c34145885a3aca094c3991a061562077cd670a5a2adc6c340eb80f2010c246913d20ce0134075842d219a519474b91e70d420ff4113812881d725dc6fa804d091a010c89e839b0a5a103421b843b0a8e32f46fc83df01b64c7c09b8005106a03ac0fd4011873614b4077840d085a10dc6fa8cbd1bf2036c38f84ab002103be2968d67029a03bca328dfb1b0e058c9bf8ebd0ee205120a6c14d1bf212f410cc4851ec9053665e80d7029a37d42558d67007e0e6c296806100231dac3ba880b10720fac00881fb83f6361a10acf09195d07ee68a8ebd095601e46b3804312e252346b58db11be237ec0d6856f1d5e0a142398dff1f3a37ba0a6c4d3196103be20694651bf603bc20684c51d66010c0fd8e970ab605344ac8df8829b14b46b38043095a361c54584dd027634a40a6906683f71034759852d098a12142468df91a52035c2568d87027701ac6b3804301da058c407826b1b5103be65e80ef081a3acc2968d67007236c40fd8473090a12346fc8d2901ae361c0a1813b010907ee1cd8eb300863a5c2cf8cb5147e0f641eb8df9009e028c16640ef881a5192041cd67028603bc3b5876d0f3a1de4041812283df359c6d88143197a010c6f989311bf212f40afc5cf09f1020e6b381430086057c0ae8dfb1be2131c85a89530105070e2ae919c821b04341cc842d26b6191c201410d8b7637e46f98cbd036637dc7598435021a12b42e28dfa821b37f46fc8cbd29161dd441c85bb083a22aca7c847308f637bc0868d288367522c7b887de8343131c9f791a108e634a406b84de810737b40418dee8243056c3c8879d10ce3c84090826b06b60bb418d837d1be1061e38f80d3202d05ce0328cbc82cb133c067413ba0be25c209bcf9f19790436025820c81eb0dfc65e80db00da313407a93d7206637c46f782712a7d03d6026804304ba12646e6913d21b6094c6f794051bd9037e13b954c816f254c10740ab81ae1df404240a1895e12b46ff90e91bf5010e0558dfb014202ec05b80b920de03946948def1ace03d43d08043046a08e40f78ded1b62057c0d9822b028603bc7f0404381ea1dec05b80b9017641bc6948cbd006e037c0738df901a2010c80480871be637dc239919e81eb02dc05c80bb20de34a40d08cbc81bf156c0b980f51b62037c0868d2881eb070c0508173028203d405b8137066637b4037832f1be209dc0558dfb02ca32f40738df9015637ec256813b006e54fa0b9c13b01be34a465e81731b0e061c35f81fb1b61061e0c387a083f703946f78cbd027607bc44f4173815608646fd40ab82e602ec05c80b720de34a465e80e71bf202ac6d88931021b050c6b340ab816e02e405d906f1a52039c6fc847b016642cc6f78cbd015607bc44a8777100a171459886bb0ab604320f7c0a10dfe1bec38080b9189a08d411c81ee821b24b46fb40ab8a5a02ac6f980e71bf232f429d8df5007a0432055c0e71bf202ac255891b1be907be10a8dec815714b405080e71bf202ac29d8df51b0e32f468a8ebd12e236c40c0832e815737c405980bb017242cc6f7827101be34a465e803700d604ec0688d8702c2226a050c0df1a5202846fa8cbd0156039c6fc84ab0276034438f91cb0ee902ae05580df1a52039c6fc847b02e737cc05980bb017242cc09d91af1f09028605580bb189a05cc0508d2901c2083a050c0a103dd065625789bc814302ac48d8df301ce37e423d8c4d017605cc6fe853b0db632f40fd85c51d5202842578df71bfe4ffc2b5864082e714ec21a84fd21c502ae0738df9017602dc05c8c4d1bf612b4055906f01ca32f46948def02e637d40ca81fb086a08cc45a84091a5618ba119c4350a7a14e445c41fb8276039c6fc80d11bfa1c7c36d90fe832b02ac0b98df5016e02e405d80e71bf241bc6948c4d08e611dc23d8df71be6479c8348f491f2d05ce05b80b90176039c6fc8dfb20de34a465e803701ca37bc09d81951bee08cc26c81fb1bfe09cc9fb8df908f637cc6f78235047a08e46e68ded009e05ca119c1951bee02dc05c80bb01ce37e48378d29197a03946f784ad046608d411e82391b9a37b44aa907f1bfe19ec13986d5116e3fa441b4233816e02e405d906f1a5232f409d8ce4832b039c6fc80e51bde02dc05c80bb20de34a465e84ad02760e5c23b819520121dec3bb8f41100a08bc2c9844c832b039c6fc8477027602e411a823d047237346f6907f0cf6113c0b7c187104502ae6fd80ab1bea037c694819502de37da0caccbd006e06540738df9095a04ec68d81fb81ca37bc65e80e71bf212b409d81fb1bda01640c388b10433058c6c341fb88e611ec7c7839b1be506566ff819503df03946f741e18ab6467a0d0c13b030d06560738df90276138c0f7883482e73f540d340ab81ce37e46fd84ad032a05cc6fb83a1015634a40708cbd1bde09cc13681a11bfe37b441a8f8f0ede12340f041ef8ede0512055cdfb032a02ac65e41878ede1c7a055c1731bee02ac0738df9095a04ec06880bb03de1dac3ba885b1072137c239847b1d2e061c6f941ef82761c7a0b9c0e71bf2) (ReplayFast.packedGroup 6 0x3ae0e9802681bf4ae40c88d8a80bb1c148e440338bba01740e681dd22ea119c01940c9875a0c82011c1f1004502de02283cb0f7502b602287ba8143176c34e8b5b200651640619429223e10bc29f8d2a813f27cc1f389e2812b140c2f8408587d2176431340838062007c0ef406794fe135202ac0d921d600ec3e2404d99aa337a021c5a314520a4c3a2403f857a147201ccb3b1f9900567068e710c4639b2008ce0f0c3a39ba002c015081a359c65e8039002200146fb8071008610c421a842d1bf237f46f980db291606cc23a8341072a0ef43b587750be6201441c8dcd19ea24b47c581950cf6156c6f78dff048e3b24266800d1bf637c42ca80de802b32f40088043002a37cc01f841d1bf212fc7bb403f809a37ec01f8d67197a00e40778ebd0ee205ca026c03f0a76004201fc04d1bf200fc0a6404d802a37cc65e841d1f0900fe00a8df3197a00440028df7097e132c6fc8dfb083a522c0d989850ed6164c3c2401580220e6400a852d08064a049ad80110996465200acd67197a00e4008803f1bf2036c00a891b1bf63dbc0774015802a04a40084015807e004400a804d02163cea026c10d002100fe0088043097e13dc2398d87189a010c008804d1a5212fc0028df7002a042c6ff84b5007e01546fd403f997a034c6b3803902c604ec9bf8db10f26050ca484015997a00440028df71ace010c62680151bf212fca0d8d87009a34a4069803f1bf612cc0b180ef02761e4c6d8879f03850136249804d00cd00566c38cbd1bfa10846b3803901b601843b587910ede134c1a0801100864dfc4b881631b6237ec26580851b5100466c38df5000a37dc6b38cbd0072004400a809f045d00560088d67197a00e40418d8701da00146fb8df5072e12c402c8071081a32c420c8dfd03c637fc02a8dfb02c635ac00a87930f36065c4108815089e0fc433d8db30d62203c06c80d31bde34a4125929a8023004465e80831b0e37d429685311bf602542068fc1196102562e2816d1ace00e40028df71bea0e5c25880951bf2036c030876b0eea202c4028839283233dc22780ad09c102566fa80051bee3aac04a855b092633dc0b78d288023359c65e80390106361c07680051bee37d42588df31b6a00440508dfb0a5a171405b8df91d56156c67b88230ede019205bc16d000a37dc258948b01b61dac3ba9059100a20e467a892d134e02b6356855b25e637fa04ac5c50086130427c40839ace361c07680051bee37d4258804308e6020c6fc80951be636d40088dfb0982171c27c40a1808e401404fc811102a3af43ba809f26fd02566c380831bf211cc21b9034810711cc0028df7008611dc23a8d291be60134522913d092205040aa8db10106036c65e408382b6359c0768df5000a37dc04187931e621e7c48a812304d615746fd816d20de133c6ff827304f237bc1258dec8107056c2698d6701da00146fb8df5096201640388d6b1bf605b465e8cb10072018407a81210ed5019e25f80671fde0254469912c80cf125407b90ca80ab010c74f403f8996170c7b34005808600fc6948005097a121c0af4005800a37cc03c80431bf2015465e805301b6522c3b5879d00ce020c6fa84c507423acc21a8dfd1b0e028406781ad1b5205640b58dfb1b6244fc6f884ad1ebe09fc13b835b1bfe1a3c092855b08e1028603c8df900aa020c6fa84c527fe3acc21a8dfd1b0e18540028df3197a522c3b9887f0fb61dbc20e80db00a609ac0508def0db653b2050c0c900860284142877f1be254e46f64085819237e465e80db00a6010c05b8df102c2083c050877f2a1a37b2041cd870956015403380051be632f4a45876b0f221dbc06d8053008635ac6fd85c50d7606b46d8826b00da056c7a140678106359a02ac0051be601543b5948b1979015629680051be6202c3c88cf31bea14ec0778dfa807f0154296807b00d600146f98d67008632f4069803f028636c403384c5074214ec6d48dfb1b0e09ac07780ed02c63af4407877109761ef46ff88f51bf9019e65e852d000a37cc6b38df51b6a24f43b5880b0f224014056937f1b0d00fe65e80d31ace00146f98047008600fc25e85cf00ce36d40c3847309f1019e01f80551ace00146f98047153214ec2398dfb010a417c0774055800a01542068eb31b6901560028d6700aa36c40a18cbd1be6011c0c3847303dd01560358d671b0e03b40338dfb02c60154799826b2a1637d42ff8531101e034c65e40559b0e019c6fd81631ace03b402a806b000a37cc02380431bf2035c07584ad1bea13147598da9081a09ac791817281d7103c25580119ad614c43cd8815200900166b380051a5200440a28df501d637e401f80d7028636c465e8cb1127a1dac6c3875900ce37ea075c4bd086e0862002c39b091a01340fd80050aaa0f7a002c1fb08760134021848d012a44f498f800501d646842c081a081d707ec21d840d086e37e407581451bea32f406d8137112212ac6fe804d0086123404a84c709924e346ff8e5308de1b3433d86b28343010c246913d009a02541cd81a108d507ee0268043091a025489e839b07b2212c4b241a186a231349b1414d8b9e427a01fcd67007e020e0768d86807f37e406b8d67007e32f40418df71f524412041ccbd03f637e406b8d67007e01ec00881451bea32c44a281870ed61e440a680831bf6)) (q (ReplayFast.packedGroup 6 0x73c901809911f600940098ccb121a06e40e9806b11cd073e0128099008a051c0e7830f03dd073e0a3890c80d70094035806f04863ee491e4155804a00340a3874d131901c605488af0fea051c03880251336055448f894f039b02640f74071813207344578885107a3c043e587a505a60094036806b11f6243417d88e700e248f44d681b912c213d40518711075a259c245908d12f2073c46542fb804a01b4035923d0372028c4ed9215119642344b342d3934626b40388b6f11cd01c6012807100d601bc34282430bae06e44b089a4839b247c04c88af0fea253c72c41478e960092054c0250e9624da012c025127e1d4c4db409da1460894169833906ee05ca012c19100da01c403580a912fa00944b5907510b21eb404c8901211a060c4674025815225f4036807100d60094480809d0b16233c0a3884f0f46141477687d712ea158c4a7871b0b224a3c49240a980da01ac04c899512020734492894f0ff21fec3e7882d0f5602a4467908d013a25ac46182fb0e0e15f476088ea85f70eb4038806b00de231c4d09239079e256a054c09912020734492894f0ff2222441687cf00d601bc2c082fb1342231c83e88eb136202a44ad8e3b136d0bee1a580990e0a0bea0e6c099067e0d9c2b6813112ea0ca44678e01213607343a14329920201b4035809d28a625ac07e8ef521190bee04e91be830f02643a6818685ef1d3404c818f030e06fc8bc83cb00261ad44578013008a1ca437286e122e50bbe2bf91e884f309e40c742e98f86292a164c3cb23d90b0617b8cb7083a35e2154c04505da38746e18f571c79095e16e818e81ab03543a1416d84ae1c6c88580390d8616da0b2c16d02c90a1693d82e084ff101c204803119b109ee13d816105ea0d8c67f42799eb2403a13bcb39171e2e5a135c6630c2509a61db92fa84c7184c02283cb11f1097650883cb1429095e05d80c10d8200e2129c031120e4a6a128c26d03364422124c045137d009e87e8026810b1c4c04240d781ae4412123c58509cd08ce32d82c8831306241a3422b964e0ba2113c04514710866022913080a3258402841fb93c20eaa0f8c02d04c507be06f8a8c83db011451241dd8bde25320ebc6f71b9507360c58ce681f3011407c41c381fa140c08d91bb22a6429a0d0c1d30116028a0cac0450651063e95c8a7c824b04940f640a18d7a1c6475180a0830f01141e5832881ab0dcc1659291209e493a023c1bf0baa0af410b8f5520724c943f187dd008e1f3c44487d7118e434434086851fee03540a1847904fe12d40ae87b482d306b43cb870c82a725bca274033a2c2460c9c340278066009a0a7cf61164d00362d1800d07de191c7ba9177240d039621e867880b70d3c4f9404397fa00be64a8413191d00360068ef1212e168c902914922ee15ec0c28ced240d006e3a7933e801b00bc006818f0b4606443a387450df229340b4917713ea076c2bd857100b6406c22086ab0aae3e14004867905de184c56b8adb1586244c8488bd0801b063c017800d00360a4c2ab8460803705ac017804306ea3cec51486f9149a15ec2d1857127fe00bc2a9818527be173c2ab8f850cf2006c47440439e7615ec2d18a290df215c49ff819122a2197479a8e011ea2010a006c19122ee168c2bd80e51fb6003488d816b12a60a140a78f3b14521be470085710cba3d449ff8f350085053e1a191770b4615ec40f84c9030e13342b88e870087155c7c286790ccd003607285a30af61d143a386f9050e15c4264800c805f06442d1857b005e03947ed81090686446c3a3828701ca06442d1857b030a05f402184c902a5010e2ba857120961be43a2874906560422017c7050322168c2bd802f194a411c2ba85710b9e05a437c87010a2a1d141d480431fea437c1958ff925162d240ed80990aae184c0a781952586181430487d50419053e3dd8f851472271c1888a310762135c1f386051cc900be0c885a30af6053c79d8a290e8e02649ff86f902d6293486f89b503b6154c0c2818f005e454432e8f33065640f40848557146218140ca8f85138e0c440eb8501070a18920cac9471fd500be0c28099019a0dd49ef802f08d62d240458352829f13240a7815382a61b22006d1770b4636a4006924d1499054e0c7834c829f377c264857b00861b0c14986f90df629340a78a531fa24f7c017808b08d5053e26491770172204c02186f9149a168c0c886c303b6184c9ff86f70df6026414882931bbe15ec0a7846b2512258c017801f012e06840ca812f11ae1ccc0a991030caa070c3dd8f851472271c4358310838738ac4a38ca72826278a0d0c02f0df229348bb85a31eca054c46b8195830a4f7a0a9c02f2669053e04c819122ee168c2bd845b16921a8c0a783532426054c0ca8ec7262a18420a9cf3f02a618420cad1770b4615ec4c583d311fa072c9524193806e00f46ab41878b621324652417f8dda2a320b9c9f520f104860908a1482df0d249b1415f899644320acd0f3195d05564ab83ca829b2d841f38bb0828b3304040949282772714523413795e22bfa09ac9ed13e6279c04f88068253046c3aa4125805a04d2091ce531cc104864648ad0821b064c0bf88d1141903de04c92ba81eb085c16087150bae1ab41b4926b06b103be15d87691a620ec44b640ed9f5a15ba050c7050d7a23444cf87190141) (q (ReplayFast.packedGroup 6 0x17942058c2c8023004400a402380a206840528023039349041b688b31c9d008e0118051036e02940718191027a026410e40a5814a059c02885dd0046029435181c921fa072c3a187410d2626d41b884c7018626a20e5c38d00a1072601182d900a243f40e593450392014401181cb05b243f428993148397014487e81cb031a05b20e5c051004642e40e4c0510bba008c35192bf146d008e0c880230392490497181ca839301440518221004604f40e4402380460144051822105d6029438280990d3a177447683f513462bb20e5c023044204f402880a3039602640c1923f014a36dc175837f008a49041b68e4f117a001423682a90ebe0622110c167014b064438d86f700a20294110823106de1cec4da911f014623bc1dd42318442014405280230462028c17583468463063438d80510dee029487e802304623aa41c687468463032c118422180a2029487e86fb0fa21c6c58187a90d8202a2052c71d01320cb404c80230e361c6438e813d0e161ca4456874d0e964ae46848b55014a342ca648bb4835f05b44fa82310701062e94a8744827f1d0c3a392f1024b118c0eb405180a20494164405183160144092c19120f60492028c2c90aae0142092c74d0e9647b417b8a2a81f319d49694051827e393c07c812500a2051e9fd82af06de28c209fc0f9055e03e483d80f9027e0a4c9fd413f824a0144518413386ce371ca34910681f303e409f813307960494004874b13fe026406f82210aa62e4207cc1330796026407c413f859204ce0c881332482427a099d241024a01447c280990266051c00f813f07423f5c92a849c828f01440929241080a04fe02286011f0904ce00980450512020c1ce84051a8504c632388d106ce2754a5b8b5c824b064477082c880a301441e5819123d9014633c836d1c9e18d41804023801a45140c680510b6616c406790f90046003415982c881f31d2c07c4051a3160142054d469015101461e58023001a47b2011c1a100a2008c1b394e50ada1cc4099815501533e8c35c405180460d9ca72833f027e0034098855901520492011c0510046028c0dc800d034206bc050813d028d06be02881a10046028c09f800d0262156433b81cb06fa0c8409e86030c1206ba1bec0230146003402881c98372051a0d7c8ed1a7e1194107817b1a210146098813f001a060c1be88af107a02640d78aae804704fc00681310ab21c142bf86a3079243d48cb83210046014438e836d1c9e4624148830080a3051c0dc805082631c142c781310a9e309c8e2837103920f142bf81b720ca176c69341c98e364db48a393c5123a0e940e443c58e361c1404c8aed099211ac7c7869d0d7a1a5c9e241478132051a0d7cd0b1b223cbc95c40a98e0a0cfc1b380a8827f230c382857d0b2e18248cb8603078e181c1e2805d22aa072c98a813f035e02844d188ed1a7e11947d1820e835f0f3c0dc800d013204f4683891d035e1c740a3c32d0132051c90143c58a121c145a6860925410ef63898a7282e305c453440118022186c30c8e0a877748542ac41c794c6071ca1a40a9871a02a21d5c0fd1dbd0ea6309874b17550e7e184840a872b142c7df437d80260114901437b8a9a36421a3c38d13690c569fd94dd0fd6022c1b38a45068d0b5676692c305a9011e378870506290096012804686f300941dd4377804a0e7a1bac02510cd0d8e0128f4286bf00943ae435d804a3d1a1acc75105cd0d5e0c79019201d0d46807874d0a1907562d381d4869f1f5c776811b0dfa42021a6c099031e2e946c8876913f50d1e1ea84f526f50cce0df917324850cae169832b177d051e3a688af1e02051a195cf850aae1d345da43298e9e2c7217dc1911c6101a61b3806913a102c60588e7685a72d1c3a582d2842b072c33b869d0bba3324476900b04290b4e2ab8e3085a30d0c49c42ab855608ec11e8c5a855730d411c8c3684af3744297823b1bad073e319867882e3279c5b48b6515fa2ba20aac5b113921d1a0a3c18f151e095a054c7470d3a1ea42b38736814b1d2c9224071a5f203dc15e850c80df234416880ce80db0264038848b10763bb4420882d08fa12043eb888900de02940a0818b015201b40c740a9891620ec7769025108220b42de847c80db11cc166840d204a16442818bcb179a4314957918b00da184c8078a8f0baa46541f78bc30d8a0d54338846d270e1b5c44f8cea814b01c4245883b1dda4094420882d08fa3bbc03785bd014a140c4fd811b255e1432038c071177d02962458841105a029450492ff0aae278a052c48b108220b441d8eed0a063bbc08d92af16024bfc2ab8ae480e301bc0388889177a4314309882d11262edc4bf810c80e3210428f848b24c61534718406f8132146c8bc8fe32222122c28188411076211442188891dda1f9c812859100de07bc5ef80ad00e219fc3558f3b0e822ecc38e932915b501c604c81ef0dd2175c16f861302f2088a037d11109162104416917925fe155c7f5406da18a19fc521861280d70294371406986ce0d2c155822511ae476c044833902e227d2012c0250e9e01a2013c02706bd01a603581b900d101ae0a38025015201ac4cd83cb013223ec022806d00de40e44ab891e80d3051c01280a900d6266c1e5809911f61c74022815500d201b483d914302ce239c6db81bf1b5501ae0a38071004a) (ReplayFast.packedGroup 6 0x14415d8a2d037e3f4c1a68183164902469308b8715862e845d482bb24961ebc8be87dd1076215c1d6852101fa27cc0c1809106224c1c51340598e32184c0268065012a03dc38e86fb00b22aec56380c3057a2a4c05290d310763bb47ad81110fa251da061c7190c260134032809500b21c7455d871b24c203dc38587af1086434c052d2db138902562e985d717a9016607b82bb00ca1c6c93087190c264ca442180591d262e2476b8bb880b303dc026871b24c24ca44268843262e221c43188530576019423987190c261c2c19585931eb614cc29a80f107c601641f480a50caa025486980fd25b61942052c47301ee1c64309870b014a09dc04a40a58e1645f41d68c2d09a616fa04acb9d17262e6c95b90611f5e066c0e0837880cb1c6c37b86a300c901be38d8558809b1c6c37b869f00ca013434f871b24c203dc38c86130e3a1c2c37b806f179a26e456d8bb317ae2efc15d85d30b264ca481688430882434c3498dd30d8205d2037cb9d009b364402687511d4d013638d926101ee1c64309871d009a17b438d869f0dee019695f8558809b174c46a832b009a1d44028cacb262e4ca442988430a420254a40404d8ea22b2c51682bb0c99012e37b86f905fe1ce484e403582ce008c1b394b7031a51a401a806f238a06440c1833f1cd2004404c86fb1ef61f4405493fb1cfa2c0c0668b0f0b62114c83f8ca5041a156432a843b0cee26ac3a88b8103de374c6b8403586ce06340c1819128d2004401a86fb1ef61f445628139005a4fec116403586ce52dc19f928f0e862ebc0b240118022063438c86bd0e860e241b391a3133e178c4688169225d00562958ea680230054022803500220634161838702d9004600a80450022008c30981910306012c33b8f85059a32cc2798651009a2dc45d283e70b1a114c0838a2c809b008c309801502f606340258b570322004433b82cd196613cc022869d0bba1a5473e8f850ea22ecc56d83e71c160bcc6d2404b804600d400a81830322184c008867900960134328802300a22bec5748b0115de24142aa8aea80a3011404c8023032205ec0c1818d00a2195405280c327f60192061c023030606440c6817b06aa0e2488d80c30e4a03da061c3870c5238d2052c02301ee1d4407e85551739014601180990caa265c0c789f50b5e344487c8d9327f61d0c51686f900a203f49e18d90809b008c206818303221954195804d06aa029407b850d05b6194408d8ec50fee21b486a9330814b03dc28685cb0ca1025e50089c313e645b44e9404d804602640c18191031a05ec02293fb2972450422989f50df21d1c09f8507035a1cc4096820504060132032c75117ae07bc58093490a2d01465e1900f0d0e063a026c045278610ec0c48d71044604ec3a886af05b6063a01ac015008a0044011836728d2059c35c93fb29721bec38d8295056a3e8c7bd87d113ea2c3c10981110322060c3a386bb0b5e114c2c887a90cf210342aa843b06564cec65c8561031221546b887cf047e0b6c07b4015831a06440118015203a05b200ac023031a05ec0c88015203a27d200ac011002a19e40258023081a06440c180990c26063402880650372081410092270d7200d41a4830527f60d941aa90f9042616bc1ab832b0ea207bc5808f4f141100d60028e2b0d72063404c837f0106025c3a187470dee408434a804d05ca069c91280351b1a366c72d40979c9e0e1c1b790f9036a447c0f383b880cb393c0118191020632e40c184531c9e05ec03285af1a221ae404b40658306114c727817b0322019409f911b012f0294103406586ce52dc0b380a9024a1d1a028ce4f0022005433c804b004610340c881830132184c0c6817b0e661a842298051071e1d1ca5c820504060ab47d181ad0996001402682e5085200ec65c812100ca0bd43b687790aaa245c6ca8d891ac2051406b405183061a8422980230e66393c00880150cf2012c0c8861306de0d9c88d809727fe1a2465c805123c61efc10086230009025e72780230132025c103878d018617aa04bd11f0d3606ac2aa8d4702e1012e00881910d210056008802321fa268c33b861303220e340c684f3059a26d43d480391cba39f49ff80050c463932008c01113461a749398d3f071a06343d4820f055a0e2c0d687468023004483d81468023008c309867b01320dfc008801500961ae4108820f037238b40d280c319ba093470f80d912a21f045078a2f146a068c68e404b802a00440118099056a0ab41c5804b1bc250b488a8e470df21bec1068e7d03fa3dec00e802d02a2025c0f29393142d012e00a80110132020c0ff804b1a96048c014801903bd048e1c582b50046184c0b6839f02da008c728812321d227d472f81771b3214c402d40158022008c3098015071605540ff817b056a0d044fa8fa30612394a0aac0150682445415682b502aa39f410641558682391c37b838b02aa05ec4fa41558e8e06b434d41519b524e549ef815102a9029606180519ba2095c6908d3a802b0d0404c819102f606344fa816d041e084472781a5002a46ca008c01100a1005606692f701060052008c099031a05ec0c880450046184c15694c31a220e2c72389f5161e0c243a386f7035a1a6c73e8011059a10fc2aa8fab0419014604c818d0322011435c838702da0844041820f1462069406692f7002b))))) (q (q (q (ReplayFast.packedGroup 6 0x1bbc0ac831b2722354c04f80fd0a460004420883b00b621ec05287a92846467c3a380bb2056081a052c7190c261c2c355873b108e3fac1f380ff1ade14dc0cf827a80a300540068097007e024434e871b24c2013404c871d0dde06e40e98051199208541d690152722029410980ef044627143f7916305760c3405840ef8a4621143f382e305c202b415d83da80a3005404880970372003401f871b24c21c64309804d0e3a040c0088051030a027a028c0fd0132426418880ad044e03bc0284103802a024404b81d3037200fc34e871b0e32184c02680990dee1bbc60090c7075a23b49c880a51aa6027c07e800108a2016c35480ac813f27cc50489e7013e347c4f1409781221bdc0618015007e024487e80970d821b0c0814097802a1c6c04b8bb30ea6064458c4097812200fc3d484410dee43dc00a87190c2601340068107051606443a38591012d041e01f80910f52116487e8015020705f42884097812e47447f540979092214481291108123024438c8613009a1c7438d81071f0a3a6400483e7012e082c1eb8ecf1cce2104892827f10de39ac70491d30c3e040a04bc0910e32184c0838f8507ce002474c803f009a005400680990e3a1c6c37785850d3e23840908071030a0eb41f38ecf1aee20ec88880fd012d048673383b517ae168476a8a0101fa35da083c5570029024638d8015001a498438c8613009a026438e870b15862ea415d85d30ec221a408381e901222da2083cbb30cae2ea201fc015032200fa081cad125fa2ea201fc71d020600fc00a800d0e36498438c804d01321c2c0838c4f0b42040c30980950cae048415d8123a94e0ed4928412182060f6a083c71d02061c64309803f012a0054006871b24c2013438586ef0242073408386a71d0a3adc07e8adb1d962cd2083c71b0e321c7400a800d0206498401f81cd0c2602540834121802a1c74081800d007e01345ef8bd7177e2e0404d844b00d9041e5eb8adb17662cd47e98a348207008c0ed403f8e32184c01f8bdf0bae0054006871b176602640f7804d0e32184c930871d15b6492c41d90d3030a088a01fc015013200fc08181070242283c17e8c4e8243005438d800d24c21c64309871d0242022c50a41218bae1c2c15d88a10f1621dc44490c5088224bc0458a271226287a083c08b1465040e08180712699040e00a800d0e36498438c86130e3a1c2c038800d020604845638107156904862eb82bb0f16222486287531409040e04c8c4e807f0054006871b24c21c6430980990e3a1c2c37d803f148e29e40bf885d0bae040c534844b0f062ab40888a4b0fa2313a081c5d7001a02645a4875314b606dc19f89c305d22874525403f802a003438d92610e32184c38e870b02062b5c56386ad020e2ad45a483db0e32184c2eb871d036e0cfc4e9803f1525041e35685d7119a112c443888b111e215c3a982bd154e4abc5494103802a003438d92610e32184c026870b0df60aec081810716fe155c5d88b61029a347a083c5d70f161d4c44492b7218a0da41098a051ef604da081c2bb002a003438d92610e32184c3858b4902062ec42eb878b0ea6222458c8369067e2bba081c0150e32184c08186ad03224d32081c0150e321c6c1f982bb001a4984309870b1f0a197c1f387531f22175c06bc1911665029617c803480e3064400a404d802a01340c8933c809b008c9a84015802a012e0119178802b1c6438d870b0dee184c07b8015009a012c03882bb014a364406b8e270bae1d445d28bc30a02030c3c58b4f10f6244a06bcd91014a01c400a804d009603dc71387190c26195c38d870b0dde1d448bc8ba505de140498d8a2c81871a8c95f40a5973a005402680a500961c6430985d717bd029603880f701321c6c96d8bb3044614048ad932880e31c74893404d8e3a013489340518caa19dc4358ab0809b1c64309871b009a36445d28b71179a01444828bc280a301345e68b710e362e946c887190c261bdc028945d0caa19dc4358b4e80a301345b88bcd0e362e946c8850101ee005438c86130dde28b40288bcb0d3a45e45a689fb1aa62be2028c5d7262e45e44438369006a403a026c04d01ee01446c882bb0e32184c0c4875117ae174c134406f97ae28249a4876880a336440288059802245e2028c04d00a21c64309870b00b2019601a917880b30194038405183120eb402680f70e360ec40288cc90ab1014628087190c261c7437b86fb0ea245e46848f850bae19dc94e88a7262e07c43078733146a1f3481181b913063dec14a90b0809b1c6c29540158e36005438e9127009a1c64309805100b201bc195823316d901be8bc870b0e32184c07b871b24c2013402880590022174c15d8593205a0294684405980a2249c02c832b081a01ba02cc051265e03dc02882bb009a1c6c93080590b261c64309870b1a12175c81680a588960622032c5d71a11016607b80510b260aec026871b24c21c64309871d0e161a740378677199249cc1d683c11a7e45f477281d70c42185c708405181ee0aec026871b24c21c64309870b1b222edc5b880510ba6175c5e18bcb0ab21a744cb871b0cee4f1c664908724e606e410a834d2546248a028c2bb22fa0eb41db83b117862d3c6648bcd17961ab49f1404d8e36498407b87190c26026438e870b009a019404a809100b236445658bc3176e) (ReplayFast.packedGroup 6 0x8d401b8f8501221cb438287070e56015c018802b013a0c941eb80b3013e2fca059c41f08362fe204ecf8512d2324a015c655006e3e1404e802b00eb322c20f8bf48063015c03d8031013a325403a83ad016502761408019006e0244396872b013902ce0748281003200dc39687050e5e1cac15b867915820b1204ec325282e2272018c05700f600dc7c280910e5a1c14383872b0062327464a832507ae323c20e8bfc8063015c03d803701221cb438287070e56080c04e84a500622fcc051c20b1ffa0a22018c281006e3e1404886f10e0e1cac8ff8eb3116a1a4c94d8031080602ec51b82b6813b0a0403d8019006e024439687050e0e1cac1eb832509422fd461f8c7b18a60e6c0698f1b07ba1dac00e85591e3a08b40c28ebb048e254c6434057850201ec01b8f850e5a1c14383872b07c6015c06984190826105c03a84db191a310c10183d709423c6c1cd876b07ba3c7400e943b013901d61408019006e1c1439780e9014600ac647405787c601ec02b807517fa03a41408019006e1c1439780a3856e231433c808d95821eca03ac3e3050200dc7c2872d0e0a1c1c3958bfd17f2103c5f983d709420e6c1ee801d045a1a3c4624057806e3e1420a8bf9006e3e14208865517e600ae0748281003200dc38286f10dde1bd439787070e560f5c24f8485271208b434980a3004233bc9c7910a805301ec01b8f8501221cb438287070e56015c1eb8325005201d420c802a80eb01ec02b80750162023401b8f8501221c1c38480b3017a271c1888501015a464c9a640bd8032030a059c0190e0a1bbc3848e4706250236396803701221cac382870707ae0c947c286f10d2a341434c845f0992121426d8ba70cf1015e03d803701221cb4395808d01660c9402b8028816700dc3828707016501d661c823b18b9015e04680371f0a104c015cbe704762faa014cc3f0476318200cc0370e0a1c1c384802900ee0064015807307ba015c0ef8075017a023460640bd806e1c1c382872b0e5a1174059c0130415023661e823b18bd01d602b8707006e1c1439580770de201e434c83411f0a024447188e511b6499446c40578122030401b802b08061c1c382872b0e5a11741a080b31f0a1cbc78184f7040a136a01bc72d0dea1cbc39587090de6035403a807700e601e41a093a10676023411a8f03055e08140ff8c3118ca304c64d8c8318ae2ff401b85a503da015c0ce827501a60cc422384430f01023606a80770e561bc403c86990e5e1bd419d808d008a317405e874b1241023638480d5003200a438281df0e5e1bd419d83870119027662a809d2356327a07ccbfd19ca304a051c0cb01760334378872b0042028a06ac557018645e2064c2f11db5030e3778e46814b1bbc397912e8123390404880a5055a0ad408140918122011472086f50e5e030a048c6ef0dea0244064830307163902064c09103f20292048c0a5012207fc1018c3917de00ec06480d507f6153465d40d58122080c6418bef18f610642a78f8481932fbc30a852d01aa31fc7c2863b07f631ea048ce41055a029437880f91f0a041c06080cb0802032404841079c82344437880a501f23e142a68f8118fe035410280de82071bbc2e040ff8e12283c077d2711435037e30a8bef000a30e406d84171e3631ec3b586331e3a46ac64240d5990631fc2108bee81931bc437780210ca5030e19d94c0814b1c14052854f0cf102962a69179014a1cbc52b8bbb1a1a1722058c70700250296378872b00ee01e405f80c106821a646328c9b0d92328c33e91691365028e79a8692813f1084646409d98aa327c3118c92812f2fa45fa862317fd02465f78c7f082e31ea046c72f0e563c0ca624089a25a45e2038c373240a452438e80d480a3003c3f588030c25013611283450d4201441338f950562074402688f300f20272026c225068a1a84028826703a23e541588075009901461a280730112023404e804d8256049c0b9403f831e3fdc8074013804645e40c28012804f1d2c0118328802700fc009804d004d00fe0268099004600343a5874f1b1639241ff803f26a101360118099014500fe1d58b1c804f008c04c870e802b009c00a803f032202649a0403f8132037c013c03f009a0054006871d0e321c2c3778099004e008c028809100e21d5c04b809f0372332c27a83ad014a22bc41e848b0e960ca2052c72901471d2c056409f91fe3924187814e812f1bdc06140918dde0054028802700460134006871d01223a4403182190e9e2c6c55083ab13b101460288027007e013400a871d0e321c6c377809723f60a240dc874f0046027c0518a971536203455140a38e9e0c3c15d923d0c621f94584831f0751027e011800d160e2c6c550923d0fca210c2ab85cd1f09025e0288091804e008c04c871d0e3247e43a5874f26a6392405b88bf165901460138023007e013400a800d01321c7438d870b0dde1a7405181b900e24e443a58b2700a22e7c056851f01923d82038c027002a008c026800d01321c741ff874b0e9e392407e80ad1dbe2c72028c8450fce48f4724402780e2024401f805109ea0eb48438015001a025c38d92610e32184c02686fb014a2574013809f01fa148c41d9111069e08aa052c71d0e32025c01f8091002a003402884f5202a39f47228655210e4b0c38d935b075a1a749308613009a)) (q (ReplayFast.packedGroup 6 0x12fc02180ad0626199401b40438322427a01bcf850e0a1c24189881d0bf500be7c287050de21bbc023802e806300840158029086200c421e804500321bbc107808f146100c633a9253191e0d042ab809122f100ae38287070e12013c015803117ea00dc041823500ea11cc0214031886e015c04e804f00622fdc1cb84b100322fb4015802903721cb438286f10dde1cbc383872b0e123e141eb925908e61174249808304ca2f8410980970caa08044cc8be90d56024414680ad06261d445248195089e13bc4128992812f1c143848bfd24a6024404b409d8e0a10dc33c800917f9015e382870700ae01d621b83d680af1c143848037010608d4027802b0de21bbc2398493077e0cc47c28057008f078c4cc4037809e1c14383843707b900c63828707073612141ef402980422fbc63c804f00520804641802b18f6106421b8f8480571c14383842b1f0500a60108c7917de006438287070e12083c21c89cb24b211cc0608083046a0cc2010c7050e0e1c240148021005600c2010c021003231a45f78c85006e320c82e841f0ed63e144058949086231ea01bcbef007a00843838201000a011c219809d17de00646348c850a76320461284bb02c60dda014c02100320dfc073802918d22fbc64280371906080400280c7008f006463480d9190a1c1437886ef133231ec206827c806f03644e691b080530064397838f02d6039c0108045290e00a410081a5051e07f492984bf019d00a600c80210e0a1bc4377820f005212fc21e8998805300643978045290e039c87c838e80430eb4396872b09860084023803727460242010c0190052083c0108bef18f6104c21e8f84806f1c143838709008e00ae18989c7076a510c7c240298042130c1d687050de21cac3848201034a0a440148073049a024412780370d321b2430a802b00ea027a01bd41d0aae32a2014c291034a080401084c3003200a401b807912aa02440518c6917de320c6058c5d047209b436c8f8681471c1438387090626271c1da809f9f663e12048c0190e5e457a023c03103224b8a01bc3ad00321c1437a872f0e0e1cac3848235060a09946ef868d002604cc30a8b4b006e2ff4641802f0626271c1db80f8806f0eb400c870700ea3e1427284e9006231a45f7905d0ee621fc33683590cdd00c638287070e1200c2014c3ad0e5a1cac251802903fa185401580751f0a155c97140318626271c1db8226805700645fe8c73192a326c06c891080530eb4396872b09461c1402281f91906302c63e847916e5008600c87050042083c32281a511ba01146418431001100863828433039d006639687050e561c2404880371f0a00640108031050e00a432a80470056133494080a717e602cc44e9417064a083412a8082812f02b433283128057011c01486550055011e0148031004200dc7c280911e5a2fd420a8bf90b9e1eca014c0290406011a014c02100521c145f78be9008a027c157809704b9027e0228709015a1d2c1ed8021012f0bcc5f2404780422ff2018c047004200dc7c28707012e080c0ff803117fa2fbc03a8045093e0a0a04bc0b1008e008401b80910e5a1cac309809f11c2025a023c021005200dc048872d0dde1cac30a80a3040a080c0238bff17ce2fa4759819923562fdc3db8f3d04362fac058809f064a2674125849b04a63fc205ec30f1415028e37886ef0c9600c4929409f804200dc3828707013d00c639586f1012200dc759869300421cb4382870703fe2ffc5fe8be7027a00c4192809f87ae082c5f94031827a008404880371d662fdc382899d15222fcc5f585f30cfa2f52010c021006e1cb4048872b00620c944ce8eb3013e126a018c091006e0084382870707ae00c41028203116a4e5c05192090179028e3828707006e00c40488205014502f66468c3d18a2324406d905680631c14383803707ae02440108eb31f0a15642dd895f006210840598c8c8063326c64e81b3191d008600c8037017a00c4462802102fa1eca018c0bd040a00c461f820318a6066463d803b0052324c06d805f0eda1ec47888c18806302f410180371f0a024438287070e12105c0188c7f18aa01142ac8c2905e629840c283131836018c09d4031806e3e142098417017a19540148019052a1c143838709118a1aac010941708e60cc401882af01820c4c05689c70dbe42f444c40c198f2124c60540bd805200dc7c287050e0e00bc1eb8473017a136c2498331182502f63828707006e0f5c23980291f0a108420c8c930087124c1988c0e805f01d40174029806e3e1404887050de21bbc3838709046a00a40419259040a07fc9418407008500a6014809f806e0244383809d8b9e1562046c03d007630f2018c019006e3e14382872f011a19e401888c4811b015c7c48043808601d603a841108322fca02bcc13181e10645f04031811a33ba015c0370e0a1bc4377810480530274014802b046a00dc7c2803117f2324c20c8c9d0406015c63f409d805200ac11a80371f0a00c44bd80371f0a1c14101805701be19e202bc707012200dc2ac8235005200ac01880e11f0a1c143848045030a1e3c16081910626018c49a88c8806300dc048872d0e563acc4ce849b1f8a00dc04887071ff900ae01b8f8501221cb438287070e5630440158c0d07ae0c94607841717c100ae01b8f85083a2f82014c02900f6) (q (ReplayFast.packedGroup 6 0x155c0c3401d80321cbc3958037000e002c01094af042200ec73e82610e0a19e420686550dde1c2401480b10c26023c3c3801d0086012402b8c69009e00c43a980ac80af1c2411b8c5d009e00c414e80ac809f060c92a4049805201cc00c872f0e56098420680530de21bbc61b8c39186a09b47a985570ed601248bc838f00220dc40c685ab035d012640586f10dde1bd438486f30d9250dc39f8cf10176129c2648c45187e024c1ba8c4124ea08bc0c1859b03d9010e00c87050de21cac3848695012a010c61b8c490daa05fc7a98bd715b60ccc56640438e561bc434a80190e0a1c240218c7502fe06fc5eb86ad17a9010e11b804118cd00ee38380130e0a00ec33c40318e0a1c24018403b808a30e400c8c69081a010c01d403180622caa021c04500321b74634403ba0821dd441c87730fb600ec382870903de2f5c0df93f7054e02bca2540378016001c0108019005e01146348201008a320c0588a5f034a0064a5786db008e08d401b8043049e31dc60582710cc1011e3828bd70e5a1c1c39587090bca093463c84a50135010e10987090e0a019c02281b906aa0dcc80c8b00806f08040228c830db602c43098cad0e121c1403381b918ba09b46108355184a1c145eb85d3008a0bb4396872f17a62c047aa87f30fba04440ad80f11dda0ef45d9835d1b8212a42569025065500be0d280070dde1e1a005c00700420064397870917da2fe40058bfd0db600bc0d28bef008a260c056402f8086002e00c8bed000e1cbc383872b0e1208045f78be7008a39f45f58261046e004c0058a0e800f0084384802f008e001c5fe8bf90c6a08045ff8bef17ce1b540f7800b85b62f8a003c00b046a011c01080070c7218d433a82011f0a015c01b8c9f18fe09cc1c28942806f1c2420b8c9718f609cc36a894306fe02b2003c019004252bc0058235008e00bc64e80491946191464a84db009e18547a9876b0eda202c3bc9419112e326c1c88007135e00dc60940498de21bbc35582730daa192415180490fb2311c3b78a5f1ea5002e0f98047005e008439687050e5e1c1c395870900c2002c31c8645193a328c13984af0daa01246238a5f0bca09346418193191e304c25280b507ca4fdc23d80ab016e0512024c6d504e61c143838041081a107464783d7133a11cc3b18c12808300ec38486d503de09cc38293f727aa06fc3ba8bd710721d34271400b8032008403094af03e6011c01786150e0a1c240208c9d192a494c26d804f09561aac1d685e51012311c01d93d50ed61db440587b12832326c4d7804918ca002c02a83e10389010631a867504023e1402b8041192e105c64f4057a422310a020cf850e0a1bc4383872b00ae324c25c8413191a554c1eb876b0eda11cc4028779008230444d78693193226041cb844f0cfa318a02bc7050e12105c36a805718f50186023802f00421c143848bfd17f218d41008bff17de2f9c36a805787ca02dc9a4404f89b62f6a023c02f004200646398c7117da18e463684170cea3e12017c04f003200bc5f6802118e210847c283410e1207dc6348047015a0fe40c69128809f006401780210dae31c2024c68f1301011e0108655003200bc5f68c7108423e1421f8c6d0956036c30a950f1ea60e4400383970eda31bc3bc89af181200de00c87050e0e1c240f982110bca3b0c11a8473010d00be32a86150042006438287070e1200bca5780370d9e1b6c64f8645192610647c2843f03e608442f2823519f21dac3b6880b0ef2506464c839b135e3b0c9008c10806f18540178021006e07e420680470cde11a4335404791021dd467c40378e0a1c1c7c280b3083210846498c8d1f0619141eb899d009e327c2398c11006e310a017c0210e0a1c1c5fc86db005e3e14059841517e62fd41eb899d1f0619142398be1009e2ffc5f3803784e61d8a017c1f90c2a1c1c009840d00422fe406e86db0cde2b6c43e87d917de1c240f782bb0e0e2e7438280ad061a153c0c182a7176608d4037402b8cae09aa014c019055630246018237180d00860108655008d00860108019005200dc2068431086e10f40158c8f17fa31cc64a93d50ed6202c017852d200a12dc25c8ca10e7e328a017c037081a10f45fe8021086e00ac00c8c7327aa1dac40580d908623254014802f0b861cfc5378ca304fa315c1478fa4805f10c421e8c95086e323c1c9840d194212dc1f58531185500a60148bfd087a00da014c0290c2a006437886ef005e00dc2068431086e10f43278c9524a6323c639829107260364820876b10160fb4a0c84b71936328403c8fa4808f0084021c019042100de38380e71f82173c27d8559097e1722017c02900421c143838c47187610f47c2802f187e104c61e83d7090a124c6208c030962307c00c8c3704e205843dc402f803237a2014c6ef0e8a1bc4377872b005201dc03c80bf0d324622014c4c10b22008400c8029005600bc6478bfd18e6311c64480d904e2039c7e085c709f2103423980610ed61db43b7880b100a1de40208c131952326c2188c95122a0e9ca0c8cf702c205743898764806306fc52d402f8e0a0392015c08d17e601245f340298e0a00a421c86788053008400c8bfd18e6311c06c803b1f823e942e3840d25ee018423984930eda304c3bc8040804306e426987050e120084014802b17e600c47c2802f07c6) (ReplayFast.packedGroup 6 0x140c04c81ef015a05d407c91d7020208ac1b980d6832704143a98106815f11cc22580af000d061e1d985551f09004e00994828157004c05540a78026029a01ec01300790146009805082ff004c328406d802601b20bec01304b503de00980f680b7004c02d4135802604d20bbc013138905d6009822282e7004c3094171802632e20b7c013269105b60098dd282d7004c4f7416980260b9a0b2c0130599026e009809a82c7004c5a9416180263ada0aec01322c5056e009933a82b3004c758415780263a9a0aac0131d4105460098902829f004c4c8414d8026265a0a4c0131371051e009893a828b004c4a0413f80262eca09ec01315dd04ee0098ba48273004c53b413780262b7a099c013164904ae0098b34824b004c55a4121802629a2085c01316d1041e0098b0c820b004c5c0410380262dc207fc01313f503e60098a0881e3004c52540ef802629b2074c013154d039e0098a3481cb004c51640e18026286a06fc013179903760098aca81b7004c58040d980262a4a06bc01315b5035600989dc81a7004c51340cb8026283a063c013138503060608d088187023423540c18026444c06b405f86e6466c8a4800d05961c748d6809523723a0402f9188817f003477b8006817b142400340378596011a009c037002502de35b8006816b230c00340b38ae2001a058c3b11f0902be68388c28157011407740a79fbe4cbc0c88bc2814b004c5ce40a38d4a49b204fc6a70b0a012204ec1bf05c5025e2d481d4812b0d0c5d740938aa25282048cb170e962c62044c00d000d0016002808880e30014038408f800a47ea046c00515d9021e00288de810700149b14079800a246203bc0051fb101d60028e0480e70014896406f800a3a12035c00523d1018e00288a280c3001447b405f800a18f202bc005280d0156002942080a70014981404f800a4702025c005232d01260028ec0808f00143814043800a05ba020c0050e6d00f63d381490236143201dc5d51eb21f8c3e782bd037e01ac98740378aa6012a018c62b196500be2bf8006805303343904027800a3a42011c65f1f0900865798d2f0b7100761d98bf0800f001c0139110802f135c7c24007800e005c17d4019802a059a00bc74b000d002e1db8527131d001e0118bbe800b00ec00c8021005e00747c2800b000e081c10786550cea06e400c94af00a63e1439687050e5e1c243798f530ed61dc43b987f10fb600a41bf838f031a060c0bd801718fe001436a826f190a0a8439f8031046a32042b88659095a04e47af8c2e802f02c40c1818d06fe3e1438287070c260c6418b82bb002e00dc17087e51086153c0ab40178576006402294870e5e0e3c37886ef0dea1bcc2e990d510d21bac00b922905a644bc1b785b1077249d2014c7710fe206e438287090ea600f418988f921aa21cc3f3804100520c5c15d82e105761c2438283130e0e528489b801680831c24383801314b500f636e8c7e80771c240f78019004200bca57801d1f0a002c0038705040e083c0dc86550cea00ec056800504de3d4c3b987db054a0a8c11a874f17ae184c02385d3032e0ccca6b403b803252bc7c2837f007631fc002826f054a1f643b7948b235e31e201dc70903de1c14383804507ca26ec1e5818304c60aec6e98284805f00bc0038be90e0a1bbc37a8709060e2fbc5f280ad05e626ea018c4c900f20292017c02100161b745fc401d800e0064103840d0e0a1c1c00e802f17e6008492c839917ea2f8c5f780170a5a15642e28be50a622fea017c021003a2fe4206800b0e0a1c1c384840f08362fd45fe86790c662ffc36a8bef008a02b41f28183076a018c5ce401d881a002c00380210e0a00bc62a826f003a32340598c9d0cf21854646803d003252bc63f805f0ed63c740f582f3185100760108007005e315400c94af081a1cb438287070e561c241eb80311926106464e86790c2a007492c839b010612841278c6318363ca478b9000803b1c140108c9d0cf218540038c55003252bc005801d188500c6382870707ae00840038c5500161cb43958399133a4964a518c111216310a017c40d0016001c3828707083a105c210802f18ae314462983d7133a376c0858473180a30cc62c82730daa1d8a017c417083a103400580210e0a1c1c384802f14be19e430a803118f247fc022863319221b5405683e50306018c1118c1680631cb438287070e561c241eb92591bb60e6c04184a1049e318460c8f291e2e3c7a017c0070032081a00ed5632935002e003802100321c143838c7117da312ca57800b0ed63c7400e840d083a105c2108c6b18da31cc6ed810b0cf230dca4e9400803b006460a87070e120074058802f027600c463440378e0a1c1ca478b92806300640038c4b05e6308a017cf850aae4b6a00ec019008a31a2005cf530032522c635840d082e31b44ce8cd2800f0084003800b003a00c400c821118fe01140174031803231c4a5787050e5e1cac33c8201081a31fc6219041008a1dcc73e87db18c60984136823705420dfc018401d806e0064010800b295e001c38286ef042219e4206803b1cfa00740218c6918723174020904100aa09b4642876b0ee619ec1488f4d0fb61b24a1b82512956032c7e1404380321cbc39582610e0a084433c8031032232e4382825d0e120f2c05e40318e0a1c2418980ff0053)))) (q (q (ReplayFast.packedGroup 6 0x5da0e7c0151e761d040ad92ce824b0414061812480d308d404c86a103a200341a1806903be073c2dd809b0081077e3508069068624ac8bc41d1845606441a841cfa2f201a6350914f00d104c60f28172806315246dc81cf0262155401841b5805e01aa003c1d725c2001a0d9c0d70ea603a20d3c2d701c20574a50819f837e002e1db82e124421f94421800a833b067472040c38b0a030a0cec549003104ce0df80f6821b029c0b781ef2462035a062c17102fe03dc0628350817751c406040a38e260794772409782ca13cc6a440878e821b148854073811228f42ee8e4509ea02e405d81e1036a1a6487988a52585016ea5080b10a3d0156355831b00aa016c0b986470e32393c79d80990aae021c87740558d563cec18d805501821ab40b9919525de191c94385db0e32026427891190c9619c4043405588e60224355831b0f521a74345807302e611cc355831b0d5a03043d489b500b6025c38e919b0e823f9c02a40978aa6043400a88bb012e1d0202dc6ab0d5a03044da82130f5211042398f3b01120f3402d85570aa6005c01180a280b711cc08d86d121021fe43fd882d10ae11fc2b2850500b5040638c8172818f031c07b40eb8aa603da061c099003606cc04c82bb01d6029c06181010182041ca50844b0a0604dc0998172826f175c82990c4826739d40ae810701aa1cc44c4800f247e077a075c1930366066c28180991cea0edc3a980eb02ba03049cc930b0baa210c0f193290a960242080c753013239d439a810501f2029405681ef02ea45e40d98edd0a0608ac03880d702020eb40588133076e029a099c731018603048b281730bae069a038c05f00e1026e00a80eb0132030c0538e750ea603e405280df015a039c04d81b3038608ac0cc82d081d7026406180a71cea1cc4083812b01d604cc2c181b3002a0574a508503076e263c420886f064606740cf8173037e519c3f680e1044a0232075c7510255030e8bc85830186074404c8e7501aa0574083813701d6354c0efcffb01c1074606181d101d608aa0e8c17d1cea160c6a987530303041407c816d1ff6039a0bec0990035030e04c80c30037006c6d040c3813239d42c181b302fa271c1138503030203f41a7883b01864e620c0c0d5061a09220bec1b30b0639d40be81810ea603520c0c1b30b0604a40cd417d81f204a4052412f8d5647cc4fa8173119a0302093c1df008d019e0be809080c31d4c070404d83820102013c50306f6056a002c061004e0d14927812f02221c74165806706e60014053804d0baa07d49024027830a4a8c01380610069009e0308027059e0432085c08922f1009e0938213000a029c02685d5013200343558681110e222c42b8181022204bc0e8802702161e0c3a98505027d042e092931902150746074810727c607da0c0c005014e013409386ab043e52cc33d8099001a0d1419b86fb0e8a46242c881d1039606048f941d18baa084c340888b10ae074401381930ea643ec09f41d181d2041c9f189df03a107de96281d0824f0014053804d0baa0d1419c8335022204bc37d8127200e1d140fac7430b221aac99c8192824f0d1419a86fb0672049ca59818b22ad013602680c083e7140c77392c883e319dca2e41d1a9421524048400593b600d41a286a5000905ae09d81518ea204fa086c0150e85032e9cc810d131e0eb4065412183060072086c0b10a4902ce0db80b281e30abc8bc40ef83a600bc55f81d7016600b4a0640c7803606446d040c38aae02c200ec1ef035a007404480f6813f1c643a080b30d8a030a021c6c103a20714aaf401d813e048400680f1018e046c07b801d0b0603bc021801110b902363238e33011a2192021c1ef02a2112c9628855111243140868172803b0034078811b024207bc021805d10ba029c0b585490272141400e88f082d70484077816b0a0623c204fc09f01ed07b60d781a3000d027e0f7809f035907ae2128f8483d3108c7c241e788363e120f2c3e71f09078e3328f8483bf156c28c41db8ab611b2003c573000d07662ba800683af15dc00341d58af2001a0e9c45f000d07462328006839f119c00341cb8b66001a0e2c5b1000d04be09780068383160400341b78afa001a0d9c57b000d06be287800680bf07d402f40298d3e00a204ad0fd012904d62f483c282630f1c1ca40a3826a3e1204ac69d03b101ce38c87e880cf534c1d7400d8686003403780f6801b03dc03980a7024206bc06081ef001a001c225809502e6019c3568efb07c200740774095812a07ba039c07302e607bc95e818f012b04c40d640738d4a0484051801501ee07bc0d78615068600340398095139e06b2051c1ef035e030435685d70d4a0d0c2a4892b0272063c27580a3000d06be0a881ef00d206b63a98da0835720b47fc844108fd032e45380a6815702ac06541a78e2a1b1a019c2bd0065036615e82bb01b106963a087450d56477a0d1c5ad000d06863658174804f3f3c7c29179004e15140ce800d0336030422a8006833f48849cc85f9108a1ba49194027804e06768bc8fcf1f0a17bc2a2800d1a5e066c003817300120ed46f14027a2f23f3c7c280c10a8a0264006901b0336001c1da850300da064c98e816f004e0662036cfcf1f0a15140cd83b522f2003400380c1089601b2037c6a700dd066ea508753014906668bc800d000e) (ReplayFast.packedGroup 6 0x45344438111003e004c05e81b71c26001a00fc14d0132063c1a581c1228607b496380dd0276007c98b84ff000d008600b801b0322030400280e50132063c10b82bd029a040c18d844b0042221c44687e10ffa3d54840803f0372044408d835501fe0d2c8a180dd004a00c40b985d7026e4f8c01380358a9204ea018cd3925ca2622012c6ab0d5a04043a140218182112c002821706360da474481730d561c6487786731d1a479c3658e228037001404c80170182029c00d8191031e053c07280250075006e053801701820014022801b02e6064401580dd01ea039200dc099002e030405380050e3206440c7810301ca085c67080330306223407f87d32469005e00d8035002e00c40028191014e022418d8099015600840b9817d057a39040df91e5062100c604c8017014e00d400d8045000a023c00e82bd03220b1c018804302e5005e01a801b002e00442ee808901320114002831b0a9a02ac0f88f0f0aa6026400a80571d9a0b5409340178d3a00d4044809900360114002831b046a154c00a808d02e6004411389c70a9a014c2ab80b10622195400b81e528aa07a201ac099003600440ca400b9b22004c005401b80b2004400d8005063600d469785b9058d00d600d808f013200740b9801b0112004400282bd006200d40b08041014e010e01587530ba6022408380910e261414a538cdb01262d12020c129018500d63508235010624ac04d4031846a152473c809b0105006e002831b0132006c01a82bd0322039401880a71a6606fc0b98f550e321af42f191950fba1d0c3eb8355007e084c34d84c7031a38d2018c01b006a064407281030d3a02840b98041008601346a980ff0102016c2a480310276102c1d184f302ca07946ac405b81ca040c07f8081002603f2026c34b0099010600d803503220014020813b0a920dec09480548083006c01a819102060014282804100ab060c07f404181ca0c6c0408129069e364441383a3008100d604c8191031d006e04c81ad22f2001418d801b00a6195401a40538d3a17740448e45180223b40f080cd0b4e1b048a84035800a00d47aa87e30ece1d4c07081470036064c02a8089057a19dc00b86df053e0a6402980b10185014e3ee87d70fc620b434e85dd0636120c23e823900fe11042218447064e1ea434c8781032e43ca01ac005063600840b9875301c2051c00d819300aa1a7487e8089057a06e40de81bb09ea391484383ad0caa005c37387f900e603a401a86df113220a4241847d00fa08ec2218447064e3fdc1ad8780806b1b9c42a87f9037606f40448005057a0a7c14c8237047a0c9c7fb8483023a047c1aa882b1fca406c43c8067010a39ec2cc87808037001415e831b014e00840b98d3300c100160e8800501120192002c005006a03e40c2801a806b074400280350ea6252c06a40378ea6024428285530336155c00b805b0162436200dd2db02fd001600281d1033a050402f801b008a1c741658373021602e40738105027e037c040850500e2466c8fa818b0e661aac2c880d12332044408a8119067a084c0d48153006e03047f387ed00a60014073812b052e0a6c0828081013207bc0a083830196052c98987a7014e1f846a982e3037203b2065c099019607ba076cd511a46353c0de81bb022d03460e8801b06e602e48fa8591000a067409f850501ce041404080d124ce04448cc40d183a2006c1b9810b0172037c8fa859123361aac002819d027e02640f7810501ce52ec38e804500be050410981a902a605dc01b80c1037206fc11480a709ea354c1e881808173017c002806103a2050400d812500e21ccc1b9919b229252ec02f819d02b60344429885510da1f3c41688890326020409780b901da1b7423f94cd08960eb406087ed02e606849e580a683431f3c0d584f504264132076c08103a20504038873306e647d438e8245048206e40df8213014e499c4c480ed1ff246220adc05f02f9034602f819303a2006c1b9812523ea16440a080710e661c740c5919b229252ec165804505da017c002819d01021d4c04881471db239eca278111022a0464221844701820cf44fa87ed042603440b9805302b605dc12182990f9a0d8c3f082e305ba03ec15f835e82ef020412087cd0fc2032c171415b837206f40df81bb06be029c40090871aa60d840f28d4e824b017c8bc410b80be01a62dd91788037017c04c801b00be06cc02f91790aa601a4186805f013202b40c9800503a206740658b370102019c28282bb0282069c05380fd0182112c09b81730c8e19cc0ed83f71aba1b2c36c86d71abe34f46778d5a81fb354c000406980be01a4065c0fd0187154c0cd4069a2de1f9442185531dee066a02fc03503a1010600b94cd08fe0eb45a284410896029c0608ff909ea4cdc3d4400580d20014115819100d20d44002c0350009003606b812b0e2e3b2a002c2cf021645e400280c1001a1a9405381930896175404c80410d5619fc0cd88871116140c1db8efb107e20bc984898f0dae05d2020c5d5002a026479d8741039e056c2c888530abe21b441f819b155206844c7400d800a017c04c800d0686030402081250896066c28180c302ee222c0fa86ab039e214c41f80ca83eb112c9ac88cd014e077e007817282ef0264006800500be0d0c02080c3024a066c28188430195030e04c81750186)) (q (ReplayFast.packedGroup 6 0x2743f288430045006e509800b02da004400d82e30fca210c509800b02da0294011c0bf22f1006e34e85dd1426002c05281b909ea18341d686730cee05cc8bc8199002a15343a2813f0b22028a005ca130046006c16b8753294203540ae802501c245e40008015011201dc2a6869f0a060d4c03385571dee210441d8845108621ec42387e7004e011407482bb0e2e4ca417085d1037206fc05384f50c1a26241d6865502e6002c0f286d10a6e0bcc3164027a7f2027416f80e9014e0ae41b985dd021e011a012c025046a284c3a980d52942006c011917900020054044807703860552012c7532942006c011804501d20aec8bc8e4100020224163808b0a0605cc0fd80a70ba6195c09140238ea6284c04c80010182528406a8da102ba45e4044854d00ce005c77b91790112140c04c8da1108a210c3f3932901d2011456c822b003f48ac18540178dd217542eb80a702e61a8c7b5876880230264056400f81321614024806f011202b40b081c302b1002e7678817001500160d1800503d9001e0d180b68003001c3a88000800b1ffc3a24001802e00940608011000202942808005013207bc15e8149002a003c07c816d0ed2434c8de81b91076210c02287d701ae4ca42ea85d7014e05cc18a898901ce1ccc30593868023003c0088023027e02640f78149001e007c1a48001002a001418d93fb055e0d541b8818d14ae2eec0c18039038e14a407c816d0e6241142e581ec80471d440034021a08a076200fc0070b76007c07b80070ea2008c0a08005057a0004082816d01ce02940408021018203f40cf80a68043041401180e701020004052814102da052400282bd01320054007821700423d643ca80450372035c015810d004e05ca015c7150bae06942c881a3023607ca013c64313121ccc52b40218002005400385bb000a0c6c3ee87e10fae00f40109386804b001c2dd80588047001c2dd801702fd00860d1929e803f05440034001800e15240a88001002f060c0074001800e16ec0028017057a000400f818902fe05c48d380590181007e00b8001001e001c2c98005057a16ec0bf890f06aa4fea000c017001e001c2dd81b7017a00041a481090106012405380c10baa15540b2818902fe2d140108483105621b493785f50372007c32a82590421008600783490212029c04180c10baa001403d801f03ba49bc43987f70fce4fec3ca835502863b1200fc00f0692001c2dd8005063606e49fd80f106de097c03a8d371d320822000c0070b7600040c4817f010205c2000c0bd036e355400080070b7605c40bf8751031202f40db8d55002e0264002800f06fe03ec05a8555075a13cc0b28483105620c440c87d3012e0b6c12282431a4a09b410b839d198603040f580a1026100762a081d6802f001c2dd80f6801f01a4003400b83ca008c0f44007800e037c0058185000e026405680df011200140f780f91dba154c0ba400b800e064406f4007803a064400e800700160174002809902420af400b80c10636040c00781730d5a175c00f8d91004204ec012844b0a06157c09b859123160372012c015035e01e43f5402180ba1ab42eb801f1b22026409082bd0a021c4c447888700a1007e2a4884b036e04ec78a80fe801f001c007800b800e00740c8814d0042002c494813a80170084003801d0132048400280a703220abc08182bd0a5a007c2ac8183063a06e4005401f802e001c00e8099000a06441a4814d1cd20084468801f063606dc05e809f039607149914021802e0304003801d0132048400280a703220d240a68e6901ba040c15e817300561c5401085871b22061c15e87150b0e364435685d5232221a443a86270aaa0792010c017018205cc35680a70056007c003801d013204840028191020604ec0ab8549034606bc6c881690e8a1d6c1f0835510d211043eb93cf03a9007e00b80c1000e007404c8121014e06441a4814d1cd2037408185d5003e05cc01586ad1e1a4f8c01a8168803f00740c1801d032203fc0028719000e007404c812103220d240a682af057a0e3c494818d06aa04ec7798086803b001c00b9179003a029c0c98753003e01b4048401f800a030400e80a70132064c3a98da1057a0514044844b0baa141400f855f0cfe1644443888f0e2605cc0bc8f1501a9007e04480c108961aac35686d30da21b2c0b98647232a076c2c885a901e6455c5a286751c6d00760c9895d0182077c00280890896431444687fd0bae1ab404c8753003a03543938f1506aa406c0334007802e001c8bc80c10112064c2a68036803702640d64007832202640038005063601141c3801b002e03040c7810301ca2a3c10b801f004a060c07f80810042090c3e687c90fc21f5c441879521021a0c0098111015d008604080c103720b6c0108fc500010086096898902e6052c9238368803f040c00b80c1000a0d549c387f90f9e22241b481730e32007c0dc89890e6606345e790f902be43ba00fc2170486020402a40078306005c0c880c1000a039404c818f029a001c0b9836b01ba008410b814f02060c6c07f8081003e09e40d887e30fba0d541ad87cf11121f5c01282430482420434181bd03760a7c22484450225007e072810301fe020404c818f002602f40db85551aaa025a003c021002e006c0c880c1000a039404c818f057a1ab42eb83690dc6) (q (ReplayFast.packedGroup 5 0x2642aa80070e32029c2ea800b02c6078c2a980c7057a037c073816f0012085c4348861034a445c2c881e70b7d002e05380050016154c099800500021624035817080170004002858900d6002c2a981708017000c06080a722ce21a400280090aa60d42004c8830fae000c0608099000e1c6401980c680070004002858900d6001c2a48d130005001e004833f000e001400086b906ce059c2c4855500c63df415686fb1d323de44c0907f0419002600380050002060c0718007000200142c4806b0aaa00440538009001a0eb4005400d818203148c8400b800a152400380010aaa07240fd8009014e1624035801102e602d407b80d90025001e00580070d3e0002003c001000a1524007840702e6026404a80a7001219e4003804512ae39440f28139027e04f415e8d3320f6034a003c0050002025433c8009014e00442c4854902e602640fd858b009601ac07580d90052004c05e81d3000e003407781cb005a196437b8d110f0e0822009c171000a15240df8f450a0a05aa003c1d3000d00462a98004801f00142a48555026a0002006c1b70039002e2aa8004800f02f40594005800a02640634005800a0034003800b0ea24a8c0a68015031602a2002c005001a005a002c00f00220054006817f1b22004c00285030236172c78283551f7a1e8a002c00b02f60634007800d029a364400a8001000a011415e831b0022001c0da802f01ca006471a910b019e1d0c0d188d10d8604ec0b981fb0182140494c8368803314a40e28020800b0064007831b00220b5c0058001002a06440bf801304f2070c3ee87e5005e1f5c421800521a604ea00cc00b0322364200bd00f001f1d44003c00b0032004407c80db000202940a4800b013200540f78007069206d408d8ccf0c163b12003c0db013207bc15e801102ea005407c8001014a039c00380c1042e003c869813f002e046c6679470802f00bc0d181ed035e06943a2832f0ba2013a007c0070182029400080db002203e404c801502ea005c05380e703de0af441d88450fae211c00787e7270e00bc56c8355000a01143a2813f01ae164428080c8800f0004052800d01b6004407c8099002a05d400b80a701ce07bc00d883b001e001c2fb855880370264008817500020294869813f1dee001a00bc0e703de05bc3ca87e30fba1f9444487d70f56210c01990d31e0a0304003813e8023060c005400f8fae140c08d834f017500360c8800b801607340068235001602948bc8001002a1a9c007400d9426002c07c80a5002207340b6801b018245e400080890a9a140c76e813f002e036c00f800c8037002c0738011014a284c0b6801b014e) (ReplayFast.packedGroup 0 0x82cf000900060028007000215a48c28001000a162403580030182)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35915 : (runProg 6 (evenMask 217) (s35915,get4 s35915 0) p35915).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H3_R1_H4_R1.H3 := by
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2846 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2883 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2886 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2887 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2895 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2896 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2898 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2901 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3078 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3187 := (m.upC 61 0 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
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
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [2] 1 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4685 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 20] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  intro h64 h76 h80 h84 h108 h120 h124 h127
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u75 := (R u108 (R u80 (R u76 Z579 76) 80) 108)
  have u74 := (R u108 (R u80 (R u76 Z585 76) 80) 108)
  have u68 := (R u108 (R u80 (R u76 Z590 76) 80) 108)
  have u92 := (R u108 (R u80 (R u76 Z591 76) 80) 108)
  have u16 := (R u80 Z758 80)
  have u20 := (R u84 Z970 84)
  have u44 := (R u108 Z2242 108)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u64 (R u62 Z3179 62) 64)
  have u58 := (R u64 (R u62 Z3184 62) 64)
  have u54 := (R u64 (R u62 Z3185 62) 64)
  have u46 := (R u64 (R u62 Z3186 62) 64)
  have u30 := (R u64 (R u62 Z3187 62) 64)
  have u63 := (R u127 Z3211 127)
  have u128 := (R u64 Z3264 64)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s35915 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3609,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u84 Z1000 84),(R Z5045 u124 124),(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨Z1808,(R Z6030 u74 74),Z1808,Z1808⟩,⟨Z2592,Z7599,Z2592,Z2592⟩⟩,⟨⟨Z267,Z3800,Z267,Z267⟩,⟨(R u71 Z1158 71),(R Z5405 u120 120),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z6558 u92 92),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,(R (R Z2741 u54 54) u61 61)⟩,⟨⟨(R Z464 u12 12),(R Z4307 u124 124),(R Z464 u12 12),(R Z464 u12 12)⟩,⟨(R (R Z1388 u75 75) u92 92),(R (R Z5584 u120 120) u124 124),(R (R Z1388 u75 75) u92 92),(R (R Z1388 u75 75) u92 92)⟩,⟨(R u57 Z2086 57),(R Z6894 u74 74),(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u121 Z2963 121)⟩,⟨⟨(R u80 (R u76 Z795 76) 80),Z4650,(R u80 (R u76 Z795 76) 80),(R u80 (R u76 Z795 76) 80)⟩,⟨Z1611,(R (R Z5750 u120 120) u124 124),Z1611,Z1611⟩,⟨(R u126 Z2384 126),(R Z7202 u75 75),(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3384⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3663,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1053,(R Z5274 u120 120),Z1053,Z1053⟩,⟨Z1837,(R Z6182 u75 75),Z1837,Z1837⟩,⟨Z2629,(R Z7651 u92 92),Z2629,Z2629⟩⟩,⟨⟨(R u7 Z305 7),Z3835,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R Z1203 u20 20),Z5437,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z1974,Z6702,Z1974,Z1974⟩,(R u126 Z2807 126)⟩,⟨⟨Z620,(R Z4412 u120 120),Z620,Z620⟩,⟨(R (R Z1469 u30 30) u61 61),Z5632,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),(R Z6949 u92 92),(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,(R u121 Z3059 121)⟩,⟨⟨(R u1 Z827 1),(R Z4687 u124 124),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u65 Z1698 65),(R Z5794 u124 124),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2429,(R Z7265 u75 75),Z2429,Z2429⟩,Z3445⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3712,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R Z1100 u30 30) u54 54),Z5320,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z1871,Z6378,Z1871,Z1871⟩,⟨Z2656,(R Z7739 u92 92),Z2656,Z2656⟩⟩,⟨⟨(R u71 Z326 71),Z3931,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u57 Z1248 57),(R Z5478 u120 120),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u71 Z2012 71),(R Z6811 u68 68),(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R u127 Z2865 127)⟩,⟨⟨Z652,(R Z4464 u124 124),Z652,Z652⟩,⟨(R u126 Z1533 126),(R Z5677 u120 120),(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨Z2232,(R Z6992 u92 92),Z2232,Z2232⟩,(R (R u127 (R Z3258 u125 125) 127) u128 128)⟩,⟨⟨Z884,(R Z4949 u120 120),Z884,Z884⟩,⟨Z1741,(R Z5840 u120 120),Z1741,Z1741⟩,⟨(R u80 Z2484 80),(R Z7355 u92 92),(R u80 Z2484 80),(R u80 Z2484 80)⟩,Z3517⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3758,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1124,Z5358,Z1124,Z1124⟩,⟨Z1908,Z6466,Z1908,Z1908⟩,⟨Z2674,(R Z7768 u92 92),Z2674,Z2674⟩⟩,⟨⟨(R u71 Z363 71),Z4231,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R Z1313 u30 30) u58 58),Z5527,(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨Z2053,(R Z6856 u68 68),Z2053,Z2053⟩,(R u57 Z2939 57)⟩,⟨⟨(R u7 Z722 7),Z4564,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1576 u63 63),(R Z5703 u124 124),(R Z1576 u63 63),(R Z1576 u63 63)⟩,⟨(R (R Z2318 u46 46) u61 61),(R (R (R Z7043 u74 74) u75 75) u92 92),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3323⟩,⟨⟨Z917,(R Z4999 u120 120),Z917,Z917⟩,⟨Z1764,(R Z5954 u68 68),Z1764,Z1764⟩,⟨(R u121 Z2542 121),(R Z7529 u92 92),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3566⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3633,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R u84 Z1018 84) u92 92),(R (R Z5054 u120 120) u124 124),(R (R u84 Z1018 84) u92 92),(R (R u84 Z1018 84) u92 92)⟩,⟨Z1816,Z6058,Z1816,Z1816⟩,⟨Z2605,Z7610,Z2605,Z2605⟩⟩,⟨⟨Z287,Z3806,Z287,Z287⟩,⟨(R u71 Z1167 71),(R Z5412 u120 120),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z1955,Z6594,Z1955,Z1955⟩,Z2755⟩,⟨⟨(R Z515 u12 12),Z4342,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R (R Z1392 u75 75) u92 92),Z5603,(R (R Z1392 u75 75) u92 92),(R (R Z1392 u75 75) u92 92)⟩,⟨(R u121 Z2115 121),(R Z6899 u74 74),(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R u126 (R u121 Z2998 121) 126)⟩,⟨⟨(R u80 Z799 80),Z4659,(R u80 Z799 80),(R u80 Z799 80)⟩,⟨(R u80 Z1635 80),(R Z5766 u124 124),(R u80 Z1635 80),(R u80 Z1635 80)⟩,⟨(R u126 Z2391 126),(R Z7221 u75 75),(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3390⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3672,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1067,(R Z5290 u124 124),Z1067,Z1067⟩,⟨(R Z1844 u44 44),(R Z6214 u75 75),(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨Z2635,(R Z7690 u92 92),Z2635,Z2635⟩⟩,⟨⟨(R u7 Z312 7),Z3841,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R u84 Z1209 84),Z5444,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u7 Z1981 7),(R Z6725 u68 68),(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R Z2821 u120 120)⟩,⟨⟨Z629,Z4422,Z629,Z629⟩,⟨Z1475,(R Z5640 u120 120),Z1475,Z1475⟩,⟨(R u108 Z2173 108),(R Z6961 u92 92),(R u108 Z2173 108),(R u108 Z2173 108)⟩,(R (R Z3095 u44 44) u58 58)⟩,⟨⟨(R u65 Z845 65),(R Z4703 u124 124),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u65 Z1704 65),(R Z5805 u124 124),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u127 Z2437 127),Z7308,(R u127 Z2437 127),(R u127 Z2437 127)⟩,Z3455⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3718,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1104,(R Z5337 u120 120),Z1104,Z1104⟩,⟨Z1877,Z6398,Z1877,Z1877⟩,⟨Z2660,(R Z7743 u92 92),Z2660,Z2660⟩⟩,⟨⟨(R u71 Z330 71),Z4096,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u121 Z1271 121),(R Z5491 u120 120),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u71 Z2019 71),(R (R Z6829 u68 68) u92 92),(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R Z2874 u120 120)⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z4503 u120 120),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u126 Z1541 126),Z5687,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u108 (R u76 Z2272 76) 108),(R Z6996 u92 92),(R u108 (R u76 Z2272 76) 108),(R u108 (R u76 Z2272 76) 108)⟩,(R u127 (R Z3263 u125 125) 127)⟩,⟨⟨(R u84 Z892 84),Z4954,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1750,(R Z5847 u120 120),Z1750,Z1750⟩,⟨(R u108 Z2491 108),Z7375,(R u108 Z2491 108),(R u108 Z2491 108)⟩,Z3527⟩⟩,⟨⟨⟨Z194,Z3775,Z194,Z194⟩,⟨Z1128,(R Z5371 u124 124),Z1128,Z1128⟩,⟨Z1919,(R Z6494 u92 92),Z1919,Z1919⟩,⟨Z2683,Z7810,Z2683,Z2683⟩⟩,⟨⟨(R u71 Z370 71),(R Z4244 u120 120),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R (R Z1338 u74 74) u92 92),(R Z5540 u124 124),(R (R Z1338 u74 74) u92 92),(R (R Z1338 u74 74) u92 92)⟩,⟨Z2061,(R Z6867 u68 68),Z2061,Z2061⟩,(R u57 Z2946 57)⟩,⟨⟨(R u80 (R u71 Z733 71) 80),(R Z4580 u120 120),(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,⟨Z1584,(R Z5723 u124 124),Z1584,Z1584⟩,⟨Z2330,(R (R Z7118 u74 74) u92 92),Z2330,Z2330⟩,Z3337⟩,⟨⟨(R Z941 u20 20),Z5014,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1779,(R Z5978 u68 68),Z1779,Z1779⟩,⟨(R u121 Z2550 121),Z7547,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3572⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3647,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R (R u84 (R Z1022 u68 68) 84) u92 92),Z5216,(R (R u84 (R Z1022 u68 68) 84) u92 92),(R (R u84 (R Z1022 u68 68) 84) u92 92)⟩,⟨Z1821,Z6082,Z1821,Z1821⟩,⟨Z2611,Z7630,Z2611,Z2611⟩⟩,⟨⟨Z293,Z3821,Z293,Z293⟩,⟨(R u71 Z1174 71),(R Z5428 u120 120),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z1962,Z6626,Z1962,Z1962⟩,Z2764⟩,⟨⟨Z599,(R Z4362 u124 124),Z599,Z599⟩,⟨Z1401,(R Z5614 u120 120),Z1401,Z1401⟩,⟨(R u121 Z2123 121),(R (R Z6907 u75 75) u92 92),(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u57 Z3022 57)⟩,⟨⟨(R u80 (R u76 Z803 76) 80),(R Z4665 u124 124),(R u80 (R u76 Z803 76) 80),(R u80 (R u76 Z803 76) 80)⟩,⟨Z1659,(R Z5776 u120 120),Z1659,Z1659⟩,⟨Z2401,(R (R Z7250 u75 75) u92 92),Z2401,Z2401⟩,Z3422⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3679,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1074,(R Z5304 u120 120),Z1074,Z1074⟩,⟨(R u108 Z1849 108),Z6286,(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨Z2643,Z7705,Z2643,Z2643⟩⟩,⟨⟨(R u7 Z317 7),Z3861,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u84 Z1220 84),(R Z5452 u124 124),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u7 Z1990 7),(R (R Z6757 u68 68) u75 75),(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z2838⟩,⟨⟨Z638,Z4443,Z638,Z638⟩,⟨Z1487,(R Z5647 u120 120),Z1487,Z1487⟩,⟨Z2207,Z6975,Z2207,Z2207⟩,(R u126 Z3207 126)⟩,⟨⟨(R u65 Z853 65),(R Z4715 u124 124),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1723,(R Z5812 u124 124),Z1723,Z1723⟩,⟨(R u127 Z2441 127),(R Z7322 u92 92),(R u127 Z2441 127),(R u127 Z2441 127)⟩,Z3489⟩⟩,⟨⟨⟨Z88,Z3735,Z88,Z88⟩,⟨Z1110,Z5343,Z1110,Z1110⟩,⟨Z1895,Z6418,Z1895,Z1895⟩,⟨Z2664,(R Z7752 u92 92),Z2664,Z2664⟩⟩,⟨⟨Z334,(R Z4116 u124 124),Z334,Z334⟩,⟨(R u121 Z1279 121),(R Z5497 u124 124),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2024,(R (R Z6839 u68 68) u92 92),Z2024,Z2024⟩,(R u64 Z2886 64)⟩,⟨⟨(R u80 Z682 80),(R Z4508 u124 124),(R u80 Z682 80),(R u80 Z682 80)⟩,⟨(R u126 Z1546 126),Z5693,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u108 Z2279 108),Z7003,(R u108 Z2279 108),(R u108 Z2279 108)⟩,(R u64 (R u62 Z3278 62) 64)⟩,⟨⟨(R u84 Z902 84),(R Z4963 u120 120),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1756,(R Z5855 u124 124),Z1756,Z1756⟩,⟨Z2507,(R Z7502 u92 92),Z2507,Z2507⟩,Z3533⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3782,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1137 7),Z5384,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z1923,Z6514,Z1923,Z1923⟩,⟨Z2695,Z7848,Z2695,Z2695⟩⟩,⟨⟨(R u1 Z398 1),Z4260,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1347,(R Z5564 u124 124),Z1347,Z1347⟩,⟨Z2074,(R Z6885 u74 74),Z2074,Z2074⟩,(R u121 Z2951 121)⟩,⟨⟨(R u71 Z746 71),(R Z4611 u120 120),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u127 Z1589 127),(R Z5736 u124 124),(R u127 Z1589 127),(R u127 Z1589 127)⟩,⟨(R Z2342 u125 125),(R Z7146 u74 74),(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3355⟩,⟨⟨(R u84 Z945 84),(R Z5026 u120 120),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1791,(R Z5994 u68 68),Z1791,Z1791⟩,⟨Z2563,(R Z7588 u92 92),Z2563,Z2563⟩,Z3585⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3654,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1044,(R Z5244 u120 120),Z1044,Z1044⟩,⟨Z1828,(R Z6142 u74 74),Z1828,Z1828⟩,⟨Z2619,(R Z7643 u92 92),Z2619,Z2619⟩⟩,⟨⟨Z297,Z3827,Z297,Z297⟩,⟨Z1186,Z5433,Z1186,Z1186⟩,⟨Z1969,Z6654,Z1969,Z1969⟩,(R Z2770 u125 125)⟩,⟨⟨Z606,Z4398,Z606,Z606⟩,⟨(R (R Z1420 u12 12) u20 20),(R Z5623 u124 124),(R (R Z1420 u12 12) u20 20),(R (R Z1420 u12 12) u20 20)⟩,⟨Z2131,(R Z6922 u92 92),Z2131,Z2131⟩,(R u127 (R u121 Z3055 121) 127)⟩,⟨⟨(R u1 Z814 1),Z4679,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u65 Z1689 65),(R Z5783 u120 120),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2412,(R (R Z7255 u75 75) u92 92),Z2412,Z2412⟩,Z3428⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3696,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1079,Z5316,Z1079,Z1079⟩,⟨Z1856,(R Z6362 u92 92),Z1856,Z1856⟩,⟨Z2649,(R Z7734 u92 92),Z2649,Z2649⟩⟩,⟨⟨(R u71 Z321 71),Z3868,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1235,(R Z5470 u120 120),Z1235,Z1235⟩,⟨(R u7 Z1996 7),(R Z6799 u68 68),(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R Z2849 u63 63)⟩,⟨⟨Z647,(R Z4460 u120 120),Z647,Z647⟩,⟨(R Z1497 u125 125),(R Z5661 u124 124),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R u108 Z2217 108),Z6980,(R u108 Z2217 108),(R u108 Z2217 108)⟩,(R u127 Z3254 127)⟩,⟨⟨Z864,(R (R Z4724 u120 120) u124 124),Z864,Z864⟩,⟨Z1731,(R Z5826 u124 124),Z1731,Z1731⟩,⟨Z2449,Z7337,Z2449,Z2449⟩,Z3501⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3741,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1118,(R Z5349 u120 120),Z1118,Z1118⟩,⟨Z1900,Z6446,Z1900,Z1900⟩,⟨Z2668,(R Z7760 u92 92),Z2668,Z2668⟩⟩,⟨⟨(R u7 Z340 7),Z4216,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1290,(R Z5504 u124 124),Z1290,Z1290⟩,⟨Z2044,(R (R Z6843 u68 68) u92 92),Z2044,Z2044⟩,(R u64 Z2896 64)⟩,⟨⟨Z705,(R Z4544 u120 120),Z705,Z705⟩,⟨Z1556,Z5698,Z1556,Z1556⟩,⟨(R (R u108 Z2289 108) u124 124),Z7017,(R (R u108 Z2289 108) u124 124),(R (R u108 Z2289 108) u124 124)⟩,Z3318⟩,⟨⟨(R u84 Z906 84),Z4985,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1760,(R Z5863 u120 120),Z1760,Z1760⟩,⟨(R u57 Z2521 57),Z7520,(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3547⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z3787,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1145 7),(R Z5395 u124 124),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z1931,(R Z6538 u92 92),Z1931,Z1931⟩,(R (R Z2713 u120 120) u124 124)⟩,⟨⟨(R (R Z436 u74 74) u75 75),Z4288,(R (R Z436 u74 74) u75 75),(R (R Z436 u74 74) u75 75)⟩,⟨Z1363,(R Z5574 u120 120),Z1363,Z1363⟩,⟨(R Z2080 u120 120),(R Z6890 u74 74),(R Z2080 u120 120),(R Z2080 u120 120)⟩,(R u121 Z2956 121)⟩,⟨⟨(R u80 Z788 80),(R Z4639 u120 120),(R u80 Z788 80),(R u80 Z788 80)⟩,⟨(R u127 Z1597 127),(R Z5744 u120 120),(R u127 Z1597 127),(R u127 Z1597 127)⟩,⟨(R Z2347 u125 125),(R Z7158 u74 74),(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3373⟩,⟨⟨(R u84 Z952 84),(R Z5039 u120 120),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1797,(R Z6010 u68 68),Z1797,Z1797⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z7592 u92 92),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3594⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3613,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u84 Z1003 84),(R Z5048 u120 120),(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨Z1813,Z6046,Z1813,Z1813⟩,⟨Z2596,Z7603,Z2596,Z2596⟩⟩,⟨⟨Z268,Z3801,Z268,Z268⟩,⟨(R u71 Z1161 71),(R Z5406 u124 124),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R (R Z1950 u46 46) u54 54),(R Z6562 u92 92),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,(R (R Z2743 u54 54) u61 61)⟩,⟨⟨Z509,(R Z4308 u124 124),Z509,Z509⟩,⟨(R Z1389 u92 92),(R Z5595 u120 120),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R u57 Z2089 57),(R Z6895 u74 74),(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R (R u121 Z2964 121) u125 125)⟩,⟨⟨(R u80 (R u76 Z796 76) 80),Z4651,(R u80 (R u76 Z796 76) 80),(R u80 (R u76 Z796 76) 80)⟩,⟨(R u64 Z1615 64),Z5754,(R u64 Z1615 64),(R u64 Z1615 64)⟩,⟨(R u126 Z2386 126),(R (R Z7205 u75 75) u92 92),(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3385⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3665,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1056,(R Z5275 u124 124),Z1056,Z1056⟩,⟨(R Z1839 u44 44),(R Z6190 u75 75),(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨Z2632,Z7676,Z2632,Z2632⟩⟩,⟨⟨(R u7 Z306 7),Z3837,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R Z1205 u20 20),Z5438,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z1975,Z6710,Z1975,Z1975⟩,(R u126 Z2815 126)⟩,⟨⟨Z621,(R Z4414 u124 124),Z621,Z621⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5635 u120 120),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R (R Z2161 u46 46) u58 58),Z6950,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,(R u121 Z3060 121)⟩,⟨⟨(R u1 Z828 1),(R Z4688 u124 124),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R u65 Z1700 65),(R Z5799 u120 120),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u127 Z2430 127),(R Z7267 u75 75),(R u127 Z2430 127),(R u127 Z2430 127)⟩,Z3451⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3713,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z1101 u30 30) u54 54),Z5322,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z1873,Z6382,Z1873,Z1873⟩,⟨Z2657,(R Z7740 u92 92),Z2657,Z2657⟩⟩,⟨⟨(R u71 Z327 71),Z3939,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u121 Z1265 121),(R Z5479 u124 124),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u71 Z2013 71),(R Z6813 u68 68),(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R u127 Z2866 127)⟩,⟨⟨Z657,Z4487,Z657,Z657⟩,⟨(R u126 Z1535 126),(R Z5678 u124 124),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R Z2241 u75 75),(R Z6993 u92 92),(R Z2241 u75 75),(R Z2241 u75 75)⟩,(R (R u127 (R Z3259 u125 125) 127) u128 128)⟩,⟨⟨(R Z885 u20 20),(R Z4950 u124 124),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1743,(R Z5841 u124 124),Z1743,Z1743⟩,⟨(R u108 Z2485 108),(R Z7357 u92 92),(R u108 Z2485 108),(R u108 Z2485 108)⟩,Z3519⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3760,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1125,(R Z5360 u120 120),Z1125,Z1125⟩,⟨Z1909,Z6474,Z1909,Z1909⟩,⟨Z2677,Z7789,Z2677,Z2677⟩⟩,⟨⟨(R u71 Z364 71),Z4232,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R (R Z1314 u30 30) u58 58),(R Z5529 u120 120),(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨Z2055,(R Z6858 u68 68),Z2055,Z2055⟩,(R u57 Z2940 57)⟩,⟨⟨(R u7 Z723 7),Z4567,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1579 u63 63),(R (R Z5705 u120 120) u124 124),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z7061 u74 74),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3326⟩,⟨⟨Z935,(R Z5000 u124 124),Z935,Z935⟩,⟨Z1765,(R (R Z5958 u68 68) u74 74),Z1765,Z1765⟩,⟨(R u121 Z2544 121),(R Z7530 u92 92),(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3568⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3642,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u84 (R Z1019 u68 68) 84),Z5202,(R u84 (R Z1019 u68 68) 84),(R u84 (R Z1019 u68 68) 84)⟩,⟨Z1817,(R Z6062 u92 92),Z1817,Z1817⟩,⟨Z2607,Z7613,Z2607,Z2607⟩⟩,⟨⟨Z289,Z3808,Z289,Z289⟩,⟨(R u71 Z1169 71),(R Z5413 u124 124),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z1956,Z6602,Z1956,Z1956⟩,Z2757⟩,⟨⟨(R Z517 u12 12),(R Z4358 u120 120),(R Z517 u12 12),(R Z517 u12 12)⟩,⟨(R Z1393 u75 75),(R Z5605 u120 120),(R Z1393 u75 75),(R Z1393 u75 75)⟩,⟨(R u121 Z2117 121),(R Z6900 u74 74),(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3018⟩,⟨⟨(R u80 Z800 80),(R Z4662 u120 120),(R u80 Z800 80),(R u80 Z800 80)⟩,⟨(R u80 Z1640 80),(R Z5771 u120 120),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u126 Z2393 126),(R Z7225 u75 75),(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3410⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3674,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1070,(R Z5295 u120 120),Z1070,Z1070⟩,⟨Z1845,(R Z6226 u75 75),Z1845,Z1845⟩,⟨Z2637,(R Z7692 u92 92),Z2637,Z2637⟩⟩,⟨⟨(R u7 Z314 7),Z3854,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1210,Z5445,Z1210,Z1210⟩,⟨(R u7 Z1984 7),(R (R (R Z6738 u68 68) u74 74) u92 92),(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z2825⟩,⟨⟨Z631,Z4423,Z631,Z631⟩,⟨Z1476,(R Z5641 u124 124),Z1476,Z1476⟩,⟨(R Z2187 u74 74),Z6965,(R Z2187 u74 74),(R Z2187 u74 74)⟩,(R u126 Z3204 126)⟩,⟨⟨(R u65 Z847 65),(R Z4704 u124 124),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1706,(R Z5808 u120 120),Z1706,Z1706⟩,⟨Z2438,(R Z7310 u92 92),Z2438,Z2438⟩,Z3456⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3719,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1105,(R Z5338 u124 124),Z1105,Z1105⟩,⟨Z1879,Z6406,Z1879,Z1879⟩,⟨Z2661,(R Z7746 u92 92),Z2661,Z2661⟩⟩,⟨⟨(R u71 Z331 71),(R Z4111 u120 120),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u121 Z1274 121),(R Z5492 u124 124),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u71 Z2021 71),(R Z6831 u68 68),(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R u64 Z2883 64)⟩,⟨⟨(R (R (R Z678 u16 16) u30 30) u46 46),(R Z4504 u120 120),(R (R (R Z678 u16 16) u30 30) u46 46),(R (R (R Z678 u16 16) u30 30) u46 46)⟩,⟨(R u126 Z1542 126),Z5688,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u108 Z2273 108),(R Z6999 u92 92),(R u108 Z2273 108),(R u108 Z2273 108)⟩,(R u64 (R u62 Z3275 62) 64)⟩,⟨⟨(R u84 Z894 84),Z4956,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1752,(R Z5848 u124 124),Z1752,Z1752⟩,⟨(R u108 (R u80 Z2493 80) 108),Z7381,(R u108 (R u80 Z2493 80) 108),(R u108 (R u80 Z2493 80) 108)⟩,Z3528⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3776,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1129,(R Z5379 u120 120),Z1129,Z1129⟩,⟨Z1920,Z6502,Z1920,Z1920⟩,⟨(R Z2689 u20 20),Z7817,(R Z2689 u20 20),(R Z2689 u20 20)⟩⟩,⟨⟨Z387,(R Z4247 u124 124),Z387,Z387⟩,⟨(R (R Z1340 u74 74) u92 92),(R Z5549 u124 124),(R (R Z1340 u74 74) u92 92),(R (R Z1340 u74 74) u92 92)⟩,⟨Z2067,(R Z6872 u68 68),Z2067,Z2067⟩,(R u57 Z2947 57)⟩,⟨⟨(R u80 (R u71 Z739 71) 80),(R Z4583 u124 124),(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,⟨Z1585,(R Z5729 u120 120),Z1585,Z1585⟩,⟨Z2332,(R (R Z7130 u74 74) u92 92),Z2332,Z2332⟩,Z3351⟩,⟨⟨(R Z942 u20 20),(R Z5018 u120 120),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1787,(R Z5982 u68 68),Z1787,Z1787⟩,⟨(R u121 Z2551 121),Z7554,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3574⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3649,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1023,(R Z5219 u120 120),Z1023,Z1023⟩,⟨Z1822,Z6094,Z1822,Z1822⟩,⟨Z2612,(R Z7633 u92 92),Z2612,Z2612⟩⟩,⟨⟨Z294,Z3823,Z294,Z294⟩,⟨(R u71 Z1175 71),(R Z5429 u124 124),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z1963,Z6634,Z1963,Z1963⟩,(R Z2766 u125 125)⟩,⟨⟨Z602,(R Z4364 u124 124),Z602,Z602⟩,⟨Z1407,(R Z5615 u124 124),Z1407,Z1407⟩,⟨(R u121 Z2125 121),(R Z6911 u75 75),(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u57 Z3032 57)⟩,⟨⟨(R u80 Z804 80),(R Z4666 u124 124),(R u80 Z804 80),(R u80 Z804 80)⟩,⟨(R u1 Z1663 1),(R Z5777 u124 124),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2402,(R (R Z7251 u75 75) u92 92),Z2402,Z2402⟩,Z3424⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3689,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1075,(R Z5308 u124 124),Z1075,Z1075⟩,⟨Z1850,Z6350,Z1850,Z1850⟩,⟨Z2645,Z7707,Z2645,Z2645⟩⟩,⟨⟨(R u71 Z318 71),Z3862,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1222,(R Z5461 u120 120),Z1222,Z1222⟩,⟨(R u7 Z1992 7),(R (R Z6759 u68 68) u75 75),(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R Z2846 u63 63)⟩,⟨⟨Z641,Z4447,Z641,Z641⟩,⟨Z1490,(R Z5648 u124 124),Z1490,Z1490⟩,⟨(R Z2210 u44 44),Z6976,(R Z2210 u44 44),(R Z2210 u44 44)⟩,(R u126 Z3208 126)⟩,⟨⟨(R u65 Z854 65),(R Z4716 u124 124),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1724,(R (R Z5814 u120 120) u124 124),Z1724,Z1724⟩,⟨(R u127 Z2443 127),Z7332,(R u127 Z2443 127),(R u127 Z2443 127)⟩,Z3495⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3737,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1112,Z5344,Z1112,Z1112⟩,⟨Z1897,Z6422,Z1897,Z1897⟩,⟨Z2665,(R Z7753 u92 92),Z2665,Z2665⟩⟩,⟨⟨(R u7 Z335 7),Z4203,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u121 Z1280 121),(R Z5500 u120 120),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2030,(R (R Z6840 u68 68) u92 92),Z2030,Z2030⟩,(R u64 Z2887 64)⟩,⟨⟨(R u80 Z692 80),Z4531,(R u80 Z692 80),(R u80 Z692 80)⟩,⟨Z1547,Z5694,Z1547,Z1547⟩,⟨(R u108 (R u76 Z2281 76) 108),Z7011,(R u108 (R u76 Z2281 76) 108),(R u108 (R u76 Z2281 76) 108)⟩,(R u64 (R u62 Z3279 62) 64)⟩,⟨⟨(R u84 Z903 84),(R Z4964 u124 124),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1757,(R Z5857 u120 120),Z1757,Z1757⟩,⟨(R u57 Z2509 57),Z7506,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3534⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z3783,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1139 7),Z5385,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z1924,Z6526,Z1924,Z1924⟩,(R u84 Z2696 84)⟩,⟨⟨Z410,Z4262,Z410,Z410⟩,⟨Z1349,Z5567,Z1349,Z1349⟩,⟨(R Z2077 u120 120),(R Z6887 u74 74),(R Z2077 u120 120),(R Z2077 u120 120)⟩,(R u121 Z2952 121)⟩,⟨⟨(R u71 Z751 71),(R Z4612 u120 120),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u127 Z1592 127),Z5738,(R u127 Z1592 127),(R u127 Z1592 127)⟩,⟨(R Z2344 u125 125),(R Z7147 u74 74),(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3357⟩,⟨⟨(R u84 Z947 84),(R Z5027 u124 124),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1792,(R Z5998 u68 68),Z1792,Z1792⟩,⟨Z2576,(R Z7589 u92 92),Z2576,Z2576⟩,Z3589⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3656,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1046,(R Z5245 u124 124),Z1046,Z1046⟩,⟨Z1830,(R Z6150 u74 74),Z1830,Z1830⟩,⟨Z2620,(R Z7645 u92 92),Z2620,Z2620⟩⟩,⟨⟨Z298,Z3829,Z298,Z298⟩,⟨Z1196,Z5434,Z1196,Z1196⟩,⟨Z1971,Z6666,Z1971,Z1971⟩,(R Z2771 u125 125)⟩,⟨⟨Z609,Z4399,Z609,Z609⟩,⟨Z1447,Z5626,Z1447,Z1447⟩,⟨Z2136,Z6925,Z2136,Z2136⟩,(R u127 (R u121 Z3056 121) 127)⟩,⟨⟨(R u1 Z817 1),(R Z4683 u120 120),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u65 Z1692 65),(R Z5784 u124 124),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2414,(R (R Z7256 u75 75) u92 92),Z2414,Z2414⟩,Z3430⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3707,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1082,Z5317,Z1082,Z1082⟩,⟨(R u108 Z1858 108),Z6366,(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨Z2651,(R Z7735 u92 92),Z2651,Z2651⟩⟩,⟨⟨(R u71 Z322 71),Z3875,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u57 Z1239 57),(R Z5471 u124 124),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u7 Z1997 7),(R Z6801 u68 68),(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R Z2850 u63 63)⟩,⟨⟨Z649,(R Z4461 u124 124),Z649,Z649⟩,⟨(R Z1498 u125 125),Z5667,(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R u108 Z2220 108),(R Z6982 u92 92),(R u108 Z2220 108),(R u108 Z2220 108)⟩,(R u127 Z3255 127)⟩,⟨⟨Z869,(R Z4934 u120 120),Z869,Z869⟩,⟨Z1734,(R Z5829 u120 120),Z1734,Z1734⟩,⟨Z2454,Z7341,Z2454,Z2454⟩,Z3503⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3750,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1119,(R Z5350 u124 124),Z1119,Z1119⟩,⟨Z1902,Z6450,Z1902,Z1902⟩,⟨Z2669,(R Z7761 u92 92),Z2669,Z2669⟩⟩,⟨⟨(R u7 Z341 7),Z4220,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1302,(R (R Z5506 u120 120) u124 124),Z1302,Z1302⟩,⟨Z2047,(R (R Z6845 u68 68) u92 92),Z2047,Z2047⟩,Z2897⟩,⟨⟨(R u7 Z716 7),(R Z4547 u124 124),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1564,(R Z5699 u120 120),Z1564,Z1564⟩,⟨Z2295,Z7022,Z2295,Z2295⟩,Z3319⟩,⟨⟨Z908,(R Z4988 u120 120),Z908,Z908⟩,⟨Z1761,(R Z5864 u124 124),Z1761,Z1761⟩,⟨(R u121 Z2535 121),(R Z7522 u92 92),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3550⟩⟩,⟨⟨⟨Z247,Z3789,Z247,Z247⟩,⟨(R u7 Z1146 7),(R Z5400 u120 120),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z1937,(R Z6542 u92 92),Z1937,Z1937⟩,Z2719⟩,⟨⟨Z457,(R Z4303 u120 120),Z457,Z457⟩,⟨Z1364,(R Z5575 u124 124),Z1364,Z1364⟩,⟨(R Z2081 u120 120),(R (R Z6891 u74 74) u92 92),(R Z2081 u120 120),(R Z2081 u120 120)⟩,(R u121 Z2957 121)⟩,⟨⟨(R u80 (R u76 Z790 76) 80),(R Z4640 u120 120),(R u80 (R u76 Z790 76) 80),(R u80 (R u76 Z790 76) 80)⟩,⟨(R u127 Z1598 127),(R Z5745 u124 124),(R u127 Z1598 127),(R u127 Z1598 127)⟩,⟨(R u126 Z2377 126),(R Z7165 u74 74),(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3375⟩,⟨⟨Z958,(R Z5040 u124 124),Z958,Z958⟩,⟨Z1799,(R Z6018 u68 68),Z1799,Z1799⟩,⟨(R (R Z2586 u54 54) u58 58),(R Z7594 u92 92),(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3620,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u84 Z1009 84),(R Z5049 u124 124),(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨Z1814,Z6050,Z1814,Z1814⟩,⟨Z2598,Z7605,Z2598,Z2598⟩⟩,⟨⟨Z269,Z3803,Z269,Z269⟩,⟨(R u71 Z1163 71),(R Z5409 u120 120),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z1951,(R Z6566 u92 92),Z1951,Z1951⟩,(R (R Z2744 u54 54) u61 61)⟩,⟨⟨Z512,Z4318,Z512,Z512⟩,⟨(R (R Z1390 u75 75) u92 92),(R Z5596 u124 124),(R (R Z1390 u75 75) u92 92),(R (R Z1390 u75 75) u92 92)⟩,⟨(R u57 Z2095 57),(R Z6896 u74 74),(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u126 (R u121 Z2996 121) 126)⟩,⟨⟨(R u80 (R u76 Z797 76) 80),Z4652,(R u80 (R u76 Z797 76) 80),(R u80 (R u76 Z797 76) 80)⟩,⟨(R u64 Z1624 64),(R Z5758 u120 120),(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨(R u126 Z2388 126),(R Z7206 u75 75),(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3386⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3670,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1058,(R Z5282 u120 120),Z1058,Z1058⟩,⟨(R Z1840 u44 44),(R (R Z6194 u75 75) u92 92),(R Z1840 u44 44),(R Z1840 u44 44)⟩,⟨Z2633,(R Z7688 u92 92),Z2633,Z2633⟩⟩,⟨⟨(R u7 Z308 7),Z3839,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R Z1207 u20 20),(R Z5440 u120 120),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z1976,(R (R Z6713 u68 68) u74 74),Z1976,Z1976⟩,(R u126 Z2816 126)⟩,⟨⟨Z625,(R Z4415 u124 124),Z625,Z625⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z5636 u124 124),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),Z6954,(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,(R u64 Z3078 64)⟩,⟨⟨(R u65 Z840 65),(R Z4699 u120 120),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u65 Z1701 65),(R Z5800 u124 124),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u127 Z2433 127),(R Z7273 u75 75),(R u127 Z2433 127),(R u127 Z2433 127)⟩,Z3452⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3715,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z5324 u120 120),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z1874,Z6390,Z1874,Z1874⟩,⟨Z2658,(R Z7741 u92 92),Z2658,Z2658⟩⟩,⟨⟨(R u71 Z328 71),Z4072,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u121 Z1268 121),(R Z5485 u120 120),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u71 Z2016 71),(R (R Z6819 u68 68) u92 92),(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u127 Z2868 127)⟩,⟨⟨(R (R (R Z675 u16 16) u30 30) u46 46),Z4492,(R (R (R Z675 u16 16) u30 30) u46 46),(R (R (R Z675 u16 16) u30 30) u46 46)⟩,⟨(R u126 Z1536 126),(R Z5684 u120 120),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R u108 Z2269 108),(R Z6994 u92 92),(R u108 Z2269 108),(R u108 Z2269 108)⟩,(R (R u127 (R Z3260 u125 125) 127) u128 128)⟩,⟨⟨(R Z887 u20 20),Z4952,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1744,(R Z5844 u120 120),Z1744,Z1744⟩,⟨(R u108 (R u80 Z2487 80) 108),(R Z7359 u92 92),(R u108 (R u80 Z2487 80) 108),(R u108 (R u80 Z2487 80) 108)⟩,Z3521⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),Z3761,(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,⟨Z1126,(R Z5361 u124 124),Z1126,Z1126⟩,⟨Z1911,Z6486,Z1911,Z1911⟩,⟨Z2678,Z7798,Z2678,Z2678⟩⟩,⟨⟨(R u80 (R u71 Z368 71) 80),Z4240,(R u80 (R u71 Z368 71) 80),(R u80 (R u71 Z368 71) 80)⟩,⟨(R Z1336 u92 92),(R Z5530 u124 124),(R Z1336 u92 92),(R Z1336 u92 92)⟩,⟨Z2057,(R Z6861 u68 68),Z2057,Z2057⟩,(R u57 Z2941 57)⟩,⟨⟨(R u7 Z725 7),Z4575,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1580,(R Z5715 u124 124),Z1580,Z1580⟩,⟨(R (R Z2320 u46 46) u61 61),(R (R Z7085 u74 74) u92 92),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3331⟩,⟨⟨(R Z938 u20 20),(R Z5009 u120 120),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1770,(R (R Z5962 u68 68) u75 75),Z1770,Z1770⟩,⟨(R u121 Z2547 121),Z7539,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3569⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3644,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R (R u84 (R Z1020 u68 68) 84) u92 92),(R Z5205 u120 120),(R (R u84 (R Z1020 u68 68) 84) u92 92),(R (R u84 (R Z1020 u68 68) 84) u92 92)⟩,⟨Z1818,Z6070,Z1818,Z1818⟩,⟨Z2608,Z7625,Z2608,Z2608⟩⟩,⟨⟨Z290,Z3809,Z290,Z290⟩,⟨(R u71 Z1171 71),(R (R Z5415 u120 120) u124 124),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z1957,Z6610,Z1957,Z1957⟩,Z2758⟩,⟨⟨(R Z518 u12 12),(R Z4359 u120 120),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨Z1395,(R Z5606 u124 124),Z1395,Z1395⟩,⟨(R u121 Z2119 121),(R Z6901 u75 75),(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R u57 Z3020 57)⟩,⟨⟨(R u80 (R u76 Z801 76) 80),(R Z4663 u120 120),(R u80 (R u76 Z801 76) 80),(R u80 (R u76 Z801 76) 80)⟩,⟨(R u80 Z1646 80),(R Z5772 u124 124),(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R u126 Z2394 126),(R (R Z7238 u75 75) u92 92),(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3413⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3675,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1072,(R Z5296 u124 124),Z1072,Z1072⟩,⟨(R u108 Z1846 108),Z6246,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨Z2638,(R Z7695 u92 92),Z2638,Z2638⟩⟩,⟨⟨(R u7 Z315 7),Z3858,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u84 Z1213 84),Z5449,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u7 Z1986 7),(R (R (R Z6754 u68 68) u75 75) u92 92),(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z2826⟩,⟨⟨Z632,Z4431,Z632,Z632⟩,⟨Z1484,(R Z5644 u120 120),Z1484,Z1484⟩,⟨Z2189,(R Z6972 u92 92),Z2189,Z2189⟩,(R u126 Z3205 126)⟩,⟨⟨(R u65 Z849 65),(R Z4711 u120 120),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1712,(R Z5809 u124 124),Z1712,Z1712⟩,⟨(R u127 Z2439 127),Z7318,(R u127 Z2439 127),(R u127 Z2439 127)⟩,Z3458⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3722,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1106,Z5341,Z1106,Z1106⟩,⟨Z1893,(R Z6410 u92 92),Z1893,Z1893⟩,⟨Z2662,(R Z7749 u92 92),Z2662,Z2662⟩⟩,⟨⟨(R u71 Z332 71),(R Z4112 u120 120),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u121 Z1276 121),Z5494,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u71 Z2022 71),(R Z6832 u68 68),(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z2884⟩,⟨⟨(R u80 Z680 80),(R Z4506 u124 124),(R u80 Z680 80),(R u80 Z680 80)⟩,⟨(R u126 Z1544 126),(R Z5690 u120 120),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R u108 (R u76 Z2275 76) 108),(R Z7000 u92 92),(R u108 (R u76 Z2275 76) 108),(R u108 (R u76 Z2275 76) 108)⟩,(R u64 (R u62 Z3276 62) 64)⟩,⟨⟨Z897,Z4957,Z897,Z897⟩,⟨Z1754,(R (R Z5850 u120 120) u124 124),Z1754,Z1754⟩,⟨(R u80 Z2495 80),(R Z7491 u92 92),(R u80 Z2495 80),(R u80 Z2495 80)⟩,Z3530⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3778,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1132 7),(R Z5380 u124 124),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1921,Z6506,Z1921,Z1921⟩,⟨(R Z2690 u20 20),Z7825,(R Z2690 u20 20),(R Z2690 u20 20)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4248 u124 124),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1341,(R Z5556 u120 120),Z1341,Z1341⟩,⟨Z2069,(R Z6876 u68 68),Z2069,Z2069⟩,(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,⟨⟨(R u80 (R u71 Z740 71) 80),Z4596,(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,⟨(R u127 Z1586 127),(R Z5730 u124 124),(R u127 Z1586 127),(R u127 Z1586 127)⟩,⟨Z2334,(R (R Z7132 u74 74) u92 92),Z2334,Z2334⟩,Z3352⟩,⟨⟨Z943,(R Z5019 u124 124),Z943,Z943⟩,⟨Z1788,(R Z5986 u68 68),Z1788,Z1788⟩,⟨Z2556,(R Z7568 u92 92),Z2556,Z2556⟩,Z3578⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3651,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1028,(R Z5220 u124 124),Z1028,Z1028⟩,⟨Z1824,(R Z6126 u74 74),Z1824,Z1824⟩,⟨Z2613,Z7637,Z2613,Z2613⟩⟩,⟨⟨Z295,Z3824,Z295,Z295⟩,⟨Z1182,Z5431,Z1182,Z1182⟩,⟨Z1966,Z6646,Z1966,Z1966⟩,(R Z2767 u125 125)⟩,⟨⟨Z603,Z4372,Z603,Z603⟩,⟨(R (R Z1415 u12 12) u20 20),Z5620,(R (R Z1415 u12 12) u20 20),(R (R Z1415 u12 12) u20 20)⟩,⟨(R u121 Z2126 121),Z6919,(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u57 Z3033 57)⟩,⟨⟨(R u80 Z808 80),(R Z4667 u124 124),(R u80 Z808 80),(R u80 Z808 80)⟩,⟨(R u1 Z1666 1),(R Z5780 u120 120),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2405,(R (R Z7252 u75 75) u92 92),Z2405,Z2405⟩,Z3425⟩⟩,⟨⟨⟨Z35,Z3691,Z35,Z35⟩,⟨Z1076,(R (R Z5310 u120 120) u124 124),Z1076,Z1076⟩,⟨(R u108 Z1852 108),Z6354,(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨Z2646,Z7713,Z2646,Z2646⟩⟩,⟨⟨(R u71 Z319 71),Z3864,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u84 Z1225 84),(R Z5462 u124 124),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u7 Z1993 7),(R (R Z6796 u68 68) u92 92),(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R Z2847 u63 63)⟩,⟨⟨Z644,(R Z4458 u120 120),Z644,Z644⟩,⟨(R Z1495 u125 125),(R (R Z5650 u120 120) u124 124),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R Z2212 u44 44),Z6977,(R Z2212 u44 44),(R Z2212 u44 44)⟩,(R u126 Z3209 126)⟩,⟨⟨(R u65 Z856 65),(R (R Z4722 u120 120) u124 124),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1726,(R Z5820 u120 120),Z1726,Z1726⟩,⟨(R u127 Z2444 127),(R Z7333 u92 92),(R u127 Z2444 127),(R u127 Z2444 127)⟩,Z3498⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3738,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1114,Z5345,Z1114,Z1114⟩,⟨Z1898,Z6430,Z1898,Z1898⟩,⟨Z2666,(R Z7754 u92 92),Z2666,Z2666⟩⟩,⟨⟨(R u7 Z337 7),Z4212,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1282,(R Z5501 u124 124),Z1282,Z1282⟩,⟨Z2041,(R (R Z6841 u68 68) u92 92),Z2041,Z2041⟩,Z2888⟩,⟨⟨(R u80 Z693 80),Z4532,(R u80 Z693 80),(R u80 Z693 80)⟩,⟨Z1553,(R Z5695 u120 120),Z1553,Z1553⟩,⟨(R u108 (R u76 Z2283 76) 108),Z7013,(R u108 (R u76 Z2283 76) 108),(R u108 (R u76 Z2283 76) 108)⟩,(R u64 (R u62 Z3280 62) 64)⟩,⟨⟨(R u84 Z904 84),(R Z4977 u124 124),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1758,(R Z5858 u124 124),Z1758,Z1758⟩,⟨(R u57 Z2512 57),Z7510,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3545⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z3784,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1141 7),(R Z5387 u120 120),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z1925,Z6530,Z1925,Z1925⟩,(R u84 Z2702 84)⟩,⟨⟨(R u65 Z430 65),Z4266,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1358,(R Z5569 u120 120),Z1358,Z1358⟩,⟨Z2078,(R Z6888 u74 74),Z2078,Z2078⟩,(R u121 Z2953 121)⟩,⟨⟨(R u80 (R u76 Z785 76) 80),(R Z4615 u124 124),(R u80 (R u76 Z785 76) 80),(R u80 (R u76 Z785 76) 80)⟩,⟨(R u127 Z1594 127),(R Z5740 u120 120),(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨(R Z2345 u125 125),(R Z7150 u74 74),(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3359⟩,⟨⟨(R u84 Z948 84),(R Z5033 u120 120),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1793,(R Z6002 u68 68),Z1793,Z1793⟩,⟨(R (R Z2581 u54 54) u58 58),(R Z7590 u92 92),(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,Z3591⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3658,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1049,(R Z5255 u120 120),Z1049,Z1049⟩,⟨Z1831,(R Z6162 u74 74),Z1831,Z1831⟩,⟨Z2623,(R Z7647 u92 92),Z2623,Z2623⟩⟩,⟨⟨(R u7 Z302 7),Z3830,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1197,Z5435,Z1197,Z1197⟩,⟨Z1972,Z6682,Z1972,Z1972⟩,(R u126 Z2803 126)⟩,⟨⟨Z615,Z4408,Z615,Z615⟩,⟨Z1461,(R Z5629 u120 120),Z1461,Z1461⟩,⟨Z2145,Z6926,Z2145,Z2145⟩,(R u127 (R u121 Z3057 121) 127)⟩,⟨⟨(R u1 Z823 1),(R Z4684 u120 120),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u65 Z1694 65),(R (R Z5786 u120 120) u124 124),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2423,(R Z7259 u75 75),Z2423,Z2423⟩,Z3441⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3708,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1088,Z5318,Z1088,Z1088⟩,⟨(R u108 Z1861 108),Z6370,(R u108 Z1861 108),(R u108 Z1861 108)⟩,⟨Z2652,(R Z7736 u92 92),Z2652,Z2652⟩⟩,⟨⟨(R u71 Z324 71),Z3881,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u57 Z1242 57),Z5474,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u71 Z2007 71),(R (R Z6808 u68 68) u92 92),(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R u127 Z2862 127)⟩,⟨⟨Z650,(R Z4462 u124 124),Z650,Z650⟩,⟨(R Z1499 u125 125),(R Z5669 u120 120),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u108 Z2223 108),Z6986,(R u108 Z2223 108),(R u108 Z2223 108)⟩,(R u127 Z3256 127)⟩,⟨⟨Z881,(R Z4935 u124 124),Z881,Z881⟩,⟨Z1735,(R Z5833 u124 124),Z1735,Z1735⟩,⟨(R u64 Z2462 64),Z7342,(R u64 Z2462 64),(R u64 Z2462 64)⟩,Z3505⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3756,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1121,Z5356,Z1121,Z1121⟩,⟨Z1903,(R Z6454 u92 92),Z1903,Z1903⟩,⟨Z2671,(R Z7762 u92 92),Z2671,Z2671⟩⟩,⟨⟨(R u7 Z344 7),Z4227,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R Z1310 u30 30) u58 58),(R Z5518 u120 120),(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨Z2048,(R (R Z6846 u68 68) u92 92),Z2048,Z2048⟩,(R u64 Z2898 64)⟩,⟨⟨(R u7 Z719 7),(R Z4548 u124 124),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1565,(R Z5700 u124 124),Z1565,Z1565⟩,⟨Z2310,Z7025,Z2310,Z2310⟩,Z3321⟩,⟨⟨Z909,(R Z4989 u124 124),Z909,Z909⟩,⟨Z1762,(R (R Z5866 u120 120) u124 124),Z1762,Z1762⟩,⟨(R u121 Z2538 121),(R Z7524 u92 92),(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3563⟩⟩,⟨⟨⟨Z263,Z3795,Z263,Z263⟩,⟨(R u7 Z1148 7),(R Z5401 u124 124),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R (R Z1945 u46 46) u54 54),(R Z6546 u92 92),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,Z2735⟩,⟨⟨Z459,(R Z4304 u120 120),Z459,Z459⟩,⟨Z1378,(R Z5578 u120 120),Z1378,Z1378⟩,⟨(R Z2082 u120 120),(R Z6892 u74 74),(R Z2082 u120 120),(R Z2082 u120 120)⟩,(R u121 Z2961 121)⟩,⟨⟨(R u80 (R u76 Z791 76) 80),(R Z4643 u124 124),(R u80 (R u76 Z791 76) 80),(R u80 (R u76 Z791 76) 80)⟩,⟨Z1600,(R Z5747 u120 120),Z1600,Z1600⟩,⟨(R u126 Z2380 126),(R Z7176 u75 75),(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3380⟩,⟨⟨Z969,Z5042,Z969,Z969⟩,⟨Z1803,(R Z6022 u68 68),Z1803,Z1803⟩,⟨Z2589,(R Z7595 u92 92),Z2589,Z2589⟩,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3632,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R (R u84 (R Z1017 u68 68) 84) u92 92),(R Z5052 u124 124),(R (R u84 (R Z1017 u68 68) 84) u92 92),(R (R u84 (R Z1017 u68 68) 84) u92 92)⟩,⟨Z1815,Z6054,Z1815,Z1815⟩,⟨Z2602,Z7607,Z2602,Z2602⟩⟩,⟨⟨Z270,Z3805,Z270,Z270⟩,⟨(R u71 Z1165 71),(R Z5410 u124 124),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z1954,Z6574,Z1954,Z1954⟩,Z2749⟩,⟨⟨(R Z514 u12 12),Z4334,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R (R Z1391 u75 75) u92 92),Z5602,(R (R Z1391 u75 75) u92 92),(R (R Z1391 u75 75) u92 92)⟩,⟨(R u121 Z2112 121),(R Z6898 u74 74),(R u121 Z2112 121),(R u121 Z2112 121)⟩,(R u126 (R u121 Z2997 121) 126)⟩,⟨⟨(R u80 Z798 80),Z4654,(R u80 Z798 80),(R u80 Z798 80)⟩,⟨Z1634,(R Z5759 u124 124),Z1634,Z1634⟩,⟨(R u126 Z2390 126),(R (R Z7217 u75 75) u92 92),(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3388⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3671,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1062,(R Z5283 u124 124),Z1062,Z1062⟩,⟨(R Z1842 u44 44),(R Z6198 u75 75),(R Z1842 u44 44),(R Z1842 u44 44)⟩,⟨Z2634,(R Z7689 u92 92),Z2634,Z2634⟩⟩,⟨⟨(R u7 Z309 7),Z3840,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R Z1208 u20 20),(R Z5441 u124 124),(R Z1208 u20 20),(R Z1208 u20 20)⟩,⟨Z1977,(R (R Z6721 u68 68) u92 92),Z1977,Z1977⟩,(R u126 Z2818 126)⟩,⟨⟨Z628,(R Z4416 u124 124),Z628,Z628⟩,⟨(R (R Z1472 u30 30) u61 61),Z5638,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u108 Z2164 108),Z6957,(R u108 Z2164 108),(R u108 Z2164 108)⟩,(R u64 Z3089 64)⟩,⟨⟨(R u65 Z843 65),(R Z4700 u120 120),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u65 Z1703 65),(R Z5804 u120 120),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u127 Z2435 127),(R Z7285 u75 75),(R u127 Z2435 127),(R u127 Z2435 127)⟩,Z3454⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3716,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1103,(R Z5325 u124 124),Z1103,Z1103⟩,⟨Z1876,Z6394,Z1876,Z1876⟩,⟨Z2659,(R Z7742 u92 92),Z2659,Z2659⟩⟩,⟨⟨(R u71 Z329 71),Z4083,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u121 Z1270 121),(R Z5486 u124 124),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u71 Z2018 71),(R Z6823 u68 68),(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u127 Z2869 127)⟩,⟨⟨(R (R (R Z676 u16 16) u30 30) u46 46),Z4494,(R (R (R Z676 u16 16) u30 30) u46 46),(R (R (R Z676 u16 16) u30 30) u46 46)⟩,⟨(R u126 Z1539 126),(R Z5685 u124 124),(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R u108 Z2270 108),(R Z6995 u92 92),(R u108 Z2270 108),(R u108 Z2270 108)⟩,(R (R u127 (R Z3261 u125 125) 127) u128 128)⟩,⟨⟨(R u84 Z891 84),Z4953,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1746,(R Z5845 u124 124),Z1746,Z1746⟩,⟨(R u80 Z2489 80),(R Z7360 u92 92),(R u80 Z2489 80),(R u80 Z2489 80)⟩,Z3524⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u20 20),Z3763,(R (R Z166 u12 12) u20 20),(R (R Z166 u12 12) u20 20)⟩,⟨Z1127,(R Z5370 u120 120),Z1127,Z1127⟩,⟨Z1914,Z6490,Z1914,Z1914⟩,⟨Z2680,Z7801,Z2680,Z2680⟩⟩,⟨⟨(R u80 (R u71 Z369 71) 80),(R Z4243 u120 120),(R u80 (R u71 Z369 71) 80),(R u80 (R u71 Z369 71) 80)⟩,⟨(R (R Z1337 u74 74) u92 92),(R Z5539 u120 120),(R (R Z1337 u74 74) u92 92),(R (R Z1337 u74 74) u92 92)⟩,⟨Z2058,(R Z6864 u68 68),Z2058,Z2058⟩,(R u57 Z2945 57)⟩,⟨⟨(R Z728 u16 16),(R Z4579 u120 120),(R Z728 u16 16),(R Z728 u16 16)⟩,⟨(R u127 Z1583 127),(R Z5722 u120 120),(R u127 Z1583 127),(R u127 Z1583 127)⟩,⟨Z2323,(R (R Z7097 u74 74) u92 92),Z2323,Z2323⟩,Z3335⟩,⟨⟨(R Z940 u20 20),(R Z5010 u124 124),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1773,(R Z5974 u68 68),Z1773,Z1773⟩,⟨(R u121 Z2548 121),Z7541,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3570⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3645,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R u84 (R Z1021 u68 68) 84) u92 92),(R Z5206 u124 124),(R (R u84 (R Z1021 u68 68) 84) u92 92),(R (R u84 (R Z1021 u68 68) 84) u92 92)⟩,⟨Z1819,Z6074,Z1819,Z1819⟩,⟨Z2610,Z7626,Z2610,Z2610⟩⟩,⟨⟨Z292,Z3818,Z292,Z292⟩,⟨(R u71 Z1172 71),Z5424,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z1961,Z6622,Z1961,Z1961⟩,Z2761⟩,⟨⟨Z519,(R Z4360 u120 120),Z519,Z519⟩,⟨Z1398,Z5610,Z1398,Z1398⟩,⟨(R u121 Z2121 121),(R Z6904 u75 75),(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R u57 Z3021 57)⟩,⟨⟨(R u80 (R u76 Z802 76) 80),(R Z4664 u120 120),(R u80 (R u76 Z802 76) 80),(R u80 (R u76 Z802 76) 80)⟩,⟨(R (R Z1654 u92 92) u128 128),Z5774,(R (R Z1654 u92 92) u128 128),(R (R Z1654 u92 92) u128 128)⟩,⟨Z2396,(R (R Z7248 u75 75) u92 92),Z2396,Z2396⟩,Z3418⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3677,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1073,(R Z5301 u124 124),Z1073,Z1073⟩,⟨Z1847,(R Z6254 u92 92),Z1847,Z1847⟩,⟨Z2642,(R Z7696 u92 92),Z2642,Z2642⟩⟩,⟨⟨(R u7 Z316 7),Z3859,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u84 Z1219 84),(R Z5451 u120 120),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u7 Z1987 7),(R (R Z6756 u68 68) u75 75),(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z2828⟩,⟨⟨Z635,Z4442,Z635,Z635⟩,⟨Z1485,(R Z5645 u124 124),Z1485,Z1485⟩,⟨Z2200,Z6974,Z2200,Z2200⟩,(R u126 Z3206 126)⟩,⟨⟨(R u65 Z851 65),(R Z4712 u120 120),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1718,(R Z5811 u120 120),Z1718,Z1718⟩,⟨Z2440,Z7320,Z2440,Z2440⟩,Z3467⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3733,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1108,Z5342,Z1108,Z1108⟩,⟨Z1894,Z6414,Z1894,Z1894⟩,⟨Z2663,(R Z7751 u92 92),Z2663,Z2663⟩⟩,⟨⟨(R u71 Z333 71),(R Z4115 u124 124),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u121 Z1277 121),(R Z5496 u120 120),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u71 Z2023 71),(R Z6834 u68 68),(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z2885⟩,⟨⟨(R u80 Z681 80),(R Z4507 u124 124),(R u80 Z681 80),(R u80 Z681 80)⟩,⟨(R u126 Z1545 126),(R Z5691 u124 124),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R u108 (R u76 Z2277 76) 108),Z7002,(R u108 (R u76 Z2277 76) 108),(R u108 (R u76 Z2277 76) 108)⟩,(R u64 (R u62 Z3277 62) 64)⟩,⟨⟨(R u84 Z901 84),Z4959,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1755,(R Z5854 u120 120),Z1755,Z1755⟩,⟨(R u108 (R u80 Z2498 80) 108),Z7492,(R u108 (R u80 Z2498 80) 108),(R u108 (R u80 Z2498 80) 108)⟩,Z3531⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3780,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1135 7),Z5383,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1922,Z6510,Z1922,Z1922⟩,⟨(R Z2691 u20 20),Z7826,(R Z2691 u20 20),(R Z2691 u20 20)⟩⟩,⟨⟨(R u1 Z392 1),Z4254,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1346,(R Z5557 u124 124),Z1346,Z1346⟩,⟨Z2071,(R (R Z6884 u74 74) u75 75),Z2071,Z2071⟩,(R u121 Z2949 121)⟩,⟨⟨(R u71 Z745 71),(R Z4610 u120 120),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u127 Z1588 127),(R Z5735 u120 120),(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨Z2336,(R Z7138 u74 74),Z2336,Z2336⟩,Z3353⟩,⟨⟨(R u84 Z944 84),Z5022,(R u84 Z944 84),(R u84 Z944 84)⟩,⟨Z1790,(R (R Z5990 u68 68) u92 92),Z1790,Z1790⟩,⟨Z2560,(R Z7578 u92 92),Z2560,Z2560⟩,Z3581⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3653,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1032,(R Z5233 u124 124),Z1032,Z1032⟩,⟨Z1825,(R Z6138 u74 74),Z1825,Z1825⟩,⟨Z2616,Z7641,Z2616,Z2616⟩⟩,⟨⟨Z296,Z3825,Z296,Z296⟩,⟨Z1184,Z5432,Z1184,Z1184⟩,⟨Z1968,Z6650,Z1968,Z1968⟩,(R Z2769 u125 125)⟩,⟨⟨Z605,Z4396,Z605,Z605⟩,⟨(R (R Z1419 u12 12) u20 20),(R Z5622 u120 120),(R (R Z1419 u12 12) u20 20),(R (R Z1419 u12 12) u20 20)⟩,⟨(R u121 Z2128 121),Z6920,(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u57 Z3034 57)⟩,⟨⟨Z811,(R Z4668 u124 124),Z811,Z811⟩,⟨(R u1 Z1672 1),(R Z5781 u124 124),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2408,(R (R Z7254 u75 75) u92 92),Z2408,Z2408⟩,Z3427⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3694,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1077,Z5315,Z1077,Z1077⟩,⟨(R u108 Z1855 108),Z6358,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨Z2647,Z7721,Z2647,Z2647⟩⟩,⟨⟨(R u71 Z320 71),Z3866,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R Z1232 u120 120),Z5464,(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨(R u7 Z1995 7),(R Z6798 u68 68),(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z2848⟩,⟨⟨Z646,(R Z4459 u120 120),Z646,Z646⟩,⟨(R Z1496 u125 125),(R Z5660 u120 120),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R Z2213 u44 44),Z6979,(R Z2213 u44 44),(R Z2213 u44 44)⟩,(R (R u126 (R Z3210 u125 125) 126) u128 128)⟩,⟨⟨Z859,(R (R Z4723 u120 120) u124 124),Z859,Z859⟩,⟨Z1729,(R Z5821 u124 124),Z1729,Z1729⟩,⟨(R u127 Z2446 127),Z7334,(R u127 Z2446 127),(R u127 Z2446 127)⟩,Z3500⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3739,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1116,Z5347,Z1116,Z1116⟩,⟨Z1899,Z6442,Z1899,Z1899⟩,⟨Z2667,(R Z7757 u92 92),Z2667,Z2667⟩⟩,⟨⟨(R u7 Z338 7),Z4215,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1288,(R Z5503 u120 120),Z1288,Z1288⟩,⟨Z2042,(R (R Z6842 u68 68) u92 92),Z2042,Z2042⟩,(R u64 Z2895 64)⟩,⟨⟨(R Z703 u74 74),(R Z4543 u120 120),(R Z703 u74 74),(R Z703 u74 74)⟩,⟨Z1554,(R Z5696 u124 124),Z1554,Z1554⟩,⟨(R u108 (R u76 Z2286 76) 108),Z7014,(R u108 (R u76 Z2286 76) 108),(R u108 (R u76 Z2286 76) 108)⟩,Z3317⟩,⟨⟨(R u84 Z905 84),Z4982,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1759,(R (R Z5860 u120 120) u124 124),Z1759,Z1759⟩,⟨(R u57 Z2518 57),(R Z7512 u92 92),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3546⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z3786,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1143 7),(R Z5388 u124 124),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z1928,(R Z6534 u92 92),Z1928,Z1928⟩,(R u84 Z2708 84)⟩,⟨⟨(R u65 Z431 65),Z4272,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1361,(R Z5570 u124 124),Z1361,Z1361⟩,⟨(R Z2079 u120 120),(R Z6889 u74 74),(R Z2079 u120 120),(R Z2079 u120 120)⟩,(R u121 Z2955 121)⟩,⟨⟨(R u80 Z787 80),Z4627,(R u80 Z787 80),(R u80 Z787 80)⟩,⟨(R u127 Z1595 127),(R Z5741 u124 124),(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨(R Z2346 u125 125),(R Z7156 u74 74),(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3372⟩,⟨⟨(R u84 Z950 84),(R Z5034 u124 124),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1794,(R Z6006 u68 68),Z1794,Z1794⟩,⟨(R (R Z2582 u54 54) u58 58),(R Z7591 u92 92),(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,Z3593⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3661,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1051,(R Z5256 u124 124),Z1051,Z1051⟩,⟨Z1834,(R Z6178 u75 75),Z1834,Z1834⟩,⟨Z2626,(R Z7650 u92 92),Z2626,Z2626⟩⟩,⟨⟨(R u7 Z304 7),Z3833,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1198,Z5436,Z1198,Z1198⟩,⟨Z1973,Z6686,Z1973,Z1973⟩,(R u126 Z2806 126)⟩,⟨⟨Z618,(R Z4411 u120 120),Z618,Z618⟩,⟨Z1464,(R Z5630 u124 124),Z1464,Z1464⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),Z6931,(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,(R u121 Z3058 121)⟩,⟨⟨(R u1 Z825 1),(R Z4685 u124 124),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u65 Z1695 65),(R Z5793 u120 120),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2428,(R Z7263 u75 75),Z2428,Z2428⟩,Z3443⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3710,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z1098 u30 30) u54 54),Z5319,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R Z1867 u68 68),Z6374,(R Z1867 u68 68),(R Z1867 u68 68)⟩,⟨Z2655,(R Z7738 u92 92),Z2655,Z2655⟩⟩,⟨⟨(R u71 Z325 71),Z3915,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u57 Z1244 57),Z5476,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u71 Z2010 71),(R Z6810 u68 68),(R u71 Z2010 71),(R u71 Z2010 71)⟩,Z2864⟩,⟨⟨Z651,(R Z4463 u124 124),Z651,Z651⟩,⟨(R u126 Z1530 126),(R Z5670 u124 124),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2226,Z6990,Z2226,Z2226⟩,(R u127 Z3257 127)⟩,⟨⟨Z882,Z4937,Z882,Z882⟩,⟨Z1739,(R (R Z5835 u120 120) u124 124),Z1739,Z1739⟩,⟨(R (R (R Z2476 u16 16) u44 44) u46 46),(R Z7353 u92 92),(R (R (R Z2476 u16 16) u44 44) u46 46),(R (R (R Z2476 u16 16) u44 44) u46 46)⟩,Z3506⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z3757,(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨Z1123,Z5357,Z1123,Z1123⟩,⟨Z1905,Z6462,Z1905,Z1905⟩,⟨Z2672,(R Z7766 u92 92),Z2672,Z2672⟩⟩,⟨⟨(R u80 (R u71 Z362 71) 80),Z4228,(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,⟨(R (R Z1311 u30 30) u58 58),(R Z5519 u124 124),(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨Z2052,(R (R Z6847 u68 68) u92 92),Z2052,Z2052⟩,(R Z2901 u54 54)⟩,⟨⟨(R u7 Z720 7),Z4563,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1574,(R Z5702 u120 120),Z1574,Z1574⟩,⟨(R (R Z2316 u46 46) u61 61),Z7026,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3322⟩,⟨⟨Z915,Z4997,Z915,Z915⟩,⟨Z1763,(R (R Z5869 u120 120) u124 124),Z1763,Z1763⟩,⟨(R u121 Z2541 121),(R Z7526 u92 92),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3564⟩⟩,⟨⟨⟨Z266,Z3799,Z266,Z266⟩,⟨(R u7 Z1149 7),Z5403,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R (R Z1948 u46 46) u54 54),(R Z6550 u92 92),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,(R (R Z2740 u54 54) u61 61)⟩,⟨⟨(R Z462 u12 12),(R Z4306 u124 124),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1385,(R Z5582 u124 124),Z1385,Z1385⟩,⟨Z2083,(R Z6893 u74 74),Z2083,Z2083⟩,(R u121 Z2962 121)⟩,⟨⟨(R u80 Z794 80),(R Z4644 u124 124),(R u80 Z794 80),(R u80 Z794 80)⟩,⟨Z1606,(R Z5748 u124 124),Z1606,Z1606⟩,⟨(R u126 Z2382 126),(R (R Z7178 u75 75) u92 92),(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3382⟩,⟨⟨(R u84 Z997 84),(R Z5044 u120 120),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1805,(R Z6026 u68 68),Z1805,Z1805⟩,⟨Z2590,(R Z7596 u92 92),Z2590,Z2590⟩,Z3606⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35915 ok35915)
