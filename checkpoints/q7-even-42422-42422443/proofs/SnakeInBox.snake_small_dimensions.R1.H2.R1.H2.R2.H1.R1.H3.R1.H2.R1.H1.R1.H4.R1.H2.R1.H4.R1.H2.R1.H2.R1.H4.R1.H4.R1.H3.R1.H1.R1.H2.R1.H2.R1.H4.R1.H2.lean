import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H4_R1
import Mathlib
namespace Q7.Orbit012556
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
def fstPort (b : Bool) : Nat := if b then 0 else 26
def sndPort (b : Bool) : Nat := if b then 36 else 56
def common (b : Bool) : List Nat := if b then [4,32] else [24,58]
def exclL (b : Bool) : List Nat := if b then [1,2,8,16] else [10,18,27,30]
def exclR (b : Bool) : List Nat := if b then [37,38,44,52] else [40,48,57,60]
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
    (degree : ∀ p ∈ [0,26,36,56], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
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
end Q7.Orbit012556
namespace Q7.Orbit012556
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

end Q7.Orbit012556
namespace Cert012556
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
end Cert012556
namespace Cert012556
open Q7.Orbit012556
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,26,36,56]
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
  if b then [7,11,13,14,19,21,22,25,28,31,35,41,42,47,49,50,55,59,61,62]
  else [3,5,6,9,12,15,17,20,23,29,33,34,39,43,45,46,51,53,54,63]
def which (s t x : Nat) := if x = 4 ∨ x = 24 then s else t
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
end Cert012556
namespace Q7.Orbit012556
open Cert012556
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
end Q7.Orbit012556
namespace Q7.Orbit012556
open Cert012556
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
end Q7.Orbit012556
namespace Q7.Orbit012556
open Cert012556
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 26 36 56 = [0,1,2,5,5,6] := by decide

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
end Q7.Orbit012556
namespace Q7.Orbit012556
open Cert012556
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,26,36,56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit012556
open Q7.Orbit012556 Cert012556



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
private def s33297 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3375457) (lf 8191327236412815376420) (lf 57349)) (node (lf 1417261) (lf 107215269396544) (lf 1417261) (lf 1417261)) (node (lf 48933166948361) (lf 8412553062806469427246) (lf 48933166948361) (lf 48933166948361)) (node (lf 2023603) (lf 1062930883167813644) (lf 2023603) (lf 2023603))) (node (node (lf 5570256915) (lf 963877532842246168) (lf 1071977664975962160) (lf 5570256915)) (node (lf 1482805) (lf 1035953271707844708) (lf 1482805) (lf 1482805)) (node (lf 53332287348761) (lf 12012879884) (lf 53332287348761) (lf 53332287348761)) (node (lf 16846250171) (lf 1153030364848504844) (lf 16846250171) (lf 16846250171))) (node (node (lf 8043618172539944263818) (lf 1026927928028200990) (lf 8707908158857985982556) (lf 8043618172539944263818)) (node (lf 34638710399003) (lf 1116976278525444120) (lf 34638710399003) (lf 34638710399003)) (node (lf 1585337444088922204) (lf 127551335628868) (lf 1585337444088922204) (lf 1585337444088922204)) (node (lf 70926889394241) (lf 6051225691885624573972) (lf 70926889394241) (lf 70926889394241))) (node (node (lf 55528894308389) (lf 864786795295408174) (lf 55528894308389) (lf 55528894308389)) (node (lf 9298023808194401697948) (lf 7895990176750040891422) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 16712016101) (lf 93463052107784) (lf 16712016101) (lf 16712016101)) (node (lf 3457321) (lf 9445498662346929029146) (lf 3457321) (lf 3457321)))) (node (node (node (lf 1204363) (lf 3285391) (lf 8781496949281563050026) (lf 1204363)) (node (lf 59926672416781) (lf 13087014984) (lf 59926672416781) (lf 59926672416781)) (node (lf 5839167571) (lf 837768493180338228) (lf 5839167571) (lf 5839167571)) (node (lf 7852564533) (lf 90164517175308) (lf 7852564533) (lf 7852564533))) (node (node (lf 117110136283283) (lf 774704907143184412) (lf 9445624781828193304636) (lf 117110136283283)) (node (lf 9002857885867424759972) (lf 1144050657881211000) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 136903762043093) (lf 12013043726) (lf 136903762043093) (lf 136903762043093)) (node (lf 141304224768221) (lf 1153049056546455564) (lf 141304224768221) (lf 141304224768221))) (node (node (lf 10478164998020038606860) (lf 878307491728326696) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 9224227823600260169882) (lf 6862945485923151052828) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 59930162274341) (lf 90162369495048) (lf 59930162274341) (lf 59930162274341)) (node (lf 3318163) (lf 8191093040436098662420) (lf 3318163) (lf 3318163))) (node (node (lf 8412490009117514285188) (lf 1135014320159031342) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 12953575599) (lf 86867861635102) (lf 12953575599) (lf 12953575599)) (node (lf 7315693613) (lf 108856349327368) (lf 7315693613) (lf 7315693613)) (node (lf 3375413) (lf 999883785980379162) (lf 3375413) (lf 3375413)))) (node (node (node (lf 4630683653) (lf 3391869) (lf 9445705836725881471018) (lf 4630683653)) (node (lf 26941189349391) (lf 1026937276360065108) (lf 26941189349391) (lf 26941189349391)) (node (lf 134705007239381) (lf 1116994970223116346) (lf 134705007239381) (lf 134705007239381)) (node (lf 974935) (lf 1153014971685486604) (lf 974935) (lf 974935))) (node (node (lf 2080563207) (lf 85771235885084) (lf 1044953867785797700) (lf 2080563207)) (node (lf 1564851) (lf 711652308840333336) (lf 1564851) (lf 1564851)) (node (lf 14698569883) (lf 98417297096740) (lf 14698569883) (lf 14698569883)) (node (lf 9445872513900345000124) (lf 90163174998030) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 10551816850382935736334) (lf 1144006673658003496) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 68723839311917) (lf 810733701276532764) (lf 68723839311917) (lf 68723839311917)) (node (lf 108203214782563847118798886) (lf 108856348885000) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3162383) (lf 1071938082557001748) (lf 3162383) (lf 3162383))) (node (node (lf 1384489) (lf 1035935128759353396) (lf 1384489) (lf 1384489)) (node (lf 11806492703664705601584) (lf 6862999535715749363752) (lf 11806492703664705601584) (lf 11806492703664705601584)) (node (lf 17114718443) (lf 1153040260453302280) (lf 17114718443) (lf 17114718443)) (node (lf 3178813) (lf 6936741473815424745508) (lf 3178813) (lf 3178813)))) (node (node (node (lf 9740205152082650513412) (lf 878294296514854936) (lf 129749620391984) (lf 9740205152082650513412)) (node (lf 26941189365801) (lf 1117010368419266646) (lf 26941189365801) (lf 26941189365801)) (node (lf 122610110881991) (lf 1144050653250650208) (lf 122610110881991) (lf 122610110881991)) (node (lf 9445854497302812360920) (lf 1044938474622779404) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 10330573028832560971784) (lf 878297595452440606) (lf 1153052355081388100) (lf 10330573028832560971784)) (node (lf 4362543129) (lf 8412553050711841521688) (lf 4362543129) (lf 4362543129)) (node (lf 53332690001951) (lf 127555362160688) (lf 53332690001951) (lf 53332690001951)) (node (lf 140204578824415) (lf 1153024867290284046) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 1286297) (lf 94567328907308) (lf 1286297) (lf 1286297)) (node (lf 139100906021045) (lf 1116978477548503068) (lf 139100906021045) (lf 139100906021045)) (node (lf 57731273498697) (lf 846761396367736840) (lf 57731273498697) (lf 57731273498697)) (node (lf 3162395) (lf 8191327227616722354196) (lf 3162395) (lf 3162395))) (node (node (lf 127555698237606) (lf 1026922978950807610) (lf 127555698237606) (lf 127555698237606)) (node (lf 11953940565910847266820) (lf 9372080988917983051816) (lf 11953940565910847266820) (lf 11953940565910847266820)) (node (lf 140753462198504) (lf 120952453185548) (lf 140753462198504) (lf 140753462198504)) (node (lf 3293511) (lf 7305757420083579682852) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 286727) (lf 3514795) (lf 8707854084876131860516) (lf 286727)) (node (lf 59926672416811) (lf 1035935129564659776) (lf 59926672416811) (lf 59926672416811)) (node (lf 1794243) (lf 1026916379263565870) (lf 1794243) (lf 1794243)) (node (lf 1859795) (lf 846761396367736844) (lf 1859795) (lf 1859795))) (node (node (lf 10403111059) (lf 1026927927625547800) (lf 1153049056546455600) (lf 10403111059)) (node (lf 93091568025198314593337380) (lf 1135032463510175844) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 53332287332425) (lf 16576446476) (lf 53332287332425) (lf 53332287332425)) (node (lf 70926889558109) (lf 1062968266563715084) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 15944730714125) (lf 1134993976845107230) (lf 15944730714125) (lf 15944730714125)) (node (lf 94902964506261946789871642) (lf 6420178592157042720796) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 6913040483) (lf 130853897093188) (lf 6913040483) (lf 6913040483)) (node (lf 17249067261) (lf 693635711039127572) (lf 17249067261) (lf 17249067261))) (node (node (lf 88255274414894044026257412) (lf 954858787842981934) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1564735) (lf 7896017198347805163550) (lf 1564735) (lf 1564735)) (node (lf 1117020816129425576) (lf 1062942977795899400) (lf 1117020816129425576) (lf 1117020816129425576)) (node (lf 3195179) (lf 990876586591256602) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1597587) (lf 3391859) (lf 990885382684442666) (lf 1597587)) (node (lf 59927477723149) (lf 126456924258376) (lf 59927477723149) (lf 59927477723149)) (node (lf 1744981) (lf 9297996781644673400884) (lf 1744981) (lf 1744981)) (node (lf 16712114389) (lf 1044925280483049484) (lf 16712114389) (lf 16712114389))) (node (node (lf 117110136316053) (lf 810733704162213916) (lf 8707836083671761879100) (lf 117110136316053)) (node (lf 516153) (lf 6198808653873847435288) (lf 516153) (lf 516153)) (node (lf 136354006221012) (lf 693635714461679636) (lf 136354006221012) (lf 136354006221012)) (node (lf 139105067049149) (lf 693635708220506126) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 14832345243) (lf 954870334661230632) (lf 14832345243) (lf 14832345243)) (node (lf 35738222026781) (lf 6862963500321660567580) (lf 35738222026781) (lf 35738222026781)) (node (lf 128108474425509) (lf 4563501064) (lf 128108474425509) (lf 128108474425509)) (node (lf 3547567) (lf 765693305077186580) (lf 3547567) (lf 3547567))) (node (node (lf 1368103) (lf 864790093830291508) (lf 1368103) (lf 1368103)) (node (lf 12819325087) (lf 9150548917749667250206) (lf 12819325087) (lf 12819325087)) (node (lf 139104127639725) (lf 127550328700936) (lf 139104127639725) (lf 139104127639725)) (node (lf 3506485) (lf 1153006175592677402) (lf 3506485) (lf 3506485)))) (node (node (node (lf 1105927) (lf 3359103) (lf 103358656905264) (lf 1105927)) (node (lf 25841409253391) (lf 1117009268907638868) (lf 25841409253391) (lf 25841409253391)) (node (lf 1098999269854716114) (lf 9298194943326812946490) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 2023639) (lf 118753161773068) (lf 2023639) (lf 2023639))) (node (node (lf 14429659287) (lf 1035913685531148316) (lf 999920069864292420) (lf 14429659287)) (node (lf 1564823) (lf 9150296712871999160344) (lf 1564823) (lf 1564823)) (node (lf 53332555767837) (lf 98417699749930) (lf 53332555767837) (lf 53332555767837)) (node (lf 2089087) (lf 972870983906312206) (lf 2089087) (lf 2089087))) (node (node (lf 10671579287) (lf 810742500255236140) (lf 10671579287) (lf 10671579287)) (node (lf 68723570810909) (lf 837755297430192156) (lf 68723570810909) (lf 68723570810909)) (node (lf 128108608643271) (lf 738671705165299720) (lf 128108608643271) (lf 128108608643271)) (node (lf 3293455) (lf 8560136008302017871892) (lf 3293455) (lf 3293455))) (node (node (lf 57727649128485) (lf 1135014320561684532) (lf 57727649128485) (lf 57727649128485)) (node (lf 17248559295) (lf 8486340035802906968104) (lf 17248559295) (lf 17248559295)) (node (lf 140203773452463) (lf 1153043558988234760) (lf 140203773452463) (lf 140203773452463)) (node (lf 3375425) (lf 8707628904894762926116) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1400971) (lf 878297595049787416) (lf 1044943972181000240) (lf 1400971)) (node (lf 1369121227842879528) (lf 1144031966183538774) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 9076798002144061571270) (lf 12013043720) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 9445854497302006923448) (lf 108856349327372) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 14563877013) (lf 878304192522305566) (lf 8560280150977884684358) (lf 14563877013)) (node (lf 8120639513) (lf 963853888912949272) (lf 8120639513) (lf 8120639513)) (node (lf 1576329145255452702) (lf 140746079264816) (lf 1576329145255452702) (lf 1576329145255452702)) (node (lf 9445881521099733975230) (lf 122052099473422) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 105563720745112) (lf 1035922481624170540) (lf 105563720745112) (lf 105563720745112)) (node (lf 106115557138605) (lf 9298122869240100470812) (lf 106115557138605) (lf 106115557138605)) (node (lf 57731273269289) (lf 1044919782924828680) (lf 57731273269289) (lf 57731273269289)) (node (lf 3391773) (lf 8707854076080038838292) (lf 3391773) (lf 3391773))) (node (node (lf 32438747488291) (lf 1116999922454822970) (lf 32438747488291) (lf 32438747488291)) (node (lf 126458200121538) (lf 7084387488397454164012) (lf 126458200121538) (lf 126458200121538)) (node (lf 958515) (lf 130849265795084) (lf 958515) (lf 958515)) (node (lf 3473749) (lf 8560136017098110894116) (lf 3473749) (lf 3473749))))) (node (node (node (node (lf 1138821) (lf 3539301) (lf 990885382684278826) (lf 1138821)) (node (lf 33538124898317) (lf 1135014321366990912) (lf 33538124898317) (lf 33538124898317)) (node (lf 1925259) (lf 954858784957300782) (lf 1925259) (lf 1925259)) (node (lf 8389599349) (lf 990876586591076364) (lf 8389599349) (lf 8389599349))) (node (node (lf 29139004497941) (lf 1116999920173121560) (lf 972880879511175228) (lf 29139004497941)) (node (lf 103916265447589) (lf 1117019164512288870) (lf 103916265447589) (lf 103916265447589)) (node (lf 48933972287513) (lf 127555362160652) (lf 48933972287513) (lf 48933972287513)) (node (lf 68726792364093) (lf 1062970465587003404) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 51129237069837) (lf 774711504212951080) (lf 51129237069837) (lf 51129237069837)) (node (lf 103916399583387) (lf 711654507863588892) (lf 103916399583387) (lf 103916399583387)) (node (lf 15504007331) (lf 999917872518774872) (lf 15504007331) (lf 15504007331)) (node (lf 17249067201) (lf 8559982885914686996500) (lf 17249067201) (lf 17249067201))) (node (node (lf 95119098552453) (lf 95666840535086) (lf 95119098552453) (lf 95119098552453)) (node (lf 8523358271) (lf 9297969747952281223198) (lf 8523358271) (lf 8523358271)) (node (lf 15906726059) (lf 120952453464072) (lf 15906726059) (lf 15906726059)) (node (lf 3359023) (lf 1071941381091885082) (lf 3359023) (lf 3359023)))) (node (node (node (lf 872488965) (lf 3424633) (lf 1153014971685699626) (lf 872488965)) (node (lf 130304812884133) (lf 138551552344136) (lf 130304812884133) (lf 130304812884133)) (node (lf 51132995510293) (lf 9298276004821570879540) (lf 51132995510293) (lf 51132995510293)) (node (lf 16980549813) (lf 93461709930508) (lf 16980549813) (lf 16980549813))) (node (node (lf 7822230220957885309074) (lf 864776899690758172) (lf 9445732868219250393148) (lf 7822230220957885309074)) (node (lf 319511) (lf 702645109585575960) (lf 319511) (lf 319511)) (node (lf 136354006204568) (lf 1044916485397217300) (lf 136354006204568) (lf 136354006204568)) (node (lf 141304224653501) (lf 1153002877057400846) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 14832345237) (lf 1026913083346157608) (lf 14832345237) (lf 14832345237)) (node (lf 68723570860085) (lf 783712101901647900) (lf 68723570860085) (lf 68723570860085)) (node (lf 134706081079461) (lf 122052099014664) (lf 134706081079461) (lf 134706081079461)) (node (lf 3227913) (lf 846758097833033748) (lf 3227913) (lf 3227913))) (node (node (lf 6912598055) (lf 954862086377865268) (lf 6912598055) (lf 6912598055)) (node (lf 17114325151) (lf 1116979577060327454) (lf 17114325151) (lf 17114325151)) (node (lf 139104127590573) (lf 972886377069330440) (lf 139104127590573) (lf 139104127590573)) (node (lf 3424567) (lf 8560262112390119358490) (lf 3424567) (lf 3424567)))) (node (node (node (lf 2617368583) (lf 3506559) (lf 1062952873400696880) (lf 2617368583)) (node (lf 131403384971431) (lf 1144030866671910996) (lf 131403384971431) (lf 131403384971431)) (node (lf 1098999269653364884) (lf 136347495694408) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 113643749955258445950943288) (lf 129749620228108) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 7895918115861830975622) (lf 1134992877333479452) (lf 1044957166320730180) (lf 7895918115861830975622)) (node (lf 2023575) (lf 6862999526919656341528) (lf 2023575) (lf 2023575)) (node (lf 139103053717661) (lf 1112511165160472618) (lf 139103053717661) (lf 139103053717661)) (node (lf 115457138711704186634747966) (lf 118753161773070) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 14966841503) (lf 864785695783780396) (lf 14966841503) (lf 14966841503)) (node (lf 95509714816837451367415836) (lf 8486340029205837201436) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 131407143297191) (lf 891794094777597960) (lf 131407143297191) (lf 131407143297191)) (node (lf 3277077) (lf 990873288056537108) (lf 3277077) (lf 3277077))) (node (node (lf 89464347790445215167578120) (lf 878307492936286266) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (node (lf 1153027620231151800) (lf 92365419773992) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1958125) (lf 84664140283916) (lf 1958125) (lf 1958125)) (node (lf 3522881) (lf 90164517273636) (lf 3522881) (lf 3522881)))) (node (node (node (lf 148436083138566) (lf 878304192119652376) (lf 990910671452045360) (lf 148436083138566)) (node (lf 1466419) (lf 126456924258400) (lf 1466419) (lf 1466419)) (node (lf 9076798001593970114710) (lf 135805256138760) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8523833403) (lf 127550328700940) (lf 8523833403) (lf 8523833403))) (node (node (lf 32437673631771) (lf 107212987498526) (lf 8781695123058330501190) (lf 32437673631771)) (node (lf 16711622837) (lf 7896161310237346398232) (lf 16711622837) (lf 16711622837)) (node (lf 122610177982622) (lf 1112511166368432188) (lf 122610177982622) (lf 122610177982622)) (node (lf 70927023841401) (lf 140746078846990) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 11208532131) (lf 1135001673426501676) (lf 11208532131) (lf 11208532131)) (node (lf 139101174472877) (lf 1134992876326617116) (lf 139101174472877) (lf 139101174472877)) (node (lf 66527500509225) (lf 846766893925957640) (lf 66527500509225) (lf 66527500509225)) (node (lf 3408159) (lf 6936714446720102334490) (lf 3408159) (lf 3408159))) (node (node (lf 1342104577746755618) (lf 1144021520219095098) (lf 1342104577746755618) (lf 1342104577746755618)) (node (lf 1035945575395639430) (lf 9298023798844391161900) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 111830139851395718072385586) (lf 81367081844748) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (node (lf 3424599) (lf 972867685371641892) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 1138823) (lf 3539303) (lf 1153014971685535786) (lf 1138823)) (node (lf 26941055082509) (lf 116561319460936) (lf 26941055082509) (lf 26941055082509)) (node (lf 565261) (lf 9150611976940543574062) (lf 565261) (lf 565261)) (node (lf 8389566565) (lf 1153006175592333324) (lf 8389566565) (lf 8389566565))) (node (node (lf 46732801187861) (lf 1144021517937393688) (lf 1062952873400762428) (lf 46732801187861)) (node (lf 134702859460773) (lf 1144040762276560998) (lf 134702859460773) (lf 134702859460773)) (node (lf 66526963769369) (lf 130853897093132) (lf 66526963769369) (lf 66526963769369)) (node (lf 114852675792889672121417788) (lf 1062971565098647564) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 51131384569877) (lf 810740301231980584) (lf 51131384569877) (lf 51131384569877)) (node (lf 7010609527555859234970) (lf 9371657643955939688476) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 55531981545509) (lf 1112519965682810988) (lf 55531981545509) (lf 55531981545509)) (node (lf 17249018049) (lf 6936714443421567451156) (lf 17249018049) (lf 17249018049))) (node (node (lf 125905692565637) (lf 1035923581135798318) (lf 125905692565637) (lf 125905692565637)) (node (lf 4228243487) (lf 8412553054010376405022) (lf 4228243487) (lf 4228243487)) (node (lf 16846250155) (lf 140746078683144) (lf 16846250155) (lf 16846250155)) (node (lf 3211569) (lf 8191201130125690634266) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1409392645) (lf 3539321) (lf 8191327239711350259754) (lf 1409392645)) (node (lf 1062952877763674276) (lf 963886881576763476) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 102762974726248130400518164) (lf 8412670162993851039802) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 9298276040562678857908) (lf 990885382684229644) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 1237015) (lf 954848892238331932) (lf 1062958370958917700) (lf 1237015)) (node (lf 1564857) (lf 9297861658262689251352) (lf 1564857) (lf 1564857)) (node (lf 14832853147) (lf 972862189894041626) (lf 14832853147) (lf 14832853147)) (node (lf 139104664395965) (lf 990876586591076366) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 1302559) (lf 1116985075893731368) (lf 1302559) (lf 1302559)) (node (lf 35738221977645) (lf 9371729701549977747484) (lf 35738221977645) (lf 35738221977645)) (node (lf 1099008066820260004) (lf 140746078388232) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3195149) (lf 990873288056373268) (lf 3195149) (lf 3195149))) (node (node (lf 15503515811) (lf 107214464090164) (lf 15503515811) (lf 15503515811)) (node (lf 70922862567473) (lf 8412490009113151242280) (lf 70922862567473) (lf 70922862567473)) (node (lf 201219084509286) (lf 1071965570347876360) (lf 201219084509286) (lf 201219084509286)) (node (lf 3359035) (lf 8560280126788628873242) (lf 3359035) (lf 3359035)))) (node (node (node (lf 40133852209159) (lf 878287699444989976) (lf 118753161936944) (lf 40133852209159)) (node (lf 130853629149350) (lf 1026938375871692886) (lf 130853629149350) (lf 130853629149350)) (node (lf 103367511432038939215151126) (lf 1117009263874277460) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 141303956283609) (lf 891816085010481164) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 10330573011789929414664) (lf 756691608145297438) (lf 1071984262045827140) (lf 10330573011789929414664)) (node (lf 3825639465) (lf 837753098406936600) (lf 3825639465) (lf 3825639465)) (node (lf 1135028616763703452) (lf 12013043760) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 141304358985967) (lf 103358656905230) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 12953313437) (lf 954857688331354156) (lf 12953313437) (lf 12953313437)) (node (lf 106115557187741) (lf 954848888547246108) (lf 106115557187741) (lf 106115557187741)) (node (lf 9076870068535266164902) (lf 1044916484389896200) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3424537) (lf 1071938082557165588) (lf 3424537) (lf 3424537))) (node (node (lf 128105521160357) (lf 954870335869190202) (lf 128105521160357) (lf 128105521160357)) (node (lf 5704851525) (lf 1134999473396383784) (lf 5704851525) (lf 5704851525)) (node (lf 17248919785) (lf 103358119657484) (lf 17248919785) (lf 17248919785)) (node (lf 3293509) (lf 1044925280483147812) (lf 3293509) (lf 3293509)))) (node (node (node (lf 1204243) (lf 107212584845336) (lf 1071975465952673840) (lf 1204243)) (node (lf 1482931) (lf 138551552344160) (lf 1482931) (lf 1482931)) (node (lf 66526426882133) (lf 98417296834572) (lf 66526426882133) (lf 66526426882133)) (node (lf 16980598971) (lf 972886377069330444) (lf 16980598971) (lf 16980598971))) (node (node (lf 1270046982634954770) (lf 963877533244899358) (lf 8781650096957661364312) (lf 1270046982634954770)) (node (lf 12416524441) (lf 963853889584152600) (lf 12416524441) (lf 12416524441)) (node (lf 70925010329689) (lf 135804182265924) (lf 70925010329689) (lf 70925010329689)) (node (lf 70927023808577) (lf 1153042459476590606) (lf 70927023808577) (lf 70927023808577))) (node (node (lf 15235113123) (lf 810743599766863918) (lf 15235113123) (lf 15235113123)) (node (lf 139100905971869) (lf 9298275991627431346204) (lf 139100905971869) (lf 139100905971869)) (node (lf 128108608659625) (lf 1044925280483049480) (lf 128108608659625) (lf 128108608659625)) (node (lf 3309861) (lf 765696602269892634) (lf 3309861) (lf 3309861))) (node (node (lf 8633859947400709554314) (lf 954870336271843392) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 57730333745223) (lf 9372080991117006307372) (lf 57730333745223) (lf 57730333745223)) (node (lf 2007251) (lf 972858889278226444) (lf 2007251) (lf 2007251)) (node (lf 3277145) (lf 1062939679261229092) (lf 3277145) (lf 3277145)))))) (node (node (node (node (node (lf 155653) (lf 3408225) (lf 8707836070477622345764) (lf 155653)) (node (lf 26941055131685) (lf 1026926277485690944) (lf 26941055131685) (lf 26941055131685)) (node (lf 57729259970569) (lf 9150422825756193669166) (lf 57729259970569) (lf 57729259970569)) (node (lf 2056419) (lf 1071938082556772364) (lf 2056419) (lf 2056419))) (node (node (lf 10134659219) (lf 83572212629528) (lf 1153042459476590640) (lf 10134659219)) (node (lf 33538661720085) (lf 1117018061242564708) (lf 33538661720085) (lf 33538661720085)) (node (lf 66526426882121) (lf 7986348044) (lf 66526426882121) (lf 66526426882121)) (node (lf 16846119099) (lf 990910671452045324) (lf 16846119099) (lf 16846119099))) (node (node (lf 8043618171440365453450) (lf 1035914785042776094) (lf 9445777921807710224476) (lf 8043618171440365453450)) (node (lf 33539064422427) (lf 1134990677303361560) (lf 33539064422427) (lf 33539064422427)) (node (lf 1585337444088922200) (lf 135805256138820) (lf 1585337444088922200) (lf 1585337444088922200)) (node (lf 70926620958785) (lf 6272586620770541846548) (lf 70926620958785) (lf 70926620958785))) (node (node (lf 55528894341157) (lf 878307492130979886) (lf 55528894341157) (lf 55528894341157)) (node (lf 9298023808194401632412) (lf 783713203023888414) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 15638241449) (lf 891806189405683720) (lf 15638241449) (lf 15638241449)) (node (lf 3506473) (lf 846761396367917082) (lf 3506473) (lf 3506473)))) (node (node (node (lf 1335435) (lf 3309935) (lf 9445579735936314867754) (lf 1335435)) (node (lf 33538124849165) (lf 125353654517832) (lf 33538124849165) (lf 33538124849165)) (node (lf 14430150867) (lf 8412553066105004310580) (lf 14430150867) (lf 14430150867)) (node (lf 7852433461) (lf 891802890870751244) (lf 7852433461) (lf 7852433461))) (node (node (lf 99516339658901) (lf 878296495806578716) (lf 8117540273311982485564) (lf 99516339658901)) (node (lf 9002857885867424759956) (lf 1144052853146370172) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 119311441764505) (lf 129754385448974) (lf 119311441764505) (lf 119311441764505)) (node (lf 141304224768189) (lf 1071986461069115404) (lf 141304224768189) (lf 141304224768189))) (node (node (lf 10478164998020038557708) (lf 92368305455144) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 1548349) (lf 8412471988117571960860) (lf 1548349) (lf 1548349)) (node (lf 107598678076773038304280644) (lf 93461307031560) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3416479) (lf 8560027921910960783380) (lf 3416479) (lf 3416479))) (node (node (lf 8412526037914533249156) (lf 1144009972192886830) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 12953575583) (lf 1134993975838048286) (lf 12953575583) (lf 12953575583)) (node (lf 16980484331) (lf 118753161936904) (lf 16980484331) (lf 16980484331)) (node (lf 3391797) (lf 1044919782925172762) (lf 3391797) (lf 3391797)))) (node (node (node (lf 4630814725) (lf 3416479) (lf 9445723851124390985770) (lf 4630814725)) (node (lf 61026184060971) (lf 1035944471856726100) (lf 61026184060971) (lf 61026184060971)) (node (lf 121510599237781) (lf 8486529196882861523002) (lf 121510599237781) (lf 121510599237781)) (node (lf 2040055) (lf 103358119936012) (lf 2040055) (lf 2040055))) (node (node (lf 5838725143) (lf 107212853477404) (lf 1062968266563715140) (lf 5838725143)) (node (lf 1466535) (lf 7895918115857467949080) (lf 1466535) (lf 1466535)) (node (lf 16846119067) (lf 135800692441124) (lf 16846119067) (lf 16846119067)) (node (lf 9445872513899808129212) (lf 972867685371379726) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 10551960982613777399830) (lf 1144021519011135528) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 68723839311901) (lf 8486313007608072929308) (lf 68723839311901) (lf 68723839311901)) (node (lf 108203214755541699262988326) (lf 127550328258568) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3211535) (lf 846758098370002964) (lf 3211535) (lf 3211535))) (node (node (lf 26940786663433) (lf 1116991672963498036) (lf 26940786663433) (lf 26940786663433)) (node (lf 11806492703664705568816) (lf 8412526037910170271784) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 17114718439) (lf 1044956066809085960) (lf 17114718439) (lf 17114718439)) (node (lf 3277117) (lf 765702101170208804) (lf 3277117) (lf 3277117)))) (node (node (node (lf 9740205152083657170950) (lf 774702708119928856) (lf 130849266237488) (lf 9740205152083657170950)) (node (lf 35737416622125) (lf 1135024763170685014) (lf 35737416622125) (lf 35737416622125)) (node (lf 122610110881943) (lf 12012584968) (lf 122610110881943) (lf 122610110881943)) (node (lf 9445854497302812360888) (lf 1062952873400696844) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 10268893333) (lf 810734803673841694) (lf 8191327255104513048646) (lf 10268893333)) (node (lf 8120705081) (lf 8486340027006813945880) (lf 8120705081) (lf 8120705081)) (node (lf 69825498701855) (lf 129754385449008) (lf 69825498701855) (lf 69825498701855)) (node (lf 140203773386943) (lf 108856349327374) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 12953297049) (lf 107213927219244) (lf 12953297049) (lf 12953297049)) (node (lf 103916399599773) (lf 1134992876326420508) (lf 103916399599773) (lf 103916399599773)) (node (lf 57731273498665) (lf 84666958954504) (lf 57731273498665) (lf 57731273498665)) (node (lf 3195163) (lf 8707836061681529323540) (lf 3195163) (lf 3195163))) (node (node (lf 127555698237604) (lf 1026927929907249210) (lf 127555698237604) (lf 127555698237604)) (node (lf 56630687899719) (lf 783720897994670124) (lf 56630687899719) (lf 56630687899719)) (node (lf 1007733) (lf 122052099031052) (lf 1007733) (lf 1007733)) (node (lf 3342663) (lf 7969840206738331500580) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 286739) (lf 3539297) (lf 846770192460939306) (lf 286739)) (node (lf 33538124898341) (lf 1116998270033264704) (lf 33538124898341) (lf 33538124898341)) (node (lf 1925315) (lf 1035923578652524590) (lf 1925315) (lf 1925315)) (node (lf 1859763) (lf 84666958954508) (lf 1859763) (lf 1859763))) (node (node (lf 14161240211) (lf 1035911486507892760) (lf 1071986461069115440) (lf 14161240211)) (node (lf 93091568025198314593337364) (lf 1144039659006836836) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 66526963769429) (lf 118753161797644) (lf 66526963769429) (lf 66526963769429)) (node (lf 70926889492573) (lf 1071975465952673804) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 33537051025429) (lf 1135014319085289502) (lf 33537051025429) (lf 33537051025429)) (node (lf 94905178124558541550665770) (lf 6641539521041959993372) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 15504023779) (lf 135805658841156) (lf 15504023779) (lf 15504023779)) (node (lf 141304359002305) (lf 7969687075554907602964) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 95119098552483) (lf 954870335063883822) (lf 95119098552483) (lf 95119098552483)) (node (lf 4362592315) (lf 810734800788160542) (lf 4362592315) (lf 4362592315)) (node (lf 16040960235) (lf 4563795976) (lf 16040960235) (lf 16040960235)) (node (lf 3244331) (lf 999883785980215322) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1597603) (lf 3252619) (lf 1044928579018194986) (lf 1597603)) (node (lf 103915460059301) (lf 136348770959432) (lf 103915460059301) (lf 103915460059301)) (node (lf 51133264076869) (lf 9298122882434240004148) (lf 51133264076869) (lf 51133264076869)) (node (lf 16712114357) (lf 1062939679260966924) (lf 16712114357) (lf 16712114357))) (node (node (lf 117110136348821) (lf 878300893853155356) (lf 8781623059966734303292) (lf 117110136348821)) (node (lf 466967) (lf 6420169582758764707864) (lf 466967) (lf 466967)) (node (lf 119311374647448) (lf 806237801720135700) (lf 119311374647448) (lf 119311374647448)) (node (lf 141304224719085) (lf 81368424022030) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 121506572230805) (lf 963862688562855976) (lf 121506572230805) (lf 121506572230805)) (node (lf 68723839311931) (lf 6641611578635998052380) (lf 68723839311931) (lf 68723839311931)) (node (lf 130307497681061) (lf 108856348868616) (lf 130307497681061) (lf 130307497681061)) (node (lf 3383707) (lf 7969759133148945661972) (lf 3383707) (lf 3383707))) (node (node (lf 3154452519) (lf 878307492533633076) (lf 3154452519) (lf 3154452519)) (node (lf 17114325179) (lf 9298122870339612098590) (lf 17114325179) (lf 17114325179)) (node (lf 16980484325) (lf 129749620391944) (lf 16980484325) (lf 16980484325)) (node (lf 3522869) (lf 8707755000186771390490) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1006706695) (lf 3383707) (lf 972880879511109680) (lf 1006706695)) (node (lf 61026049810447) (lf 1135023663659057236) (lf 61026049810447) (lf 61026049810447)) (node (lf 990910679573217428) (lf 9298276008120105762874) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 2039929) (lf 120952453464076) (lf 2039929) (lf 2039929))) (node (node (lf 14429642899) (lf 1035935127148740636) (lf 1044956066809086020) (lf 14429642899)) (node (lf 2023615) (lf 9297870665461944008728) (lf 2023615) (lf 2023615)) (node (lf 8389402717) (lf 972870983906385962) (lf 8389402717) (lf 8389402717)) (node (lf 70927023726687) (lf 1062942977795899406) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 12819095707) (lf 878300894926897196) (lf 12819095707) (lf 12819095707)) (node (lf 68723570745373) (lf 7822257242551085383708) (lf 68723570745373) (lf 68723570745373)) (node (lf 131407277777095) (lf 81367081844744) (lf 131407277777095) (lf 131407277777095)) (node (lf 3326223) (lf 8707709960891962720276) (lf 3326223) (lf 3326223))) (node (node (lf 57727112224777) (lf 1144013270727770164) (lf 57727112224777) (lf 57727112224777)) (node (lf 12953559225) (lf 9371783751342576058408) (lf 12953559225) (lf 12953559225)) (node (lf 1144045712696983726) (lf 1062977062656868360) (lf 1144045712696983726) (lf 1144045712696983726)) (node (lf 3408193) (lf 8781415881189735350308) (lf 3408193) (lf 3408193)))) (node (node (node (lf 3020136461) (lf 810731505138958360) (lf 1062958370958917680) (lf 3020136461)) (node (lf 1369129474381430828) (lf 125353654517856) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 9076798002144061571222) (lf 16576446472) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2056315) (lf 118753161936908) (lf 2056315) (lf 2056315))) (node (node (lf 14564139161) (lf 864777999202385950) (lf 8707854103567829532742) (lf 14564139161)) (node (lf 12953526453) (lf 83569326751768) (lf 12953526453) (lf 12953526453)) (node (lf 140202699612375) (lf 103366106054716) (lf 140202699612375) (lf 140202699612375)) (node (lf 9445881518900173848766) (lf 127550328700942) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 2885984291) (lf 1035935128222482476) (lf 2885984291) (lf 2885984291)) (node (lf 106115557138589) (lf 9371909845535072895004) (lf 106115557138589) (lf 106115557138589)) (node (lf 66527500738633) (lf 1153006175592333320) (lf 66527500738633) (lf 66527500738633)) (node (lf 3440925) (lf 9445723839029763080212) (lf 3440925) (lf 3440925))) (node (node (lf 10994520702001000833058) (lf 1135009370007896122) (lf 10994520702001000833058) (lf 10994520702001000833058)) (node (lf 117661100425350) (lf 837764095133827116) (lf 117661100425350) (lf 117661100425350)) (node (lf 1007715) (lf 140746078404620) (lf 1007715) (lf 1007715)) (node (lf 3490133) (lf 8707709969688055742500) (lf 3490133) (lf 3490133))))) (node (node (node (node (lf 1204357) (lf 3359079) (lf 999892582073237546) (lf 1204357)) (node (lf 59927477723179) (lf 1144019867797536832) (lf 59927477723179) (lf 59927477723179)) (node (lf 128657491771530) (lf 1116988373153349678) (lf 128657491771530) (lf 128657491771530)) (node (lf 8121131109) (lf 1044919782924828684) (lf 8121131109) (lf 8121131109))) (node (node (lf 46731190542357) (lf 1134990678310223896) (lf 990895278289092668) (lf 46731190542357)) (node (lf 103916265447573) (lf 1135033559263707238) (lf 103916265447573) (lf 103916265447573)) (node (lf 66526426865689) (lf 135805256138764) (lf 66526426865689) (lf 66526426865689)) (node (lf 114852675792889672658419804) (lf 1071977664975962124) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 51131384569883) (lf 878296496611885096) (lf 51131384569883) (lf 51131384569883)) (node (lf 138001394393259) (lf 7895918118056491204636) (lf 138001394393259) (lf 138001394393259)) (node (lf 8634112179769926238370) (lf 1071975466556833880) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 17249050873) (lf 8707556838504631844884) (lf 17249050873) (lf 17249050873))) (node (node (lf 125905692598437) (lf 107214061436974) (lf 125905692598437) (lf 125905692598437)) (node (lf 4228341807) (lf 837756396941819934) (lf 4228341807) (lf 4228341807)) (node (lf 16040943843) (lf 127550328537096) (lf 16040943843) (lf 16040943843)) (node (lf 3408175) (lf 1153006175592513562) (lf 3408175) (lf 3408175)))) (node (node (node (lf 1409359877) (lf 3449251) (lf 8117459198623085019178) (lf 1409359877)) (node (lf 103365704237220) (lf 139647305891912) (lf 103365704237220) (lf 103365704237220)) (node (lf 102762974726248130400632900) (lf 102261024423994) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16443547861) (lf 846770192460890124) (lf 16443547861) (lf 16443547861))) (node (node (lf 7822230218758660702340) (lf 878307490923020316) (lf 972886377069330500) (lf 7822230218758660702340)) (node (lf 974871) (lf 7895909108658213191704) (lf 974871) (lf 974871)) (node (lf 14967087323) (lf 98416625844250) (lf 14967087323) (lf 14967087323)) (node (lf 141304224522429) (lf 84665616777230) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 14832607389) (lf 1026927928699289640) (lf 14832607389) (lf 14832607389)) (node (lf 33539064438813) (lf 7895990175650529263644) (lf 33539064438813) (lf 33539064438813)) (node (lf 1099008067021611234) (lf 127550328242184) (lf 1099008067021611234) (lf 1099008067021611234)) (node (lf 3260681) (lf 81368424251412) (lf 3260681) (lf 3260681))) (node (node (lf 11745435815) (lf 954870335466537012) (lf 11745435815) (lf 11745435815)) (node (lf 1581121) (lf 1134993975838244894) (lf 1581121) (lf 1581121)) (node (lf 1135037413930598572) (lf 990900775847247880) (lf 1135037413930598572) (lf 1135037413930598572)) (node (lf 3473719) (lf 8707836064980064206874) (lf 3473719) (lf 3473719)))) (node (node (node (lf 4764852231) (lf 3539327) (lf 1071960072789655600) (lf 4764852231)) (node (lf 131404458746027) (lf 117657073090646) (lf 131404458746027) (lf 131404458746027)) (node (lf 1098999269854716052) (lf 139646433230920) (lf 1098999269854716052) (lf 1098999269854716052)) (node (lf 113643749955258445950812216) (lf 130849266073612) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 1253401) (lf 1135014318951071772) (lf 1062971565098647620) (lf 1253401)) (node (lf 9076653869361316282518) (lf 7896017195049270280216) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 138553297944788) (lf 1044933531249999914) (lf 138553297944788) (lf 138553297944788)) (node (lf 115457138711704186634616894) (lf 120952453464078) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 999903581552459926) (lf 878307491996762156) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 95509714830349899516968988) (lf 9150422815860589019164) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 9076870068535266394310) (lf 972858889278226440) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3293461) (lf 999880487445495828) (lf 3293461) (lf 3293461))) (node (node (lf 89464347826474012186542088) (lf 102263910105146) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 1630403) (lf 1026913080728682536) (lf 1630403) (lf 1630403)) (node (lf 17248936169) (lf 90162369511436) (lf 17248936169) (lf 17248936169)) (node (lf 3547567) (lf 972867685371478052) (lf 3547567) (lf 3547567)))) (node (node (node (lf 148437156880390) (lf 864774700667502616) (lf 999917870841004080) (lf 148437156880390)) (node (lf 434227) (lf 136348770959456) (lf 434227) (lf 434227)) (node (lf 1777753) (lf 129754385448968) (lf 1777753) (lf 1777753)) (node (lf 17114833147) (lf 129749620391948) (lf 17114833147) (lf 17114833147))) (node (node (lf 32437673615379) (lf 954849991749959710) (lf 8560280160873489334360) (lf 32437673615379)) (node (lf 12953526441) (lf 954846690329395224) (lf 12953526441) (lf 12953526441)) (node (lf 139652943790238) (lf 135802974158916) (lf 139652943790238) (lf 139652943790238)) (node (lf 70927023841377) (lf 990900775847247886) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 11476967587) (lf 1135014320024813612) (lf 11476967587) (lf 11476967587)) (node (lf 139101174472861) (lf 1144000075715575836) (lf 139101174472861) (lf 139101174472861)) (node (lf 13282128667113555558440) (lf 90164517175304) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3440927) (lf 738675005847797786) (lf 3440927) (lf 3440927))) (node (node (lf 1342104577880973346) (lf 105562444988480) (lf 1342104577880973346) (lf 1342104577880973346)) (node (lf 48933166964805) (lf 9371810775139363586092) (lf 48933166964805) (lf 48933166964805)) (node (lf 2023669) (lf 846758097832804364) (lf 2023669) (lf 2023669)) (node (lf 3473751) (lf 990882084149559332) (lf 3473751) (lf 3473751))))) (node (node (node (node (lf 1204359) (lf 3178857) (lf 846770192997908522) (lf 1204359)) (node (lf 59926672416805) (lf 117657073008712) (lf 59926672416805) (lf 59926672416805)) (node (lf 893021) (lf 9150620984139798331438) (lf 893021) (lf 893021)) (node (lf 8389566549) (lf 765702099425329164) (lf 8389566549) (lf 8389566549))) (node (node (lf 83417800140907063963435012) (lf 711654512359882780) (lf 1071960072789721148) (lf 83417800140907063963435012)) (node (lf 134702859460757) (lf 1135043454868357240) (lf 134702859460757) (lf 134702859460757)) (node (lf 66526426767385) (lf 140749501890572) (lf 66526426767385) (lf 66526426767385)) (node (lf 114852565098911132447113276) (lf 1071978764487606284) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 51131384569869) (lf 878300894658461736) (lf 51131384569869) (lf 51131384569869)) (node (lf 9224227824150620029098) (lf 6346436651858344083484) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 59930430971973) (lf 939622408) (lf 59930430971973) (lf 59930430971973)) (node (lf 1157564759124410560) (lf 738671707312914452) (lf 1157564759124410560) (lf 1157564759124410560))) (node (node (lf 125906229436549) (lf 1116988374428614702) (lf 125906229436549) (lf 125906229436549)) (node (lf 8523341871) (lf 8486340030305348829214) (lf 8523341871) (lf 8523341871)) (node (lf 1941613) (lf 103358656905224) (lf 1941613) (lf 1941613)) (node (lf 3244337) (lf 9445579727140221845530) (lf 3244337) (lf 3244337)))) (node (node (node (lf 2483134469) (lf 3187075) (lf 8560262121186212380714) (lf 2483134469)) (node (lf 129754989961380) (lf 116557561462868) (lf 129754989961380) (lf 129754989961380)) (node (lf 121510599237843) (lf 8486457139288823463994) (lf 121510599237843) (lf 121510599237843)) (node (lf 991351) (lf 1044928579017981964) (lf 991351) (lf 991351))) (node (node (lf 2080579607) (lf 954870333855924252) (lf 1153030364848504900) (lf 2080579607)) (node (lf 1515687) (lf 6198817661073102192664) (lf 1515687) (lf 1515687)) (node (lf 14967070931) (lf 1112511164086730778) (lf 14967070931) (lf 14967070931)) (node (lf 139104127525053) (lf 1071941381091704846) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 17044242358287) (lf 1116999921246863400) (lf 17044242358287) (lf 17044242358287)) (node (lf 35738221977629) (lf 6862999529118679597084) (lf 35738221977629) (lf 35738221977629)) (node (lf 1099008067021611172) (lf 81365202747400) (lf 1099008067021611172) (lf 1099008067021611172)) (node (lf 3244301) (lf 999880487445331988) (lf 3244301) (lf 3244301))) (node (node (lf 11745419399) (lf 1026919680415924276) (lf 11745419399) (lf 11745419399)) (node (lf 11806208975238779568176) (lf 9150368779262130241576) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 201218077802542) (lf 990910671452045320) (lf 201218077802542) (lf 201218077802542)) (node (lf 3391803) (lf 8707854079378573721626) (lf 3391803) (lf 3391803)))) (node (node (node (lf 40134926082057) (lf 711652313336627224) (lf 120952453627952) (lf 40134926082057)) (node (lf 130854635823274) (lf 1035945571368353878) (lf 130854635823274) (lf 130854635823274)) (node (lf 103367511432038939215052822) (lf 1117010363385905238) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 136905641238745) (lf 972880879511109644) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 10330573028832560988180) (lf 774706006654812190) (lf 1153049056546455620) (lf 10330573028832560988180)) (node (lf 3825639449) (lf 7822257240352062128152) (lf 3825639449) (lf 3825639449)) (node (lf 138553297895580) (lf 16576446512) (lf 138553297895580) (lf 138553297895580)) (node (lf 141304358985951) (lf 972880879511109646) (lf 141304358985951) (lf 141304358985951))) (node (node (lf 1302681) (lf 954870334929666092) (lf 1302681) (lf 1302681)) (node (lf 139101174472891) (lf 963856087936204828) (lf 139101174472891) (lf 139101174472891)) (node (lf 9076870067985174806694) (lf 1062930883167813640) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3473689) (lf 1153002877057794068) (lf 3473689) (lf 3473689))) (node (node (lf 101166412513444) (lf 963872584167505978) (lf 101166412513444) (lf 101166412513444)) (node (lf 6778593349) (lf 1144006672785342504) (lf 6778593349) (lf 6778593349)) (node (lf 1941737) (lf 4563517452) (lf 1941737) (lf 1941737)) (node (lf 3162439) (lf 1062939679261065252) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1543675923) (lf 954846693215076376) (lf 1153040260453302320) (lf 1543675923)) (node (lf 1532083) (lf 139647305891936) (lf 1532083) (lf 1532083)) (node (lf 48934106603545) (lf 98417699536908) (lf 48934106603545) (lf 48934106603545)) (node (lf 17114816747) (lf 990900775847247884) (lf 17114816747) (lf 17114816747))) (node (node (lf 1270046982769172498) (lf 86870747512862) (lf 8781695132953935151192) (lf 1270046982769172498)) (node (lf 16711622825) (lf 9150548914451132366872) (lf 16711622825) (lf 16711622825)) (node (lf 70925010313305) (lf 135804584968260) (lf 70925010313305) (lf 70925010313305)) (node (lf 70927023611969) (lf 1153043558988234766) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 1351717) (lf 878300895061114926) (lf 1351717) (lf 1351717)) (node (lf 139100905906333) (lf 9372062967922403770396) (lf 139100905906333) (lf 139100905906333)) (node (lf 16712016103) (lf 1062939679260966920) (lf 16712016103) (lf 16712016103)) (node (lf 3375401) (lf 6936741468317866606618) (lf 3375401) (lf 3375401))) (node (node (lf 8633913991695816810634) (lf 963875882702389312) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 48933166964745) (lf 9297969756748374245422) (lf 48933166964745) (lf 48933166964745)) (node (lf 2007219) (lf 990873288056143884) (lf 2007219) (lf 2007219)) (node (lf 3277151) (lf 1071946878650187812) (lf 3277151) (lf 3277151)))))) (node (node (node (node (node (lf 286725) (lf 3440993) (lf 9445705833427346587684) (lf 286725)) (node (lf 33538393350187) (lf 1026927930309902400) (lf 33538393350187) (lf 33538393350187)) (node (lf 57730333745161) (lf 864786790799114286) (lf 57730333745161) (lf 57730333745161)) (node (lf 2056403) (lf 1153002877057400844) (lf 2056403) (lf 2056403))) (node (node (lf 10403094675) (lf 107212585041944) (lf 1044957166320730160) (lf 10403094675)) (node (lf 64324987297813) (lf 1117018065000661092) (lf 64324987297813) (lf 64324987297813)) (node (lf 48934106505241) (lf 16576282636) (lf 48934106505241) (lf 48934106505241)) (node (lf 9372081034554964132026) (lf 999917870841004044) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 8043618172539877081226) (lf 1116979578335592478) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 67624059232283) (lf 9298194924635115274264) (lf 67624059232283) (lf 67624059232283)) (node (lf 1585337444088905816) (lf 129754385449028) (lf 1585337444088905816) (lf 1585337444088905816)) (node (lf 14167680482238421270592) (lf 693635709696950292) (lf 14167680482238421270592) (lf 14167680482238421270592))) (node (node (lf 88253503491431971867082756) (lf 95666840338478) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 9298010295745849426076) (lf 6862999530218191224862) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 136904835899561) (lf 972870983906312200) (lf 136904835899561) (lf 136904835899561)) (node (lf 3522857) (lf 84666959134746) (lf 3522857) (lf 3522857)))) (node (node (node (lf 1597579) (lf 3342703) (lf 891806189405896746) (lf 1597579)) (node (lf 59927477723173) (lf 125357412614216) (lf 59927477723173) (lf 59927477723173)) (node (lf 14430134419) (lf 8486340042399976734772) (lf 14430134419) (lf 14430134419)) (node (lf 16980582645) (lf 972867685371379724) (lf 16980582645) (lf 16980582645))) (node (node (lf 117108525703317) (lf 783712106397941788) (lf 8191327249606954909756) (lf 117108525703317)) (node (lf 9002839869819446395028) (lf 1144052856904466556) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 136903762043033) (lf 130853897093134) (lf 136903762043033) (lf 136903762043033)) (node (lf 139105067180253) (lf 1153051255569743884) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 10537361557) (lf 107213658587176) (lf 10537361557) (lf 10537361557)) (node (lf 35738222026805) (lf 8486258964412544385052) (lf 35738222026805) (lf 35738222026805)) (node (lf 107598678076773038304280612) (lf 3221323784) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3449251) (lf 765693303735009300) (lf 3449251) (lf 3449251))) (node (node (lf 8412526040113556504708) (lf 837768496066019380) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 17114341567) (lf 954849988864278558) (lf 17114341567) (lf 17114341567)) (node (lf 15906726061) (lf 120952453627912) (lf 15906726061) (lf 15906726061)) (node (lf 3424565) (lf 1062934181703090202) (lf 3424565) (lf 3424565)))) (node (node (node (lf 11074183301) (lf 3441021) (lf 9445795908718429044778) (lf 11074183301)) (node (lf 61026184060967) (lf 1035944475614822484) (lf 61026184060967) (lf 61026184060967)) (node (lf 134704738771093) (lf 9298185936127558189114) (lf 134704738771093) (lf 134704738771093)) (node (lf 2089207) (lf 4563795980) (lf 2089207) (lf 2089207))) (node (node (lf 10268893331) (lf 1026906486276390940) (lf 1071975465952673860) (lf 10268893331)) (node (lf 1466519) (lf 711652310450946072) (lf 1466519) (lf 1466519)) (node (lf 1810525) (lf 972867687452180516) (lf 1810525) (lf 1810525)) (node (lf 9335178535360133824700) (lf 1071946878649925646) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 10551960982613777399822) (lf 783720902490964012) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 33538661785629) (lf 9150395794262824747036) (lf 33538661785629) (lf 33538661785629)) (node (lf 108203214782563297027211302) (lf 140746078404616) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3244303) (lf 7969840197942238478356) (lf 3244303) (lf 3244303))) (node (node (lf 57727112241161) (lf 1116999922052169780) (lf 57727112241161) (lf 57727112241161)) (node (lf 11806492703664571351088) (lf 9371756729744811786280) (lf 11806492703664571351088) (lf 11806492703664571351088)) (node (lf 16040911023) (lf 1062970465587003400) (lf 16040911023) (lf 16040911023)) (node (lf 3309885) (lf 7969759141945038684196) (lf 3309885) (lf 3309885)))) (node (node (node (lf 9740205152083657170948) (lf 878296495538143256) (lf 140746078847024) (lf 9740205152083657170948)) (node (lf 35737416622121) (lf 1135024766928781398) (lf 35737416622121) (lf 35737416622121)) (node (lf 119311441649815) (lf 16575987720) (lf 119311441649815) (lf 119311441649815)) (node (lf 9445854497302812229816) (lf 1071960072789655564) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 14563877015) (lf 878300893987373086) (lf 8560262136579375169606) (lf 14563877015)) (node (lf 3825541145) (lf 9150422813661565763608) (lf 3825541145) (lf 3825541145)) (node (lf 69825364418591) (lf 130853897093168) (lf 69825364418591) (lf 69825364418591)) (node (lf 9445881521099734106334) (lf 118753161936910) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 1581213) (lf 1026915282369413164) (lf 1581213) (lf 1581213)) (node (lf 139100906021037) (lf 963856088607408156) (lf 139100906021037) (lf 139100906021037)) (node (lf 66527500755017) (lf 972862187813158920) (lf 66527500755017) (lf 66527500755017)) (node (lf 3277083) (lf 8191345242015231868948) (lf 3277083) (lf 3277083))) (node (node (lf 1400875) (lf 1035930178205564986) (lf 1400875) (lf 1400875)) (node (lf 1468220762355195910) (lf 8486285994806401679404) (lf 1468220762355195910) (lf 1468220762355195910)) (node (lf 958563) (lf 127550328258572) (lf 958563) (lf 958563)) (node (lf 3490121) (lf 8117414159328276348964) (lf 3490121) (lf 3490121))))) (node (node (node (node (lf 1161947396767268868) (lf 3391845) (lf 93463052156970) (lf 1161947396767268868)) (node (lf 24741897609229) (lf 1116999922857476160) (lf 24741897609229) (lf 24741897609229)) (node (lf 1925339) (lf 1116988373153153070) (lf 1925339) (lf 1925339)) (node (lf 9224480056518695862450) (lf 891797393312530444) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 7748434236364146507923) (lf 1035935126880305176) (lf 1153052355081388080) (lf 7748434236364146507923)) (node (lf 93091568007182266614972436) (lf 1144039662764933220) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 53332287332377) (lf 118755242475532) (lf 53332287332377) (lf 53332287332377)) (node (lf 70926889492541) (lf 1153040260453302284) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 51129237069845) (lf 1144001176099864606) (lf 51129237069845) (lf 51129237069845)) (node (lf 94905178124558541550665754) (lf 6862900449926877265948) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 15772459235) (lf 140754065293380) (lf 15772459235) (lf 15772459235)) (node (lf 17249067257) (lf 8117261028144852451348) (lf 17249067257) (lf 17249067257))) (node (node (lf 125906229436579) (lf 963865987097739310) (lf 125906229436579) (lf 125906229436579)) (node (lf 4362592303) (lf 8486313008707584557086) (lf 4362592303) (lf 4362592303)) (node (lf 15906726115) (lf 108856349163528) (lf 15906726115) (lf 15906726115)) (node (lf 3309867) (lf 1044919782925008922) (lf 3309867) (lf 3309867)))) (node (node (node (lf 7158066364012550996100) (lf 3375481) (lf 1062942977796112426) (lf 7158066364012550996100)) (node (lf 130303739125925) (lf 136352529055816) (lf 130303739125925) (lf 130303739125925)) (node (lf 51133264076821) (lf 1135006070466150452) (lf 51133264076821) (lf 51133264076821)) (node (lf 16980549861) (lf 1071946878649925644) (lf 16980549861) (lf 16980549861))) (node (node (lf 6641530511650192507012) (lf 837755301926486044) (lf 9445705846621486121020) (lf 6641530511650192507012)) (node (lf 516135) (lf 6641530511643681980440) (lf 516135) (lf 516135)) (node (lf 1117012018962530456) (lf 81371846803476) (lf 1117012018962530456) (lf 1117012018962530456)) (node (lf 141304224719037) (lf 972858889278226446) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 121508719730843) (lf 92368305651752) (lf 121508719730843) (lf 121508719730843)) (node (lf 33539064504365) (lf 6862972507520915324956) (lf 33539064504365) (lf 33539064504365)) (node (lf 130307766132901) (lf 118753161478152) (lf 130307766132901) (lf 130307766132901)) (node (lf 3178761) (lf 8117333085738890510356) (lf 3178761) (lf 3178761))) (node (node (lf 6912548903) (lf 98965375221812) (lf 6912548903) (lf 6912548903)) (node (lf 12819226783) (lf 1026907583170740254) (lf 12819226783) (lf 12819226783)) (node (lf 15906676909) (lf 130849266237448) (lf 15906676909) (lf 15906676909)) (node (lf 3359031) (lf 8117540254620284813338) (lf 3359031) (lf 3359031)))) (node (node (node (lf 4764803079) (lf 3408255) (lf 990895278289027120) (lf 4764803079)) (node (lf 61026049777679) (lf 1135023667417153620) (lf 61026049777679) (lf 61026049777679)) (node (lf 9003002018649834406036) (lf 117654187327560) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 70926621024345) (lf 122052099309580) (lf 70926621024345) (lf 70926621024345))) (node (node (lf 14429708439) (lf 1116978478823964700) (lf 1062970465587003460) (lf 14429708439)) (node (lf 1368215) (lf 6862945483724127797272) (lf 1368215) (lf 1368215)) (node (lf 68725987057693) (lf 972875937211940906) (lf 68725987057693) (lf 68725987057693)) (node (lf 70927023595583) (lf 1153014971685486606) (lf 70927023595583) (lf 70927023595583))) (node (node (lf 14966579355) (lf 837764098019508268) (lf 14966579355) (lf 14966579355)) (node (lf 95507501207548606221221916) (lf 837755299040804892) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 128108608413863) (lf 846758097832804360) (lf 128108608413863) (lf 128108608413863)) (node (lf 3178773) (lf 9445579723841686962196) (lf 3178773) (lf 3178773))) (node (node (lf 57727649128457) (lf 1144021519816441908) (lf 57727649128457) (lf 57727649128457)) (node (lf 17248559293) (lf 864783493874843688) (lf 17248559293) (lf 17248559293)) (node (lf 16040960233) (lf 1071984262045827080) (lf 16040960233) (lf 16040960233)) (node (lf 3440961) (lf 9445498667844487168036) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1206988891270258692) (lf 878300893584719896) (lf 1071965570347876400) (lf 1206988891270258692)) (node (lf 1369129474381430824) (lf 125357412614240) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 9076770979996205891734) (lf 108856349188104) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 8523849851) (lf 120952453627916) (lf 8523849851) (lf 8523849851))) (node (node (lf 972878684850667668) (lf 878307491057238046) (lf 8560289158177139441734) (lf 972878684850667668)) (node (lf 12416622761) (lf 1116976278525247512) (lf 12416622761) (lf 12416622761)) (node (lf 140202699579551) (lf 135802303053884) (lf 140202699579551) (lf 140202699579551)) (node (lf 9408965512754617893054) (lf 129749620391950) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 2886000675) (lf 1116987274916986924) (lf 2886000675) (lf 2886000675)) (node (lf 139101174472885) (lf 1035913683048071196) (lf 139101174472885) (lf 139101174472885)) (node (lf 66527500738601) (lf 765702099425329160) (lf 66527500738601) (lf 66527500738601)) (node (lf 3490077) (lf 8707908119275567382548) (lf 3490077) (lf 3490077))) (node (node (lf 1342097980676988962) (lf 1135014320964337722) (lf 1342097980676988962) (lf 1342097980676988962)) (node (lf 126457193447558) (lf 9297996777246626889772) (lf 126457193447558) (lf 126457193447558)) (node (lf 1007699) (lf 693635708220506124) (lf 1007699) (lf 1007699)) (node (lf 3359063) (lf 8781496945983028166692) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 1335429) (lf 3424615) (lf 1044928579018031146) (lf 1335429)) (node (lf 59926403964941) (lf 1144021520621748288) (lf 59926403964941) (lf 59926403964941)) (node (lf 761925) (lf 1135002771931267118) (lf 761925) (lf 761925)) (node (lf 8121131093) (lf 1062934181702746124) (lf 8121131093) (lf 8121131093))) (node (node (lf 29138736029701) (lf 1135014318682636312) (lf 999902477678051388) (lf 29138736029701)) (node (lf 101716973625493) (lf 1135033563021803622) (lf 101716973625493) (lf 101716973625493)) (node (lf 66526963769417) (lf 129754385448972) (lf 66526963769417) (lf 66526963769417)) (node (lf 114852675792889672658419772) (lf 1153042459476590604) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 33537050976269) (lf 783718703467708456) (lf 33537050976269) (lf 33537050976269)) (node (lf 138001394393243) (lf 711654509474201628) (lf 138001394393243) (lf 138001394393243)) (node (lf 1876069) (lf 1153040260453556312) (lf 1876069) (lf 1876069)) (node (lf 141304224751809) (lf 9445426601454356086804) (lf 141304224751809) (lf 141304224751809))) (node (node (lf 125906229469349) (lf 1026916381881040942) (lf 125906229469349) (lf 125906229469349)) (node (lf 4228341791) (lf 7822257243650597011486) (lf 4228341791) (lf 4228341791)) (node (lf 16040943787) (lf 129749620228104) (lf 16040943787) (lf 16040943787)) (node (lf 3440943) (lf 846761396904886298) (lf 3440943) (lf 3440943)))) (node (node (node (lf 2483101701) (lf 3473785) (lf 8560181056392919564330) (lf 2483101701)) (node (lf 129753983303844) (lf 139651063988296) (lf 129753983303844) (lf 129753983303844)) (node (lf 102762089264516544363790356) (lf 1026922976333332538) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 16443547829) (lf 93463052107788) (lf 16443547829) (lf 16443547829))) (node (node (lf 7822230220957683957892) (lf 85771235688476) (lf 990900775847247940) (lf 7822230220957683957892)) (node (lf 93696104730989123072213014) (lf 8486204919017992585240) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 14832853203) (lf 98416626008090) (lf 14832853203) (lf 14832853203)) (node (lf 139104664527069) (lf 84666958954510) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 121508719730837) (lf 1035920282600914984) (lf 121508719730837) (lf 121508719730837)) (node (lf 68723570860077) (lf 783712103512260636) (lf 68723570860077) (lf 68723570860077)) (node (lf 1062977070778040484) (lf 129749619933192) (lf 1062977070778040484) (lf 1062977070778040484)) (node (lf 3293449) (lf 891794094777827348) (lf 3293449) (lf 3293449))) (node (node (lf 11342766215) (lf 963869285632622644) (lf 11342766215) (lf 11342766215)) (node (lf 35738356260913) (lf 6420241649148895789096) (lf 35738356260913) (lf 35738356260913)) (node (lf 1957999) (lf 999907975236206600) (lf 1957999) (lf 1957999)) (node (lf 3506487) (lf 8781623041275036631066) (lf 3506487) (lf 3506487)))) (node (node (node (lf 13355901063) (lf 3342721) (lf 1153024867290284080) (lf 13355901063)) (node (lf 104465350082726) (lf 117660831187030) (lf 104465350082726) (lf 104465350082726)) (node (lf 1761367) (lf 963886874932985940) (lf 1761367) (lf 1761367)) (node (lf 113643491687329514818043960) (lf 140746078683148) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 48929945329673) (lf 1144000076588236828) (lf 1071978764487606340) (lf 48929945329673)) (node (lf 1515577) (lf 810731502253277208) (lf 1515577) (lf 1515577)) (node (lf 121510666338460) (lf 1062947929759514666) (lf 121510666338460) (lf 121510666338460)) (node (lf 115457138711701987074490430) (lf 130849266073614) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 10671595673) (lf 94567328710700) (lf 10671595673) (lf 10671595673)) (node (lf 106115557187765) (lf 9297996768450533867548) (lf 106115557187765) (lf 106115557187765)) (node (lf 9076870068535266394278) (lf 990873288056143880) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3375385) (lf 1044916484390289428) (lf 3375385) (lf 3375385))) (node (node (lf 89464347826477860678582280) (lf 107214866546746) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 1728707) (lf 1134999473396187176) (lf 1728707) (lf 1728707)) (node (lf 1958121) (lf 93461307047948) (lf 1958121) (lf 1958121)) (node (lf 3178821) (lf 990882084149395492) (lf 3178821) (lf 3178821)))) (node (node (node (lf 148437157003279) (lf 878307490654584856) (lf 1044953867785797680) (lf 148437157003279)) (node (lf 483379) (lf 136352529055840) (lf 483379) (lf 483379)) (node (lf 53332287348821) (lf 130853897093128) (lf 53332287348821) (lf 53332287348821)) (node (lf 16980599019) (lf 130849266237452) (lf 16980599019) (lf 16980599019))) (node (node (lf 1270031589472165906) (lf 954870333990141982) (lf 9445723876413158424664) (lf 1270031589472165906)) (node (lf 12953526425) (lf 9150539907251877609496) (lf 12953526425) (lf 12953526425)) (node (lf 53332690051161) (lf 118759269007428) (lf 53332690051161) (lf 53332690051161)) (node (lf 70927023841345) (lf 1153030364848504846) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 15235063971) (lf 1144008872681259052) (lf 15235063971) (lf 15235063971)) (node (lf 103915996946589) (lf 9298185919634883772444) (lf 103915996946589) (lf 103915996946589)) (node (lf 13282196222757233557544) (lf 972867685371379720) (lf 13282196222757233557544) (lf 13282196222757233557544)) (node (lf 3490079) (lf 7969732114849716273178) (lf 3490079) (lf 3490079))) (node (node (lf 102816082665643) (lf 107215269199936) (lf 102816082665643) (lf 102816082665643)) (node (lf 57729259987013) (lf 9298276000423524368428) (lf 57729259987013) (lf 57729259987013)) (node (lf 2056437) (lf 81368424022028) (lf 2056437) (lf 2056437)) (node (lf 3490135) (lf 999889283538518052) (lf 3490135) (lf 3490135))))) (node (node (node (node (lf 1335431) (lf 3309929) (lf 7969840210036866383914) (lf 1335431)) (node (lf 33538393350157) (lf 117660831105096) (lf 33538393350157) (lf 33538393350157)) (node (lf 761869) (lf 837768491569725492) (lf 761869) (lf 761869)) (node (lf 8389566517) (lf 90163174998028) (lf 8389566517) (lf 8389566517))) (node (node (lf 83418980732527781374738436) (lf 878288799225069596) (lf 1153024867290349628) (lf 83418980732527781374738436)) (node (lf 134702322458773) (lf 1135043458626453624) (lf 134702322458773) (lf 134702322458773)) (node (lf 103972048137830297584173128) (lf 98417699536910) (lf 103972048137830297584173128) (lf 103972048137830297584173128)) (node (lf 114852675792886373586534460) (lf 1062977062656868364) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 10478020865789331144716) (lf 837761898996252712) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 9224227824150620029082) (lf 6420223628153316507676) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 59930430971941) (lf 81365202731016) (lf 59930430971941) (lf 59930430971941)) (node (lf 3227907) (lf 7969732111551181389844) (lf 3227907) (lf 3227907))) (node (node (lf 6641602578041397330052) (lf 1116999921649516590) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 8523341855) (lf 9150422816960100646942) (lf 8523341855) (lf 8523341855)) (node (lf 8389501029) (lf 972880879511109640) (lf 8389501029) (lf 8389501029)) (node (lf 3309873) (lf 972862187813503002) (lf 3309873) (lf 3309873)))) (node (node (node (lf 4630618117) (lf 3219847) (lf 8707836073776157229098) (lf 4630618117)) (node (lf 1433647) (lf 116561319559252) (lf 1433647) (lf 1433647)) (node (lf 119311307530389) (lf 963872581281824826) (lf 119311307530389) (lf 119311307530389)) (node (lf 1040503) (lf 1062942977795899404) (lf 1040503) (lf 1040503))) (node (node (lf 5838675991) (lf 963856091493089308) (lf 990910671452045380) (lf 5838675991)) (node (lf 1515671) (lf 6641539518842936737816) (lf 1515671) (lf 1515671)) (node (lf 16846151899) (lf 1062947928685772826) (lf 16846151899) (lf 16846151899)) (node (lf 9445872513900345131228) (lf 1153006175592333326) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 34636696870927) (lf 1134999474403246120) (lf 34636696870927) (lf 34636696870927)) (node (lf 68723839311925) (lf 810733699665920028) (lf 68723839311925) (lf 68723839311925)) (node (lf 1892455) (lf 3221340168) (lf 1892455) (lf 1892455)) (node (lf 3260685) (lf 1044916484390125588) (lf 3260685) (lf 3260685))) (node (node (lf 15503581351) (lf 1026927929504596020) (lf 15503581351) (lf 15503581351)) (node (lf 96718788228421268288241712) (lf 9297942731852075089960) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 201219084509230) (lf 999917870841004040) (lf 201219084509230) (lf 201219084509230)) (node (lf 3440955) (lf 9445723842328297963546) (lf 3440955) (lf 3440955)))) (node (node (node (lf 9740061028098481635332) (lf 878288798956634136) (lf 122052099473456) (lf 9740061028098481635332)) (node (lf 130854635823270) (lf 1035945575126450262) (lf 130854635823270) (lf 130854635823270)) (node (lf 122610110882003) (lf 1135032458745249888) (lf 122610110882003) (lf 122610110882003)) (node (lf 136905641107641) (lf 990895278289027084) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 84628054252196339615170568) (lf 878296495940796446) (lf 1071986461069115460) (lf 84628054252196339615170568)) (node (lf 8120639541) (lf 7896044216647034552344) (lf 8120639541) (lf 8120639541)) (node (lf 1826911) (lf 120952453488688) (lf 1826911) (lf 1826911)) (node (lf 141304358985919) (lf 1044938474622779406) (lf 141304358985919) (lf 141304358985919))) (node (node (lf 12953313433) (lf 963864887586111532) (lf 12953313433) (lf 12953313433)) (node (lf 103916399665325) (lf 85768350007324) (lf 103916399665325) (lf 103916399665325)) (node (lf 1908841) (lf 738675003700232200) (lf 1908841) (lf 1908841)) (node (lf 3490073) (lf 8117459186528457113620) (lf 3490073) (lf 3490073))) (node (node (lf 1044936279962468516) (lf 102263910301754) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 55531042054213) (lf 9298185926231953539112) (lf 55531042054213) (lf 55531042054213)) (node (lf 2105581) (lf 108856348885004) (lf 2105581) (lf 2105581)) (node (lf 3227975) (lf 1071946878650023972) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1812111379) (lf 954870333587488792) (lf 999920069864292400) (lf 1812111379)) (node (lf 1466531) (lf 139651063988320) (lf 1466531) (lf 1466531)) (node (lf 53332287348809) (lf 135801094881292) (lf 53332287348809) (lf 53332287348809)) (node (lf 17114816731) (lf 1044943972181000204) (lf 17114816731) (lf 17114816731))) (node (node (lf 102815008792731) (lf 107212987695134) (lf 8781713147352444665944) (lf 102815008792731)) (node (lf 16711622809) (lf 9298122867041077215256) (lf 16711622809) (lf 16711622809)) (node (lf 1585320401457348696) (lf 127550328700979) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 70926889590881) (lf 1153049056546455566) (lf 70926889590881) (lf 70926889590881))) (node (node (lf 29140078370853) (lf 837765197531136046) (lf 29140078370853) (lf 29140078370853)) (node (lf 7084401006900703232156) (lf 6862945487022662680606) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 15638257833) (lf 1153011673150554120) (lf 15638257833) (lf 15638257833)) (node (lf 3408169) (lf 7969759136447480545306) (lf 3408169) (lf 3408169))) (node (node (lf 8633913990596238000266) (lf 963877535526600768) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 57729259986953) (lf 7822257252446690033710) (lf 57729259986953) (lf 57729259986953)) (node (lf 2056439) (lf 999880487445102604) (lf 2056439) (lf 2056439)) (node (lf 3318163) (lf 7969885242734605287460) (lf 3318163) (lf 3318163)))))) (node (node (node (node (node (lf 155655) (lf 3490145) (lf 8560280132286187012132) (lf 155655)) (node (lf 26941055131661) (lf 1035933476740448320) (lf 26941055131661) (lf 26941055131661)) (node (lf 12101532535098123534344) (lf 95663954657326) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 2056371) (lf 84665616777228) (lf 2056371) (lf 2056371))) (node (node (lf 14161191059) (lf 1026904287253135384) (lf 1062977062656868400) (lf 14161191059)) (node (lf 93089501971846011145191444) (lf 1135032459752079460) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 66526426882073) (lf 12013043724) (lf 66526426882073) (lf 66526426882073)) (node (lf 2072701) (lf 1044953867785797644) (lf 2072701) (lf 2072701))) (node (node (lf 1286173) (lf 1116999920575774750) (lf 1286173) (lf 1286173)) (node (lf 67623924883483) (lf 9298275989428408090648) (lf 67623924883483) (lf 67623924883483)) (node (lf 1859683) (lf 135805524607044) (lf 1859683) (lf 1859683)) (node (lf 141304359002361) (lf 6936669407425293664276) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 88255274378863047984037892) (lf 107214061240366) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 9298023808193998979228) (lf 810734799177547806) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 16712016041) (lf 1044928579017981960) (lf 16712016041) (lf 16712016041)) (node (lf 3162411) (lf 972862187813339162) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1335443) (lf 3482023) (lf 972870983906525226) (lf 1335443)) (node (lf 59926403915789) (lf 126453166161992) (lf 59926403915789) (lf 59926403915789)) (node (lf 8043744303020015894674) (lf 9150422829054728552500) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16712114405) (lf 990882084149297164) (lf 16712114405) (lf 16712114405))) (node (node (lf 99516071190661) (lf 878297595318222876) (lf 8560262131081817030716) (lf 99516071190661)) (node (lf 9002857884217955877012) (lf 5829873772398985314328) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 136903762026649) (lf 140746079264782) (lf 136903762026649) (lf 136903762026649)) (node (lf 139105067180221) (lf 1153052355081388044) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 12684861595) (lf 954855489308098600) (lf 12684861595) (lf 12684861595)) (node (lf 35738222026797) (lf 6420241642551826022428) (lf 35738222026797) (lf 35738222026797)) (node (lf 107598678058756990325784612) (lf 103358119641096) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3514795) (lf 6936741465019331723284) (lf 3514795) (lf 3514795))) (node (node (lf 8412526040113757855876) (lf 878304193998700596) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 12819325103) (lf 963857188119035934) (lf 12819325103) (lf 12819325103)) (node (lf 139104127639781) (lf 122052099473416) (lf 139104127639781) (lf 139104127639781)) (node (lf 3473717) (lf 1071941381092048922) (lf 3473717) (lf 3473717)))) (node (node (node (lf 11007066245) (lf 3539325) (lf 9445804915917683802154) (lf 11007066245)) (node (lf 61026184060943) (lf 1117009265149542484) (lf 61026184060943) (lf 61026184060943)) (node (lf 134705007206549) (lf 9150620990736868098106) (lf 134705007206549) (lf 134705007206549)) (node (lf 2023655) (lf 108856349163532) (lf 2023655) (lf 2023655))) (node (node (lf 10671562903) (lf 1026927927893983260) (lf 1153040260453302340) (lf 10671562903)) (node (lf 1564839) (lf 8486213926217247342616) (lf 1564839) (lf 1564839)) (node (lf 68725987057749) (lf 98417699586090) (lf 68725987057749) (lf 68725987057749)) (node (lf 9445872510601273245884) (lf 93463052107790) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 10551960982613777367054) (lf 878297596391964716) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 68723570810925) (lf 9297969746852769595420) (lf 68723570810925) (lf 68723570810925)) (node (lf 131407277777123) (lf 693635708220506120) (lf 131407277777123) (lf 131407277777123)) (node (lf 3260687) (lf 8117414150532183326740) (lf 3260687) (lf 3260687))) (node (node (lf 26940786647049) (lf 1135006071473012788) (lf 26940786647049) (lf 26940786647049)) (node (lf 12953575613) (lf 8412553059507934543912) (lf 12953575613) (lf 12953575613)) (node (lf 17114718383) (lf 1044957166320730120) (lf 17114718383) (lf 17114718383)) (node (lf 3350935) (lf 8117333094534983532580) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1269899) (lf 783709907374686232) (lf 990900775847247920) (lf 1269899)) (node (lf 35737416605737) (lf 1144031962425442390) (lf 35737416605737) (lf 35737416605737)) (node (lf 122609976631495) (lf 81371846574088) (lf 122609976631495) (lf 122609976631495)) (node (lf 9187586568371679461560) (lf 1153024867290284044) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 12416393365) (lf 837756401438113822) (lf 9445705852119044259910) (lf 12416393365)) (node (lf 8120639529) (lf 9297996766251510611992) (lf 8120639529) (lf 8120639529)) (node (lf 1576312652513853470) (lf 140746078707760) (lf 1576312652513853470) (lf 1576312652513853470)) (node (lf 9445881521099734106302) (lf 120952453627918) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 1581209) (lf 1026927928967725100) (lf 1581209) (lf 1581209)) (node (lf 139100906021021) (lf 8486466129995403804700) (lf 139100906021021) (lf 139100906021021)) (node (lf 66527500754985) (lf 990876586591076360) (lf 66527500754985) (lf 66527500754985)) (node (lf 3293467) (lf 8560280123490093989908) (lf 3293467) (lf 3293467))) (node (node (lf 32438747504683) (lf 1116994971498381370) (lf 32438747504683) (lf 32438747504683)) (node (lf 1468229558448218118) (lf 9150368781461153497132) (lf 1468229558448218118) (lf 1468229558448218118)) (node (lf 958547) (lf 129749619949580) (lf 958547) (lf 958547)) (node (lf 3391829) (lf 8191201135623248773156) (lf 3391829) (lf 3391829))))) (node (node (node (node (lf 1106053) (lf 3457381) (lf 972870983906361386) (lf 1106053)) (node (lf 59926403964965) (lf 1135012668542779456) (lf 59926403964965) (lf 59926403964965)) (node (lf 1794187) (lf 1144009971320029230) (lf 1794187) (lf 1794187)) (node (lf 2007157) (lf 972862187813158924) (lf 2007157) (lf 2007157))) (node (node (lf 1220629) (lf 1116976279800709144) (lf 891816085010546748) (lf 1220629)) (node (lf 93091568025196665124454420) (lf 1117019160754192486) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 66526426865737) (lf 135804182265868) (lf 66526426865737) (lf 66526426865737)) (node (lf 70926889361469) (lf 1044956066809085964) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 33537051025421) (lf 1144021518340046878) (lf 33537051025421) (lf 33537051025421)) (node (lf 105016045559963) (lf 7084261378811794538524) (lf 105016045559963) (lf 105016045559963)) (node (lf 15772475619) (lf 1112516664597741638) (lf 15772475619) (lf 15772475619)) (node (lf 141304358969537) (lf 8191048004439824875540) (lf 141304358969537) (lf 141304358969537))) (node (node (lf 99517413531813) (lf 963877534318641198) (lf 99517413531813) (lf 99517413531813)) (node (lf 4362592287) (lf 9150395795362336374814) (lf 4362592287) (lf 4362592287)) (node (lf 16846266603) (lf 118753161773064) (lf 16846266603) (lf 16846266603)) (node (lf 3326251) (lf 1062934181702926362) (lf 3326251) (lf 3326251)))) (node (node (node (lf 1089541) (lf 3408249) (lf 1071950177185071146) (lf 1089541)) (node (lf 130304812884139) (lf 138547794247752) (lf 130304812884139) (lf 130304812884139)) (node (lf 48933972254741) (lf 9298194940028278063156) (lf 48933972254741) (lf 48933972254741)) (node (lf 16980549845) (lf 1153011673150554124) (lf 16980549845) (lf 16980549845))) (node (node (lf 7822122132367603810436) (lf 878304192388087836) (lf 9445723861019995635772) (lf 7822122132367603810436)) (node (lf 516119) (lf 6862891440528599253016) (lf 516119) (lf 516119)) (node (lf 136354006220952) (lf 135799618699284) (lf 136354006220952) (lf 136354006220952)) (node (lf 141304224653533) (lf 990873288056143886) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 12684861589) (lf 107213658783784) (lf 12684861589) (lf 12684861589)) (node (lf 33539064504349) (lf 7084333436405832597532) (lf 33539064504349) (lf 33539064504349)) (node (lf 134705812644005) (lf 120952453169160) (lf 134705812644005) (lf 134705812644005)) (node (lf 3211529) (lf 9445498659048394145812) (lf 3211529) (lf 3211529))) (node (node (lf 3154436131) (lf 107214463893556) (lf 3154436131) (lf 3154436131)) (node (lf 17114325167) (lf 1035914782559698974) (lf 17114325167) (lf 17114325167)) (node (lf 16980484269) (lf 140746078846984) (lf 16980484269) (lf 16980484269)) (node (lf 3408183) (lf 8191327230915257237530) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1543626759) (lf 3441023) (lf 999902477677985840) (lf 1543626759)) (node (lf 91277957943850287122169894) (lf 1144030862913814612) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1098997070630109332) (lf 1117010363385823304) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 113643749955258445950943320) (lf 127550328537100) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 14429642887) (lf 1116999920441557020) (lf 1071977664975962180) (lf 14429642887)) (node (lf 2023591) (lf 756688306724732952) (lf 2023591) (lf 2023591)) (node (lf 68725718556701) (lf 972870985987063850) (lf 68725718556701) (lf 68725718556701)) (node (lf 115457138711704186634747998) (lf 4563795982) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 14966579351) (lf 878304193461829676) (lf 14966579351) (lf 14966579351)) (node (lf 95509714830349899919687724) (lf 8412553052910864777244) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (node (lf 131407143526599) (lf 81368424022024) (lf 131407143526599) (lf 131407143526599)) (node (lf 3195157) (lf 972858889278619668) (lf 3195157) (lf 3195157))) (node (node (lf 89464347826477860678582308) (lf 864793392365174842) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 17248559289) (lf 9298023796645367906344) (lf 17248559289) (lf 17248559289)) (node (lf 17248936173) (lf 81365202747404) (lf 17248936173) (lf 17248936173)) (node (lf 3506497) (lf 846766893926055972) (lf 3506497) (lf 3506497)))) (node (node (node (lf 25840603750407) (lf 837753102903230488) (lf 1153030364848504880) (lf 25840603750407)) (node (lf 1369129474381414440) (lf 126453166162016) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 9076798002144061472918) (lf 118759269007368) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 8389615675) (lf 122052099473420) (lf 8389615675) (lf 8389615675))) (node (node (lf 1269787) (lf 86870747316254) (lf 8707908146763358076998) (lf 1269787)) (node (lf 12416622745) (lf 1134990677303164952) (lf 12416622745) (lf 12416622745)) (node (lf 139652943790294) (lf 972880881591713852) (lf 139652943790294) (lf 139652943790294)) (node (lf 2105473) (lf 130849266237454) (lf 2105473) (lf 2105473))) (node (node (lf 6644129827) (lf 1116999921515298860) (lf 6644129827) (lf 6644129827)) (node (lf 106115557073053) (lf 1116978477548699676) (lf 106115557073053) (lf 106115557073053)) (node (lf 57731139051561) (lf 90163174998024) (lf 57731139051561) (lf 57731139051561)) (node (lf 3359007) (lf 738675004505620506) (lf 3359007) (lf 3359007))) (node (node (lf 1342104577880981547) (lf 1144016569262653498) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 1035945575395639430) (lf 9150449846254446313516) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 811091) (lf 738671705165299724) (lf 811091) (lf 811091)) (node (lf 3408215) (lf 891802890871013412) (lf 3408215) (lf 3408215))))) (node (node (node (node (lf 1597573) (lf 3457383) (lf 1062942977795948586) (lf 1597573)) (node (lf 33538393350181) (lf 116557561364552) (lf 33538393350181) (lf 33538393350181)) (node (lf 892997) (lf 8486529190285791756334) (lf 892997) (lf 892997)) (node (lf 8121131061) (lf 1071941381091704844) (lf 8121131061) (lf 8121131061))) (node (node (lf 46732801155093) (lf 1143997877564981272) (lf 1044938474622844988) (lf 46732801155093)) (node (lf 103915996881045) (lf 1144040758518464614) (lf 103915996881045) (lf 103915996881045)) (node (lf 53332287234073) (lf 135805524606988) (lf 53332287234073) (lf 53332287234073)) (node (lf 114852675792889672658288700) (lf 1044957166320730124) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 51129237020685) (lf 878297596123529256) (lf 51129237020685) (lf 51129237020685)) (node (lf 138001260044443) (lf 8486213928416270598172) (lf 138001260044443) (lf 138001260044443)) (node (lf 59930162520101) (lf 1071986465699643500) (lf 59930162520101) (lf 59930162520101)) (node (lf 17249050817) (lf 738671705970737172) (lf 17249050817) (lf 17249050817))) (node (node (lf 125906229502117) (lf 1026927929101942830) (lf 125906229502117) (lf 125906229502117)) (node (lf 8523341883) (lf 837756398552432670) (lf 8523341883) (lf 8523341883)) (node (lf 15772442795) (lf 130849266073608) (lf 15772442795) (lf 15772442795)) (node (lf 3178801) (lf 7969840201240773361690) (lf 3178801) (lf 3178801)))) (node (node (node (lf 4630585349) (lf 3506553) (lf 8117540263416377835562) (lf 4630585349)) (node (lf 129754989961386) (lf 963886877818667092) (lf 129754989961386) (lf 129754989961386)) (node (lf 102762974726248130400632852) (lf 1035930175722291258) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16443416757) (lf 972870983906312204) (lf 16443416757) (lf 16443416757))) (node (node (lf 7822230220957885309060) (lf 107212853280796) (lf 1044943972181000260) (lf 7822230220957885309060)) (node (lf 1515699) (lf 9150287705672744402968) (lf 1515699) (lf 1515699)) (node (lf 16846135515) (lf 135800021352474) (lf 16846135515) (lf 16846135515)) (node (lf 139104664527037) (lf 972862187813158926) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 990895282651873428) (lf 1035935127954047016) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 68723570860061) (lf 8486285986010308657180) (lf 68723570860061) (lf 68723570860061)) (node (lf 1099005867797004452) (lf 130849265778696) (lf 1099005867797004452) (lf 1099005867797004452)) (node (lf 3178765) (lf 972858889278455828) (lf 3178765) (lf 3178765))) (node (node (lf 15503532199) (lf 98965375418420) (lf 15503532199) (lf 15503532199)) (node (lf 35738222010417) (lf 6641602578033813061672) (lf 35738222010417) (lf 35738222010417)) (node (lf 69826438291503) (lf 1044943972181000200) (lf 69826438291503) (lf 69826438291503)) (node (lf 3522871) (lf 9445705827929788448794) (lf 3522871) (lf 3522871)))) (node (node (node (lf 13356032135) (lf 702645114081869848) (lf 108856349327408) (lf 13356032135)) (node (lf 1071961176664260774) (lf 1026938372113596502) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 52232775721031) (lf 9150548947436481200212) (lf 52232775721031) (lf 52232775721031)) (node (lf 113643749955258445145505848) (lf 103358656905228) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 10330428896601853558792) (lf 1144021518205829148) (lf 1062977062656868420) (lf 10330428896601853558792)) (node (lf 4362543157) (lf 9297969744653746339864) (lf 4362543157) (lf 4362543157)) (node (lf 138553297944732) (lf 1071955129014272042) (lf 138553297944732) (lf 138553297944732)) (node (lf 115457101795695841518534718) (lf 140746078683150) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 1302685) (lf 107213927022636) (lf 1302685) (lf 1302685)) (node (lf 106115557187757) (lf 9371783744745506291740) (lf 106115557187757) (lf 106115557187757)) (node (lf 9076843046387410583718) (lf 999880487445102600) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3408153) (lf 1062930883168206868) (lf 3408153) (lf 3408153))) (node (node (lf 128104447402149) (lf 954865384912748602) (lf 128104447402149) (lf 128104447402149)) (node (lf 1859779) (lf 1026913080728879144) (lf 1859779) (lf 1859779)) (node (lf 2105583) (lf 3221340172) (lf 2105583) (lf 2105583)) (node (lf 3195205) (lf 999889283538354212) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1215997190170861574) (lf 83572212432920) (lf 1062968266563715120) (lf 1215997190170861574)) (node (lf 417827) (lf 138547794247776) (lf 417827) (lf 417827)) (node (lf 48934106603593) (lf 16576004108) (lf 48934106603593) (lf 48934106603593)) (node (lf 16980599003) (lf 140746078846988) (lf 16980599003) (lf 16980599003))) (node (node (lf 1270046982769180699) (lf 963857191004717086) (lf 8707863120662688940120) (lf 1270046982769180699)) (node (lf 16711688377) (lf 9298113859841822457880) (lf 16711688377) (lf 16711688377)) (node (lf 70925010329693) (lf 118755242475588) (lf 70925010329693) (lf 70925010329693)) (node (lf 70927023808609) (lf 990910671452045326) (lf 70927023808609) (lf 70927023808609))) (node (node (lf 11476983971) (lf 1144021519279570988) (lf 11476983971) (lf 11476983971)) (node (lf 139100905971885) (lf 9298194926834138529820) (lf 139100905971885) (lf 139100905971885)) (node (lf 15638257893) (lf 999889283538255880) (lf 15638257893) (lf 15638257893)) (node (lf 3195173) (lf 9445471640749164757018) (lf 3195173) (lf 3195173))) (node (node (lf 6862972516324592599178) (lf 954868683447631936) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 40136939708425) (lf 9372062976718496792620) (lf 40136939708425) (lf 40136939708425)) (node (lf 2007267) (lf 891794094777597964) (lf 2007267) (lf 2007267)) (node (lf 3539287) (lf 1044925280483311652) (lf 3539287) (lf 3539287))))) (node (node (node (node (lf 1597575) (lf 3162479) (lf 8707709972986590625834) (lf 1597575)) (node (lf 59927477755949) (lf 9328918600) (lf 59927477755949) (lf 59927477755949)) (node (lf 892941) (lf 7822257255745224917044) (lf 892941) (lf 892941)) (node (lf 7852564565) (lf 846766893925957644) (lf 7852564565) (lf 7852564565))) (node (node (lf 99516071190675) (lf 756690508633669660) (lf 8117459208518689669180) (lf 99516071190675)) (node (lf 6936804533563976614036) (lf 1144050654123114616) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 103972048137830297449857048) (lf 12012879886) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 141304224768237) (lf 1071984262045827084) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 10478164998020038606868) (lf 864783496760524840) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 9224218816401005428890) (lf 6641584557038233780252) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 57731139018789) (lf 84664140267528) (lf 57731139018789) (lf 57731139018789)) (node (lf 3293443) (lf 8117306064141126238228) (lf 3293443) (lf 3293443))) (node (node (lf 8412526040113757855906) (lf 1135002772938129454) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 12953575611) (lf 9297996769550045495326) (lf 12953575611) (lf 12953575611)) (node (lf 68726792429613) (lf 1044938474622779400) (lf 68726792429613) (lf 68726792429613)) (node (lf 3326257) (lf 990876586591420442) (lf 3326257) (lf 3326257)))) (node (node (node (lf 2483200005) (lf 3375485) (lf 8781623050071129653290) (lf 2483200005)) (node (lf 26941189349415) (lf 1026937272601968724) (lf 26941189349415) (lf 26941189349415)) (node (lf 121510330785941) (lf 1035930175722487866) (lf 121510330785941) (lf 121510330785941)) (node (lf 974951) (lf 1071950177184858124) (lf 974951) (lf 974951))) (node (node (lf 2080563219) (lf 963877533110681628) (lf 999917870841004100) (lf 2080563219)) (node (lf 2023609) (lf 6862900447727854010392) (lf 2023609) (lf 2023609)) (node (lf 14967070875) (lf 98417296932900) (lf 14967070875) (lf 14967070875)) (node (lf 9445872513900345131196) (lf 765702099425329166) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 52228882915343) (lf 1135014319756378152) (lf 52228882915343) (lf 52228882915343)) (node (lf 35738221912093) (lf 7896017197248293535772) (lf 35738221912093) (lf 35738221912093)) (node (lf 61029942616135) (lf 4563517448) (lf 61029942616135) (lf 61029942616135)) (node (lf 3293453) (lf 1062930883168043028) (lf 3293453) (lf 3293453))) (node (node (lf 8486285992611741450374) (lf 1035926879670681652) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 11806492703664705601592) (lf 9371729708147047514152) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 1648386740300070958) (lf 1044953867785797640) (lf 1648386740300070958) (lf 1648386740300070958)) (node (lf 3506491) (lf 765702099828031524) (lf 3506491) (lf 3506491)))) (node (node (node (lf 9740205143286557491204) (lf 756688309610414104) (lf 127550328700976) (lf 9740205143286557491204)) (node (lf 1071961176664260774) (lf 1117010364661170262) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 119311441748167) (lf 1135043453861691488) (lf 119311441748167) (lf 119311441748167)) (node (lf 136904835801273) (lf 999902477677985804) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 10330573028832560988168) (lf 783713205909569566) (lf 1153051255569743940) (lf 10330573028832560988168)) (node (lf 4362543145) (lf 837753100017549336) (lf 4362543145) (lf 4362543145)) (node (lf 69825498701911) (lf 120954265763888) (lf 69825498701911) (lf 69825498701911)) (node (lf 141304358887647) (lf 1071960072789655566) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 1581215) (lf 963877534184423468) (lf 1581215) (lf 1581215)) (node (lf 103916399665309) (lf 1035913683047874588) (lf 103916399665309) (lf 103916399665309)) (node (lf 66527500755045) (lf 84665616777224) (lf 66527500755045) (lf 66527500755045)) (node (lf 3522841) (lf 8117540251321749930004) (lf 3522841) (lf 3522841))) (node (node (lf 127554691580068) (lf 107214866743354) (lf 127554691580068) (lf 127554691580068)) (node (lf 55530236715013) (lf 9298275998224501112872) (lf 55530236715013) (lf 55530236715013)) (node (lf 2105577) (lf 118753161494540) (lf 2105577) (lf 2105577)) (node (lf 3260743) (lf 846766894463025188) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1812127763) (lf 963853892469833752) (lf 1044956066809086000) (lf 1812127763)) (node (lf 1466515) (lf 1035953267949748324) (lf 1466515) (lf 1466515)) (node (lf 66526963769431) (lf 3422945292) (lf 66526963769431) (lf 66526963769431)) (node (lf 17114816699) (lf 1062958370958917644) (lf 17114816699) (lf 17114816699))) (node (node (lf 8043492070650799079562) (lf 1026907585788018718) (lf 9445795934007196483672) (lf 8043492070650799079562)) (node (lf 1531963) (lf 1026904284635856920) (lf 1531963) (lf 1531963)) (node (lf 12987084341976450695256) (lf 127555362160708) (lf 12987084341976450695256) (lf 12987084341976450695256)) (node (lf 70926889590849) (lf 1153052355081388046) (lf 70926889590849) (lf 70926889590849))) (node (node (lf 55528357437477) (lf 878304193596047406) (lf 55528357437477) (lf 55528357437477)) (node (lf 9298023808194401697964) (lf 756691605259616286) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 136904835915945) (lf 93461709930504) (lf 136904835915945) (lf 136904835915945)) (node (lf 3424553) (lf 8117333089037425393690) (lf 3424553) (lf 3424553))) (node (node (lf 8633913991695749628042) (lf 105562445185088) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 57730333745221) (lf 837765194645454894) (lf 57730333745221) (lf 57730333745221)) (node (lf 2023635) (lf 1044916484389896204) (lf 2023635) (lf 2023635)) (node (lf 3342687) (lf 8117540260117842952228) (lf 3342687) (lf 3342687)))))))
set_option maxRecDepth 524288 in
private def p33297 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x5845058453120a233413287010c8a2a6c33986e50dce13c41d584a313ce291c26a80f109923e22218c5d50bb616042bd865b0862357c69e8985122a267c4c8805b0e0235b269ec40f00d2008c0088d970346068411b837506d2135c6a0826513e6016c6a584a5094e34f26cbc069046a3afc0e38931127a24442cf8ec49abf01a46af8d7f046a365c48a8fcb1221365e02d81c71d7e25141338d6c9aff01a40118011034606841bb82369adb26040b388669abf01a40118011124626140e382651d7e27cc0d181a106da08da218c019229a10c400c914d1ada365c7a08fdd1b8a19cc6af8d7e9fbb1bec4c885b714dd3d0683683f720c537164a08a971516016c44b84a5094e299c52783e307ba415a6cbc069004600446e281a30342365c11b4dc580d208d4203891112a2016c0b388629b2f008c008837706da068420389509adb00440338023144e26145118a1f1ada22d46bf8a330b6e394c8458f9120c61484084810f1fba3d048298297034535fe321840f0ce61af437286e709aa054425084f09adb05944f986fb146619cc6afc6bd02661afa218c43102c205946a58d4100b628bc50f870113e5352e44188930e0221ca218c4311abe103c26b8a1f1a9629da6afc40f00d2135c6af8985145e22d426690111da6092c8404d5f881e135c02d8d4b1126234425284a702b6298c52584f112121324270907c9a97352c1fb90670d1641aa6a5d0610d16416a218c40f124624f444f892d09ae133482d83f720cd07462ea85db00d2008c008918903a2197c2c0865b1ada08dc11a81a306d20ddc1ba82970862350648f893d0e0224b2218c4311b8934f600c914d13e6281c5018a0f13fe27ec4fb84c707c60f7485a4431803245346a08d3d04ca27cc50383e313f6128425284309a7b01a469e8d7f0496365a218c40f00ce136421889f7117209946c88d250222357a218c43104ca27cc50188b110e60f740498d4e886336446c584311a9537164c0899f0e0226426b6c011004606846e28915132a25140bf8d6c9b8b004401181a100d2371448884071f973afc10d8ec58406086471e4dc58022008c0d0840f230a0994130895112ca258475f8181129209e4150836d06d625c426b88a1099a36942908dc49d7f01a47628ebf048e3f2a762c24104863b128c2c01100460684034840712ca46148c68ec104963f728c6cd8b0a4236528c2d0171f7e1484806440780d246120e8d1890bb615740348939151e28ac2c4899b0356101c4b6826103a246168c291118efa405c1138e308efb08341078e5083a324e44cd896d04c206ac0348067004600440bd819d03a209e43bd872b0f221ee43be911103ce279c18c9169221e0e7c8c5ca9b153e1bd4505511180d2405c71887838452402a3bec96d13360a5c3be88cd06f20d7c1b58a9b13ce282c33791168efb0c8c13c896d1336041c3be8a9b0f06282c1aa89e7072644160f387e58cde0c2e13a830a8f072a6c03383b3071a1bd41c18a9f0cfe44423bec323133601a41b68361141644144f3827503ce0c2471881091e49101e0348473046e08d4191817b032e270c13982d903a61df43c187230e4e1e8c3f28289050e101c30e862307c62a6c5238a5f06f6128c4668091111d46262ed857b0aee266c8c38d8314e5461e5418939004600440d0896d02fe09848c2c06923073f6c70e82151f7d360e0348023002208dc11a81a306d20ddc5058701153535060348d411b0609046c6517b8baa45ea8c0c3e31b4145fe0bf81cea2fb107c6d5517b80d209628bcc84b0fd945de33986e69adb01a46908d6d042a35ea8bac3e30a85096e02d8d7284b30964163825aa2e716448b8c06902e607e28b7c0c901d91d464108750a2db108c227516b897203fa14fc279053d1b1e36385f50d8545a613d8679063d459e32480c9084611aa8b2c6430c4e2bd28b1c27b06314576321915ca2c30e341e182b5229344a43e445118c8645220dcc647037214442aa515f8bea181422645358a6a17dc29d515d85f618a4333515b8c6614ca8acc2f903c1207623083ea8e431c8440e515785e607848aac2c707a1454e320845aa2a30bdc334514f90661ec28a6c3d307d917e632182fb0cd1114e54f8a730df6282a225c44b0bf2114a0efc1df0576078a57ac2fb0ccd031606380c509e2103c0164af395e62bd457d84751601452e17e8668a2930bf43334af395e22be423c8af295e311fc2458af0a28f15942b88934a28b189c33051439246159c513496992d2159c48851418e7220f43cc513387fa44ca89fc83b0f0d44f601a81cb00c11e36390878c8ef31ff43bc513b897618323c4c83d0f1144e60258072a26f014c89ac24700e5447688e8788a26701340305131848607b2897c6250cc91fbe2f887ef1053210c41447db90761f6a896c777107a1cba895c2b50f4244a642587aca24f1e1c41d8736a24b014c03951238e6e448641d87408ec320ec3b0511f8ec6447641e8742a237131c30d8696a233443428187cf100f20244035117871609d40f38327061544562108458a227191c0db82d2a22319141d583210dce07942da824ea21f0eac33f831ca21b0e3c1e145c98c8a17242adc1bd0ab5442e0db8554a21311a423880c90961441e16b827303060ce4144510587160e3460141918a1215020c5c18b032200b2327c63b0c9d) (ReplayFast.packedGroup 6 0x37c54987550ce61cac19086e70f5a27942e3838b133206ac15a49db8b8615624dac56907c636da495c2d904e601a403389f3143e1c0437d8a2f146619cc19086e713a6170c2e3838b064a289c4c281ad04ca0ad48a483ba90ff115400c802507d621cc6a5888310ee1bec44b86730dce170c2e3888b10ce15a41f1826520d11dfe42187a288b719fc37442b38e561eb415a425b83a2190c12d866308b60ac415782f105fa0bdc16a82b908420acc25089b513f621fc5298a1b13b61c0437d805b064a298c53386730dce171c2e1898d14b609942b483bb03aa1f3429dc8330efd0ace321866305e20bf415e82b900ce008400880b309560acc4db8a3b1106287c04b80bb00b635646a7853b11f50ace321866305fa12ac17882f7057a0ae40338a17056626a443586fb0176272c76288e28567004401086430cc60bc417e80b305ee0af415c8067056627dc43989f3012e02ec02d8a3711d514ee49581528567004401086430cc60bc417e80b305660ac415782bd0572019c37d8cad017614ec4798ec5149d32b637d82fd05aa0ae415b864300d2019c8c78877112e15a433983210dce1ba443785b50b8e1174433860d064a099428383bb0a821f24409c84b102514ee03380bb012e14ec519890d00b628de0a98d591a9e24ae230892a8a7719cc37386e909da23bc29d85c31205285e01080110166103c0338d4b09a602ec3ae8989012e285c50789090df6054c2768aa2942f1c042638a3713e52626525870113ed1d764e387011351096e21081d1081e189c31286290c56096c4d889b51376271c25289ad136e134c435805b0ade131c6e1425b804618ac0088627034618a4312842103a2103c010875d094a134c059825b131221ec51f8a170302016c633c56f1af126264c48181110e2a1c5118097098e28de02d8d5493132624443889310ee131c2b790069313025c78f8d49098e24e602d8a2e926b225c3798892924f008c00c86e70dd2171c2e184631fb91d76011862b0022189c0d186290c4a17d4321842103a2103c51b8a5714c6060452984d30e021bcc26389fb14ce401c1d285630dce170c52d445b8c86108423982b905aa0bdc17e875d08b6128450d89fb10fe276c529805b07160c9438086fb14c6299c06f86730eb21b9c39285c70f9a249c4c6445b88421d7417e82f705aa0ae415b864300d2019c239845b10f627dc50b8a3b00b61c0437d8a4b149e037c339875906421b9c39289d70b8e1f341c583251312249e13283ba8ebb0bc417e82f705aa0ae415b864300d2019c239886b135226b44db805b0e021bec4e389cb01be19cc3aa83210dce1cac4d285c70b861eb413a838b12f226fc0d5865d8c7e0ad222dc02100220bc417e80b30842074422d863f231e025c6588c67039a32b222dc1d108421d74493918f012e008400882f105fa02cc32e82f70046116c4f9805b1ab215bc501850b0e4f14dc29985ad0339116e008801905fa0744210875d124e463c04b862300420bc405982d5057a0aec15c864300ce0094239845b0c06155c2aa881d02a624d42e18726926b287c49c88fa8e4f1c0437d87270cf22a8a3aec9270042004417882fd01660af415c8067126a054c69d445b85720adc0348067064207442108927231e025c31182d5057611cc6a8872713ba116c0d589910b8a097a393c2730df627bc06d83250eba0a2c39387a89aa30ae43218d50a31f0bf417b82b90c8621cc44588831a961bec44b86731aa3170c37349db85720adc034806713b60c8433f867914ce1bd45314d3b9116240c04b8a271273016c69d49358042004417882fd0166249c4458a5b012e1184513805b1ab2353c495c3f51aa1249e010801105e20bf405982f705720adc0348067035a249c22d892b10de352c33c83209257025c15c82b700d2019c29d8a1f13a61bec190867f1465249e17e82f710e6025c4f9853b80b615a46ac445b8c4609cc17e865d05ee0b541c58325056a1eb439587a105160a2404b817b02fa060443188871a9616c429d442183a201a403384731272190c4968421123e350437d86251282198c33982b705720b5417e82f10dd21b9c190885f123213742e385c3123a09cc48a8935071618fc0d8845b12561284276892711b2025c05d80db0fdf0ad4894875488b718fc23980bd056a1ed439387f508b60f8c4914421925a190c03480670046006423982f70cc617d42fd860f0c4e1894314862b126224f449389190de609cc4a083a50dd21b9c19084dd0b8e170c48e8935037e19bc31f850905a602e4231892b08421fbc88a518d8eb220cc3e651898c4a198a8c2d06b0dd145ee034806711aa24344d1897513de45d607883331ef7079c7bd508b85ca075406f875b8f02209c3ad508183221ca440c40d180420064231814f01a141b65298a6f07c6287a835c40f02ba13c26abc635054934ee0338d3b1aae04fc6a3425b910628ec53589b7143e0f740c0825aa0a7103c0ad84a509e13f760df82d29f971c9c3ae4f41953645a44f34ec589da054a75fca73081e282c22987010c8a2a6c33986e50dce0ec42784dc584f6191433f860c9b2f0b043064d6d9ada05fc0be89ba9adb25940c089489abf280c0bf89509a7b18fc2849174886309e415042a584f20a920e8d17b081e019c2ea81d1086224e4515899b00b6223c539816702b6)) (q (ReplayFast.packedGroup 6 0xb640e8840f08e6233466884d509ae110469d888f0122296c14387a30e461d5c6a880e094b7270c048806900ce45a44f3832f1e92296c5154d3b949e103c1f884d50882096c539842103a2009400c84a314be0fac5158a5b02ce056c75f8453120a13c42e184e1151e0f8c8764cd18042004422180b494b715a42b78a8f15061c9e285802300221c9a527c3f104b610840e88a731a7603a46a484a3148e28ac52d8d7915361c04505816319a2293a6bcc62d0b5614cc6b3c6030d79296e4e1802300222a0c0d1818114b5352669d825b14e6059c50584531d7e1c0454d85c70ce6266c2e886bd0c5a360c8c34d3b84b612bc12d847308420fc469d88cd111e29cc4e18067004200446a18905017635240b28a0b0e020e3c54d86731ace04dc36084450165359e16c847306460dec4b6826707761f34392875901be354602d8a2a9a9305942294d4382b2350a69dc88f13860b6408380911a760a1c3d187230eae036c05e80bb14be24140af8d4388a628ce1d88a32850f0c8c16c827300d20a1c145817b02fa060430e896d15062a6c2d882349a7723344e1806900ce34ec1a4832f1e8134ee46689c300ce0084008888f015a02446f98c679e0e04447a34a438c621b0249ac7290fa10fc612d8a2b04b6074421083f11486223c49a80e918cd33c620784d498cf0bbc0088a4704f2103c0118161119a334431882a505460ddc0d08c6709aa32b42648a7299a32334523840f00ce2a6c26c84cf195a100c7cf8e6d02123d42656c0671ece3ee40848e8e926b0bbc5238279126a2a0c31a80e9054632b41b58379141632ee54d8cb18e0229ca656ca47126a2a0c03388cd149e319c6b48d3302123562633c569151e16ac533c50b0a65293e4668a47081e019c54d84d9099e359c69781091aa9290e06984b08fdb20cc3ac465d873e0c621f8c63704f2096c210847314e60fc452f86490946108c515888f00b6197450584530e022a6c339860d0fda0ebc1d8899b120a06ac13280bb211615a42b78a8f0a162a0a3f6c05b0c9228cc37389050b86171c05d8a8f133606b42b4826521151976210825b07e2297c251888f05ca28ac02d864914e618dc13c81d108e60bac2ac8a9b0de62a7c1d289270cfe279c51989050176037c3aa872b0f5a197437585c30b8e2a3c4cd863f0fd9197633f89e7146624141ca82750c06192423084630dc2154c1698a8f03521972519c067019a3b122acc2eb0c6e09e4011801114650fc612d8a7304f2103c034806708aa0fc416585fd0c8a0c842778a9f08a6279c37984df1536334465d836d060633c21f8c25b14e618dc13c842103a2008c00883f105d6156454f86f3153628ce1b682a10546110c36385ab0b5e06822acc6410c6e01a423983a50ab2223c05e8a330dce19fc4f387ed04b2266a3f6c27505ca0bac13c81ab07260ad43d687af0e561c8c3aa87bb0fda0a8c04780da94670e94539840f00d2171c4cd8a2706da0da41b58355153625b446684d713ce09840f384cd2021289e17583d08fdb0e4c191836d06d22a6c882896c8ab30e9417584550c6e09e40348025003202a483582a314560fac375836906aa170c2e3896d13ce2a3c4cd81e707c615a481a43f188aa29cc31b827900d2009400c8a0b08a63afc38085c30b8e2a6c54783f1133619cc0d68265071a15643f6888f01520a8c515837706c20f8c2b4896d13ce079c81a47ed88aa034c257455985be190422a8279081e01a403382b905de0c84374888f13ce13c405e8275056a1eb439587c907760ca40ab88cc84b710840e880250032190c12d84550fda21fc51384a70c520fac4d6886b0cc626dc02d82bb05ee26d44d489bf0df615642e189ca944f074443f87ed04b6190c21089b7144e189c33182f713521d7437d89cb0b5619cc35e8a170d7d289e22a8a268fe71fcc40bc827102d289e43f89bb136e26c4321840f095626b417e856f07ba198c31289c709a6131c86549358ade0f746d4487f8c8618ac17886628fdb008c140801103a2190c43f86630c4e068c31486250c1e17ec2fa842105b209cc12d864100d2019c5138a670fda292c51f86f30302293c1d283210dce275c2da85c30662290c14481ad0ac642043d547ed83a2108412d864310fe198c30786270c4a18a401182810022068c5338a270bf617d422a80190fda2a1c3798a8b074a1b9c37485c30b8e41ac0df80d105a51fb620784d308aa190c239818114b61fb451786f314660e948c247ed83020b641408021002202cc3f68893126a131c1d286e7200e158c54bc5c311151fb61398641017a025c1468f1f0f4213dc39587ec944f289c533ca3b14d6060452d8a1e944f289c3808989150e06045178a5b8ade0f747fb4a379332036a513c40f09a627dc4ff8a03141e06042638ff307ba27ca50dc75501b51fb63f69114942f103c09984d493331dfc3ab492b85760ae437386030aa921fe17e82f705760ae415b828104b6190422a86430842074401280230032004423983eb10fe02f4495805b136a26645038a270346285c501499980b6006401283eb057a0aec15c840f00ce266427781531436289c53786fb152d289e285855694370a0401180110346286c2b78a8b0df629aa50dc0671a8635a46e38d79027e060447f4a178302319a4ccc2bb05720adc16c827300d2019c4ed8a6f0e02) (ReplayFast.packedGroup 6 0x20bc391880d0a4a141c284860d140e170c37386e504730ec422e84f0837f07140e88473047206fc54b8ec50dfa17941b58355112e23422f2ca97137e267c1d286451a920b9c11c83231a861794139861702fa34ec46882890ace0d643d08a9313d61cac2e181e707261ee4373866b06153b160e881bf1a9211cc0e2823906463c046a18ec51a753c0654b836b06aa225c4604ec58ae2287a6f7c0bd0176294c51988fa952f250453d86f114ed250637e86f71545225e6a489410dfa27ac4df8897133d26fe0348f48928301a44ee88971e92264244bc06900ce09840f390111ef2044471845e5820e352411c83230402008c0108011033a02b46a18385112e25041cf86450cfe1b9a0dfc47303a2071411c83230402008c010801106e60db41ad819d015a06fc44b8645074a19cc2f286e7115a25044d24897802200840568815112e1bdc44189bf136d225e44b89cb137f02440be8918902b230437b88d48bcb004401080ad0c8a0e9433986e70bca34ec4a085670b8623222f2c5b505ce18ec2e185c7137e25e42b381ad04c2079c1c9824f0f221e543958725105a205432a85e50a8125060be8d3b0ace24640488a969233019c78f8f01022237ba0dfc011004207440e2823906e60db4056835b125a1bdc4a083a50ce60f2c0df42398402019c01180110cba08e437e86f71e6224f448e89410d8e19cc76285ab0d8204dc0d089310c62227c48c833303063c62798c2390dfa1bdc32e8f3113d627bc1d28f7a9e63080411c86fd0dee008c00881651e620e947bd88d106660f44175819d1a8605f478cc0671e313dee32282010046004436386730b561b0437381a10c62170c2e68d6d1ef6159c2b68a7e9ef73f647f4821d1c513cc610080670046004446a8aa306661b1c2d581a1151605fc78ccfe51ee2044470f4ec58042004433986c10c5e18c4059423982ca19744ee806900ce2304199823905d60f441d183a104b723ec4c880f11ef508e6460892d0402008c0108011033a26dc056817d22910716207825b09aa04c40e8825b081e134c26a81c51aa20594034823920d6258211cc0690046004438183f112a218c431686b5034608e26a8c37306f63b120e2c1d10c96096c2568473081e13540e281651f810716033840f09a601a450b916909aa18ec6a8892d1476220c53d89dd05ce1854519827511f602ec1ca8f1913fe099c19383bb0f921f3439587250f5a1d6441882b501be071432a4f19881e059426a4d839f9620da6a8c7031aa219cc0b28a129aa3019c03491690402008c0088d830d6a05942d581a11aa20a9e13c82a69b07019c03491690d7e18c431681651aa308040118011033a27dc48f8873139e26a46af8097065a3c6212dc1d108e6110c220825b0266354435486bb1b0605a47988fc18dee1be44ff4f3183a2192c7e08f3114f53f060e8864b0e06284c798ca33095d360e19181d10c76008c008847306da0dc41ad83c7079606746c188a11292218c4b0809104e60b7430b86f7051625d43d186450e461b9c41785c312d219526c1c1d108e63cc437b8d8312593cc6203806908e606fc1308f311a76272c4bc8f498b8e0962798c0690aba159c2b6853514fe26545458cab8b8609620dfc0690046006442f891d1232250444f86450dd2024437380d10b86171c0df891505a6079c655425b8046004480382011e623ee40ce865d206a1bf437b825b127a24644a084d1230e19cc44f86bf229216ac0c1893084b708040118011033a01a412d8f49230e3f3c7e082071c3d096e8c7825a8cbb01a4033827b0cb9461e034806709a245a41a291871151463e0348067138e2a8c19683a522c627aa8c3c33313493d26100817d1ada3d244e551858ce61afa8a4c0671e323dc40848e1ea06b08040118011033a24b444189dd136e05f41968f1904b6024426888c09e6301a4033842109a245a40b48f3100ce01a48b482010046004437b87031426247c4e788b10c8a19cc1d883330d7e1b9c2d585cd0342357c501856d1fd13cc6033892d13fe23044ee8267064e3cc47c181091c85401e034903512c2401c8358420a00f01a401180111f72401a882c1d50caa422e3c08827106940d620786fd0dee0fc47dc9035020e135c033806922d2008c00890810ce61afc845891110c625344a4819d01220cbc2d58d6d1e31422e0348023002208cc2d881a2a10301a483589749f7309e417582a287e33ee41f8503580d240d426888a120d716bc11b503580d2008c0088971200f08cc11b8fdd8b5a068a7dcc6f70e06284c4a886730b5e1afa7a4c6731e8316ac35f4345868a0cb44564f0786da0ddc762c9510e0625826c1c9b71a7615742b6853514d53546191840f09ae10841b782871a920dac12d4d49925a1bf449e425b9a86096c69d4d43936e1bf44e34d3b85ce18ec139861702fa293e32a82890e4f1dfc417442187e229dc37f89fe87e31bf43818a0e850f258437e897084b715742b3856d04b61bf4535872714dd096e543872715250746210825b07e2270c527828703a1296e22184d2850f0584539888f050e025c52384d114b50a1e539828714b72a6c380816514150a1e447813305b209cc034806708e613448b48a47095a279c3118d43120a02ec06d87570e461e8c145828d065a05ec0c0896d150616c411c41d1949e108412d83f11386))) (q (q (ReplayFast.packedGroup 6 0x11c2531c02100220d1240ac40f1029294e0128411004606fc2c1857d0a2608e62ea86730dce08e46cb49ff804a104401181bf0b0615f428989cb03a2103c13c836d06f2114c339860d0472173435e88158876135211cc673081e250411c86e68d830ebc2e3825b8366097a0e8c1bf04b60744150c58710fd07460df825b04f20bb431882a3054219cc0e886c10bcb110c258433393ce273c38189dc8543096c0df827905da18c4150818f0546019c034916908a60f4407483a307420ccc05584b08667103c279806900ce45ec2f28333102a1bdc4b088fb22ea26422f2c9e70dee2772199c06712da29cc48288cd0666179212dc1bf04b6272e32182fb0c4a27fa2fec62d1e81096e0df80230022096c1638389057207840ed85078b0606921c4c06920d5096e0df83890ce6191412d840f00460044373850709aa1b04363862d0b5e17340d281de8a0f096c0b084b08713096c0df84530712058c258438988a6019c0349169081e008400884d5016a272c1c486c688a73524229425b8c5e096c26886c10d8e17f43398a530a0e05946a44a5394c606fa283c06700d245a42078023002229cc4f389c3153e114c0ac890509e616ac2d784e3150625b40d28183065a3f9a12dc62f00ce01a48b481bf0046004412d8a530ce61b0435f8cd11a86279c4e188cd065e16ac2d78a830a0e25b26a1c64514c5294e0df8a5308a632b63218a6385f627fa529c1bf05e6272c32189ff8b0e198a4e5c2f3081e019c53989e71386233454f832f07a20e8c48284f30bcb138c0788f9884b70084008825b068b03a4056425b8c5e096c36086c70ce60e2212dc1bf0c5e0d14179806700d245a44e586730d4a20542f289ff13ba0cbc1e8823707460e8412d896093ff0bcc03486f707a208dc1d183a122f5272e31783450d7e27fc1c4c815071217964db86f713950e26033806922d2008c00885e50dee27bc2d585af065e42040d2838915151796033806922d2008c00889dd065e17924ffc1bf13f70bcc488c3a507a10d166a486730d8233441a28897936e1c0c4d443459a9219cc35f806700d245a40118011068a277446089ff064a17962d585af034a29ac1c48960868b019c03491690046004438183f1116208041a285ab1406141e0d28389830645220e8c40f04f218c417782a30d82028c05484d4837f298c0df81d10c7603ac0748d431a9219cc1c4892d13fe0b9c28385e5112e24442f4860f0c2a185c51d89b702b6128c15288fb14a605ec1c780c313ef073c15a91290ef5244644b86730bca0b9c31d806900ce11cc32a88310e4a05840ad87cd118223ec1c783bb06460ca48b489dc912f09944df89908bcb19142ae85670ada29bc2f28a6a8a0f01a40d481ad035629bc4888990871307443818d43037e298c6a48389094627dc339891f112e03a42078069004600440b088b109aa32b428389510b5e08dc11a86bd1e0e14bc0d14389923e0b9c33986450c76103c4fd816102b622c447584f109c2030c374838907560ebc4e7898104ea03c40d58f0182860ad48a78772995b103c08384c909aa32b26a4cfc11e01350e0b381be823304647084a63837e07440b3842092d3230437e88d092931bfc4cf47ab87561b0a394c7290f550a2e139828a9283191433986e48fcf210c3f3493984f20db417586310545249e02d89b49233463406d49118b860ebc12f48f785ce18ec8824781904e1e02361c06900ce09ec33f832084e302f405d88f6838b01a411b8069004600442d681a3046506fe0e88069004600440e281bf04e224b4441896105ce24446f786c308420e944df89910356246411b823307a216b417581a2923329dc30884210c760c8c1b4836f06ae350c46089dd04e602441c9912b05151b0e4b08911110624b40118021002219cc2d786c30d7a3c1c6a8862d136e230405681a314d602440c0891892232a5c53d89271f8109c60df81c503a21bf437b8d49122209c44a0897506e24202488c93d1222249e1b884ad8b5e1b1a138cd49074a074437e81bf0c7601a4033847305ce12b44b88893137e267c0d58559127209c406f87550e561eb415a839313d609ec1ab831884e301a4033827104e609d46a189eb06d20c622acc0bd0176298c5198908895b35241d286450ce61b9c0df81c503a2192c01180210022170c49384ad0c5e156436086bd1aa20dc42d585cd015a22844318969033a25246b680911e45249e6a483a50c8a19cc37385c3037e07140e88a33124e3dec3178fd98ba21af2493c3a50c8a09e417589269ef7019c0118021002202cc7bd86c7026e16bc2d585cd12b222844b4819d129235b404c8f229ef7019c6a8835b06e22564450894d11b62524798c0991e3313240788f0c9a93074438186f7037e0714325842112a2284c2d786730d861af41bd862f095a28cc0b441bf83a206fc7e08d491e03284c3818a7a9a9307440df8421038a11cc3398507125a27fc6a4855d0ada35e45354d4984ce0b9c31d8d49136e18c436086bd06460d842d589dd14d60e2c30983bb0caa3b163e68d5f906620c26a4c3391a75141e0e884210ce60804034806708e61c0c48f85071352225c69d8323065a45a44e748978c8a15742b3856d140e280c2f2c5c30a16155416386e68a0f0b9c33986450c76103c23982790c621af42cd85ab1abe280c2b686130caa) (ReplayFast.packedGroup 6 0x329c3ae82b490ef019c0348ebd04823e02418c40f00d2055c26b889f125a133477c824120851d7605d80f110be058444f472b927a09944cf427187da06fc0338ed71f261cac0ab875d027609c4484475d87da06fc395815700ce3e4c76b89bf08e61d744c8891511be0b7c09f91188ebb0fb40df872b02c233a403490191dae339c124875d22c20b8442f472b80ce0fb40df8f931caa26fc20784d72106044444f875d114909c61f681bf00ce3e4c76b89bf055604ec13888df0e56264443b80bd10cd1d7616f83ed037e33a40338f931dae339c0d59161027609c42ac890902b6224a138c3ed037e3b5c0338f9302761eac395875d1bde02f443b88e7065609c2395c40f02c2056c26b889b0e5623ea138c06907da06fc80c81e70cde415476b80671f2604ec3d589bf13ca0f0c3e887d3108e1f34419883119d20ecc239875d1bde02f488d887702d209c447988db06ea12844718a470c3a194a43bc40f02ae28cc26b872b11791d76207885b1106055c42b84d70e57133484146c18fa21f4c42343ed80d21b042c3864505f6198c31486270eba009400885f50c1e21fc3d58473081e008c00c802109a6077c0f0817b034a0b1c0db86e90dce0fb426e90530ba202cc11b832310ee28ec4eb887b1362140c13a82e10e55262641987a490ef293c52f8a1f145e21dc4c489ac94bf0f7485d8daf07fa436a527ca6b150e221c4dd8989898e025c7b5475d8d82161c32282fb0cc618a400886270bea21fc1d9802103c20b1c0db86e920a602cc6a5875d143e28ec53789b7149e29aa3aec3b30e021d744c48a2f150e2a4c527c09707ba15847aa49db812e0a2a360c7ab13b6279c54d832b0cde32c436049c390961ee2360c0690d82266c4e18ed71d9a090c77f85c3004a00642ea8a2b07da351477e83fd1de9270e03486c113361eac4f389e5148e40641858263048e1eec4b6904710861f2c1df82d71386063c2e88234948f0904125908d0b86009400c85d514560fb46cc908907fa41ba4edc2e30c761eac03486c113ca11cc4ed8a4713d628bc52783bf0f9a20cc41886570ca615742b5861703be2a1c0ca89c6949f01a41918325064e271c5038970948f0b8c31d80690c22194c41888330f9a0efc191832b067a0d044d2894d140f063c11949e587160e344be49db876610824e9c1b304aa0ae40ee49a9875a0952481c1111e1123be2c18d78912f15f43d6488b80d2019c1b0916890d715942b58a7e902b0eb454f47ad836e155a1ddc7cb07751e8e05684508f2b0e8454f47938c5e11423c8c72705151c8e32182fb23110cce048824f946e0a2a11cc6430b0a198a0f1c643231107460e881bf0046004411c833305e60dc41b6824f0bc216ac0d281e2849f0744199836d06e60d6c0df82f3049e08e4191841108e60f1c0ef81e102f606a416781b3036e172c33986e909ba1c8a395c2890efe200a391c16702be1e4413a872b1152232439188b48f2326944e989e504e61c8a395c2750e561b0c47189030e4623ba361c275072a03c4361472b90d621dc44587238c2e15944ff46c38c760ba405d8f008667093c11c81bf1396074423984530d860b1c1d887230666191420785c313b62504392c46109e11c8e1bc915902d11b0e0df89cb08a619cc322824f047207442088025004611cc37385c3066618c41bc8723102a3f62199c9cb08a61eac19982750ce60c8c03486c306fa16bc11a817b03261c9444b86130c2e26ea392c7250e06280c2af8a068e4b29ac2af8a6e8d870c8c0998d51149e1b0a391c6730c8a09e431887230c1a16ac28947238ce6191413c86310c1a144c0ca85348d871c8c3818a0313521b0c5034723936e29ac53786c38c2e060c2af8896895310ec306424f837e272c03484a908a61b044cd867314160744191806708e61b0c1bc837706c223344b6833304c6079c127890501e23de2127c1e71416098c1c684530c8a28cc1d88ebf14be1ba42da85c30c82137454781b1049e1e443c987950e561c8c39287c90f761fc41dd9117055617b422c46c3837e272c2548a0b00d2114c360899b071a19cc11c81d10646270c13982d70f46291c51983b11d7e297c36185c30c820df454785af046a06c40bd81931506188414487a10e561eb415a80bd02b6223a3d1ca0b05ae0e342298673064604cc1bd836712da0ccc13183bb0f921f2c39587230f721e8c88b85e3220e2a0c527c62d0b561af2523c9051386114c3228a73037e103c0348067119a298c0b482f903c20b0c16383210dd20ccc27884a309aa3cc452344a9837e272c0e8835b06e20dcc1b689e712da12a40b389c3119a0084008888f015a02440af8a4e953f06cc12a4a4f953e29cc207806709e6241427180f11e1d12a64e589c3119a01a403386c11336079c5318167111e024478180f102be241211cc1bf139608e431784b102ce17540df89cb047218bc22985f30c62074435c860f0bea1b9c22984a9146612c42ae832301d2114c1d5833304ea0b1c17c806708e6076c0b0817b112e270c5398a47120a3cc44664897912e27fe31d82dd149d08e60128411004606fc2c1857d0a26272c4ff82bf05e608e422949ff837e272c4ff86450c92114c529c167095d27fe00c81bf0afa45342c189cb03a2103c011801113fe294c2298371034a076c166816702be12c425784f30846)) (q (ReplayFast.packedGroup 6 0x3d061eb859708253c8e2cc85970c193c3e25984d69e03128438d4efd8262135277ac02908253b5e0bc81fe8dc71b8c2794ecd913a057c4594ebf8cf20c6a72ac4131bdf0f5c3064d998b2a104a6cbc1730339364617983d08f8720843e147878f0e20ec3cb4d798b2a07fc01584129aa312cc2794d4b8b2a45c26a4c62f0d7d3516033808522d5350e2ca81fe99d3192432284ee99bf0b0c30585548fb31c843ec4cdd80620182668c29103451d964108764997705cc11d4cb38dbe13ca351c6a30d5a18321e4c3c9079e0b4a641c5c70e351e763fe879c98ff16442094aa3835a0642537c40d09e1283e2e0841293af032c235445b8c8a0eac22d46e98c8a1ba24b4c3650cf21afa482c2fb03c123ae13c80a305de0a8a3e8c06700d20c6613d83188e8304cc097844c85a30044010810712d229bc168829301ce02b2168c90501a20b443e88aa31212041c20784d711f613340b48e4b1da641c40698d910062012c038874110761cb402f84050bbe41fa3e8c7d1120a0b444eb8107081e03c426b88eb09e631fa475c7ab0e1a279a3e8c90505a2275c068864b141e1f4447580f11906273a507c90505a2275c068890901e2320c4f547d1920a1bbc4b4832305c60f143e887d3108e192c0688611141e320e3d5871a98ff31fc0888ed3027e41f263fcdd7142704fc7264a0f920a1bbc53789690646041c068806907060e0414b82350b361a7434a84cd0cde2772482c2d113ae03441388c7f120a03c44f787ab139e27ac37f89e693df462c4f78a0f0de2284a63fc2d114de25a408380110042190c5518665053618a405a4aa394de041c06887d781d205a2168c06912d229bc06881071966334414b82d107520e0c11a85dd01a225a408382d114de32cc66883b105960a6c3eb49ef8df21bfc55142d192d229bc06881071966334414d82d104e21ee421042d180d225a453780d1020e32cc668829719760344083896914de32cc66880670f56054c168829b13de1f5e3eb827093df0344083896914de275c4f78cb319a201a4033835d02a6038c166825501720a5c3778cdd190631fc6eb8e3119d217742034cdd80d204447698cdf202233747ea820d19d32544431894505c2339e124916099a3019c0088021070202b41d480e302a532ce5378969020e0344033806902a232cc2fd85f505360c841c04cb394de25a408380d1002201a4010815b015a0a5c659842104e21c6c3d58cbb8706177411a4cb399661ee41384cb38c8629bc0088021020e02bc20785df0cce128438684ee996301c454bc05f10f71d0441d872c884321ec2108cba94df275c083840f14de37c408684d71c9529ee15e82b902a5241647589090dfe2412537c9d7020e103c088810909ae3ce24ebc10700ce381c486841d1f1125a6083840f13ae135c4b4431987520c624ebc9d713df041c486c40f09ad0346207816509ae0344486896913af275c08981111c85275e725810f209925a60338a6e921b034432e815f02ca22b448682710e22226c460840f00ce01a427988d509c6413c7c583032025243646886ef1526275c17b891081a3103c0b284d702ce004401083cd079609c406888c111a225a442b88cd0f7218a431580af117222a426380971e711ee632187b881a332c41e68271078e0f2c207816509ae057c0b38067121a19144f78a7b099213ec27b84cd1496224c48489eb01e232cc7c38f8b01a213c416984a103521b0c54d4a7b80ce004403480211c963e2480881091e7202b414b83691faa08344a680f111b527be033801100d2008447d89dd01e23de47038f89022e3c14056829706d23dbc1068960921b32c41e68271081e059426b815f02ce019c008802109e62a5c668890d11f629ec53989dd01e2381c7c48f8b022e1a2c3658f051f1e3e4405685cd10fd243603386f3099a24344f780f11f113346207815f09e6019c53b890913d62a8c07884e31f1532c61e68271078e103c0b284d702be059c033801100d2008413d87ab06420d5427986050bea02b46588cd114ee234444989c709ee024479d4cd180220084056827113ae13342678451147532c60338ed31c963e2483e8f39027e042444d4ca78606043c45648e791ce237a54fc0690f291cc64158730952725a44664a8f8ba20962334c6430cd129be7c18e0702363e22473c8db03ce239a531c41f210d297e321912e949f403c10a9076948f0bf48974a2f80d2403c768824b20f1275e46086f311a926c638684ae935b12bc255870d127b18a465640c5804a008c008801901920312186c27501e20c3248ec275061923ce1c5839111ce1eac48648bd8f922126425884890f7108450548778c860bec3314831827e03d23ebc4530f7319943318587037d1e9638085af13d51d763a18759907a1f5a395c0bd22c10fb63ee882b0e8909c672a841920c908fe13883ed037e11cc4df872b0f562794207823f12fa245413a832b0cde0b7c13383bf128a1f343e487d11066212c3e987a50eb21ee4405830d0eba229407888df146626340ad84d71322219c26680bd1d2a042406d475d8f5626fc4be82750eba20c40ab88de906304fc28189908ebb3b841ba816102ae25e443388df0c3a0a2405d81c701bd08fe132891d04ea0cac337883111b221dc078889f02c2217c17083bf0f9a1f24419884b0f621ee4185823f0482) (q (ReplayFast.packedGroup 6 0x12fc080521b8846128c23646778176037a33ac6750cee104a90cc39b0da1485e2af8190a42b090c0f752138c2e1952908c6711239483e33686d0a41b186c170833d13b5482e38483af0b8e4202904c6150926036c6c18652a40f1bd4902c391077d480e2e186eaa4030e3c1df51ff941e1b9a2ffc479101117ce2f985ff089d47f61bc88eaa3f7122c32951f98c6223aa8fbc09701b547d607e831ca3e70e3c8f8c6ff05c6194c76283bea3df19cc37451ed8966104a8f5c5150ae547a633c81fc94df29bc27783b10dcd479e3c087a6a3cb0ea43e951e3825212e426a5119881a1352075c43b0882461a072c0eb01ca0b4a63fd1190e590496092814d18fd478635784d2a3bf05ac0c351dd84d201d48edd1210f2d47663ce826ea35746ac20951d7801201828eacfe901f1474e4228694a3a319e47c151cf897a166420951cd848207aa8e5c20903d9472612081eca38f0b7432851c5849644928e1c7430ec603d28e0c4d709aa18bc33a860c903b0f4c40e51bf8cfe0eac37351bd82722bc28ddc7fd0d2946e62dd91b790461d2272ac4b309aa135c220843b0d4a461c72a51b585de0a8a8d9c3dd140946c621f9186a35f05cc11681a0a35b04ac0428102a357040c340831aa35312cc269418d831a00b28d3c7a105111fa640687e8a34b0eac33f831aa34700740d1477b85661dec0ea47f78f6e1fda8d0d11d00e9467e02b82d2a33b1174213519b82f2144a8ccc04b00bd465e0fc81fd036646561d3825ca3270904039454d8a9a0fba8c8c62b231f0bc4332518d827e01d28c5c0ad0c6e02ba8c4c6790639461e2c7858d0c1945ee03e8109106145de0ce81a10a620a8a8bac20d211945ce22b83e4a11b05ac846516ba00e18342c78412a2cf441c43d805ca2cb05d42a48512a033009c0d040b7a0320a8a058c0b7002602c28acc4b709723e0a8a7c5310a56453a8a8c4c10c193f6635a86a5200e3f64306514fa00e135c26a86a50951445e0849116a29304fc0385127807605ac0369127226144be12091490e861ce43c4912f00d9452e1d5867f0dd945261209124a28f092c89c514582e607f23fdc3a71f05139e27387fb0fbd450e3ed872ca25f00140f651298dbe13ba88cd12100e11d1e3b2874700e1445e03e80f4a22b18cc29c510f82d607b22a5c54b07d1442e0f48072a21311841f45107809644d22a3c1750a8d44160928c7ea11b092c0f6508982e200b2073c04501cd421e03e80f8a10714fc1f34f4187ce3afe2dd8cbb90461f8263fc08501fd1d763ae807695e3012c03845478a52151c2894aa38d821a5a4ffc5951a8632ec0fd49f7848207ba495c13f1062001c038484b804e02b2421c00900ed21060258737224201ca41ec03113ed0fc637783f09077192488448338c2e27fa3dcc6ef0f7120ae0348c7e904f18fc551477d84061df2410c6451255207e24c8af0901f451c8a141918c7e06422a1c63f0a85151631f85448a8318fc2a0430984ea0c2222cc64108b1202632091148ca718ec32946578c76195a328c63b0ca1195631d86548da718f436946d58c7a1b52367c63d0d9d1b5e31e86d68da318f4368428f84e60a3a144c27305110a36139828c8fa709ec75f47c780d23d023c2c7d30f091d7e3e9875e8f5f20cc3d7478f8f8e1e3a3a5c7c70e951dde41e87768feb20243fa47eb90121faa3b6c8090ed92036413880e8ffb210c42047f9908620323ddc8430f751da642187688edf212c3b747c58ffa1f123eec8210ff11c76415871c8f6b20ac3ee47b39076207a15ac7b505691ec63d982b48f5f1ec415a471f8f5e0ad2006c71f00191c7638e800c948f190c52347ad8c8e1eb244bc647112d275e21289d6a10319148bb423985f608e24fdc71113f541be033916aa0d7190c8a550658c86451282ac64322a12bd63218af48203019c080410380ce040a082c067020907f603481fc83ef01a40fb43e987a60fa2372c6450dc90c8613d8320863f09ec18f46ed8c8a1bb2373c6450dcd0c6e13d831a83f701a40fd41ff80d207fa0fcc06903f103fe03380fe884f0f5421346678c86199a331c6430cc5198632186608dd71914375408d84fe0232332c6430cc90a8e13c82a28aaf191c2ab455b8c8e156a2a9c6470aa5414e31091069daf191c88545558c8e15521f7c3d307dd0fae1e983ea8a270f5c28944698c9211a2238c64908e111ae324846a88df19242374cdf80d23b5a300c60119bd272e38989ca83a31bbc0e848f3871e23ca0dfc6ef037d413e2519166a09b08b48b950478b0a45923fdc8210ff5039e16980e7052a02b2821c7590e5d401e25b900690471ff441150358d9616f280cc0450341350e0348d4293ef337402f82e513ed404e01980d500bd20a63268c508be318b435f41d9856a17c441487ae834f0764169419f834e00540cf5007896a18327f4c78d0ecd1ede15a87d30f6d1d8e41e87629daf165c76b4fe7839a018a39cc83d0e713f960c981de9fb30f542094fc180621dd27ccd0930d1642727c9c27b221d3e465008a150dee28327c7c4b309a935e60348d789f1719f43744bdf97be2f6437b8be0863b09ec1d4831c9f0709ec18e446d8c9211b23cfc7c70f3d3dee211860c9ef3110c26a4775839a44ca3a7c8090ee9019641e874e80c701940008062900b357c40247f190661fc27b5c1730345) (ReplayFast.packedGroup 6 0x11940b890d7039a09a4103902d00d208647fc817304024b746828d07070643742ca81f903fa4a8c2e2825304a20bfc1898fa5026601e486984b323da3c3c3e383d5161f1ae430640799a0a341c944813f0e861d143b1873122f603ec7e08f5700f2491c0734383809639cc830846502e2435c0e68269040e40b4100826d07664b7401885b5220e17843a187450d661d8c3988061080a430c93a813307063c3c221831121a63d5c8bd8fa482e34b7423290611ce6341c2ea85df21ba437c776804b220e091c3a18789161e0ee484c813319ba40b412c820722ea09a49608ff903821b2436586f90dea1bec8698c15182612cc27984ef029e1ae42c084d502a205c4967c4a122d9337683085df21be2c3c1dc909925ba04cc2ea90dd1dda091c02592e125812c3e2ea90dd20c23bb488387430ec6091c02585df21be4b742328e73259e09ac816821d21322c3c09c92c119ba4b866828d070d921b2c86984b309de1f1c26b84d50d721aa47bd4b0fa0c239cc23285d521ba3bb4123826b043a4264967902d04da012c96e92db1f4a04cc9708b0f027e4b0486986c91aa14b860358e72961f2c3c0b38aa700b62c4296dc4b9025a4b6a96fc1c7043209ba967c46520c239cc10392cea5bb4b1c73952d981aa4b6203fc07f017603d2963c41d219915461e98d990bc11196232879722421e6439c8e7320c21544776511789ae135420986b90d5210fc6f74cdd826a04b47ab91171f491546018804b220e44e4578919321ba08f409c902d0b2a45c4100822b00da4b1c84c44658f361cc43cb91210f321ce48308e73006234146838ff9038e086403681071dda012c8838af119ba017486e813901a61754963816921ae42641e583c71f82101402a83eb229a430c232855105a54b6e1888100a5b3101403152d7a20e091c8ed52d58482464c8edd1db04d14b4e36592c0a5a3090413445cb8816172a967d06104de09ac0e6824321ae175486e4ebf8a7e090c75f52cd896647b491983d321714b069608072a53b118494e52cb860607c2964c05321054b1e083810f022a046c7d28f571a8a4332962c62b11d54b0e8168e7304224262960c749104616f20dcc01d0372453275fcebf07cd20962dd878f8f1e209295fc50b0aa544ce02683fd2266450c84152bd8f1a07c20a4c303022603e2044c089029203fa95dc2ed053d4ae614b819ca56f04bc1e68386a56b08c42c892a2a56714c4295860ca5630b7414652af84ea0e543db52ad835a150a0b8c045052e068c013827d02e2039a2a1c5090a854aae1b886c6a5530c440fd4ef580ce130c18a8ef4a54f1aec09985b309ae14c42959006a54b08b48a252338fb6448402983e500e2115491952a382e60c440fe43e7809a0f9a21cc4b3105510d621c85e7086947de16d91f69013030c40440e1898e186c21c40d981c20aac06c52a18cda1b3a8cfc2dd0ca5153602b854c80ab01548cf529f88323a2294ec4b309dd4a6e01380150165422e0e7908b0ca94a6620c8f569ed708dc7b5823a9cc7426420c8e62a52f12542b58654a52b479c146529387a6104a948c0c908d945ce02691729deb3bd408151a3801e468a947c72705194a3608180ff07520c6a945c45507c94a2609f8af0a50f0454111806ca50b42a42909090a5071aec35c8532a50304d4058527f89261854329526fa29a11b27a5c63b05d202ec3d7481f88e611ac40f4c7f809631fc0304f279e9608547935017842208743c1901698b349fc9378c58a4ff49f43c18e43042638c293ecc5b1ca10e0e09983828f0708543c1527b9bea105c7004feb81523faa93cc41f18c5491620b9244952f012c54b8072a4ef094412982d2a4eb04cc939c6b309b549c6299822d0a6d49be1108c5aa4db148428e8e7092571d84890892aa4d714bc11d526988323cca933c41920b949960e481c71ab1498e8c68c570e86000c930c73900d9497e01c8764a4bb012c0298d2aa4b7105c7375259819600b292bc27d02f2401a928c41f1f492bce9288af2a4ab153c1f75253883236a23b2d11702121d9439e806ca4a3103432386450b953fae31b82a4844b08947214fcf8452089c7e74c5b98b641441118fda98b7087410c8fea98b3492c7318c4f842e38aa626ce290a423a7257dce1318b201f46ff4af98ffa2132576caf915f63134575847f15d93136243848118a12bee57c8c4d15d212646274af9a4a2316c57c849515f5316e24d849718b5494623e8483090a2c02927c4df101149364248800a497088410d821f1c3d471e30b91c698b337fc7098e611bca316474b524980960182112c2251c39491e02a914ca48b107c6435243808a02b2920c083015948fe20f8df4a47b01f462b4d4380fa31660858c57a31a315688f883095e7350c66f827d200d207e579881f18aa120423d8c5898ab315c2468c5a903f124c40f848718a948ee20f84191a0948e620c90c2a46f39fc20b8e68a46b1cb420f84191f8342e48308fc11b5548ce09c84f0a4630f340b451cb80a60f9a421c209048209ac3cc87970f12448442191ca9b3301a46cc44e98d9613a2837c12920dd48be22b83e580a60f92916c59103f948ae02683e4a4530a344cc80dca44f06740d0858110fd4896309864ea44717140de8554a443037c281875f1015487e05e82db01b61d543ab91790efe11642f3828aa43b))))) (q (q (q (ReplayFast.packedGroup 6 0xedc1da87a504b240fc0ab886711be441c89a80bb15e7037c02887ee94171e7413548f79dda01a4123903f0f4a247c50185cf0b9a21fc81d856d14151e9620780690772305482041eb86ea1cfc3e2878d1dda0a04207888f2096055c18184f3069a07ac3d58a2f13ba32cc3d2907a911f1cfc3c691c88a331cfc3c6806700d23df48e48f86860b0dd439f878d0f3a1cdc776806700d20c1428c8f7d1f0e44c41208fb504d6173c1dc8fb68a331cfc3c687371256145c81c91cd20e5145e495830320710c167cb892b214906260348189046d097e17882a283b30bc4333418980d20c8c77b836906ea0d744588235031e065c1488299113e062412c88a504ca28ba0c4ca4b0cca174c333408180da1cfc3c687791dda0a04034817b030a0764040836906ea22c40c4823506ea3bb4034825f0ba241e412c8af284bf40fc80785cd039240ea0c4c0690b6a45d4807825904ca2292040c1d91dee01b439f87790502062428a878d1dda104403485b3010245d47644081850201b439f8779031207644508ef712e2097c1b589510f860e2c1918069060a25b417886650cce02042e9903e81030a04036873f0ef206140c481d911423bdc4b8807510c60b9412f836b12a21f0c1c5832302f61cdc3b0878d0e763bb41788665054a1bbc047808103db1f2c1df40818cde09d430c87bb0ffa247434a852103da145c67b824901010c1630c91f084bf0dac4a887c307161864191862b23e225b20ecc06d0e7e1de414081890a2a06140bd8eed0822019c034888f1f5a25b42b688f703b2097c18285f50c620c7c2d9894d06064a12182c25f02f6019c03484310572458c4a68303250a429c2e690aa84bf01a481d903f0b9a3ec20ecceed00da0a0439f8779030a0624447807510c60b940bd8fad11ee25b42b686130c76228439b87610f1a1cec03380690b6a45d4665901d1f7210c415382bb05720bac04780ab22c6097c4a88959129a25144f2902707ba0c140d582650a3207627dcc515082201a431885b31f63409c290903c91ef1cfc3c6806700d23df484688f69f5b0bc4315843091ef019c7da896d0ada3ec42e68fb30a423e72447c17b00d208ca0ecc7310102223c8cc88f681030204025804f0fde0372040c71d00fe02040ec4f37860601b495e873e9def0de41bb88a08f870dd41af894c850f0a1c4b6473d821e0c0c03683510f861cf2776c4191dc93b460ca85b29d93107c81e4a0780d2281a761c0f300e13ade20f90a899cf09046734ead8c6e02ac7dc40c580ce03126ddc3550cb9341e0338a7788323e7251dc06700d23cac0848f7c826f1f6c53b84cf1475031e0348ec9027e40e2051c20d0422028c14b8edb027e4292051cec3027e400204dd0a3206e0a5c1068ffe80eb026c05180a9081e01a426a80c700ea377c7648ed11dee081c09b40758136103c05180a909aa01d47248c13883a41c203ac09b081e028c05484d500d201d471b898d883a40da03ac0d30136103c05180a909aa031c140824100ea34b4741804b131a0a5c712816b0406071c01a8185225a01724c6c06700d2396c1818113115a22943a8c3a722c501d612080d30136103c05180a909aa031c0b382ef040e04dc6dd8031009601d402e81cd038e43cc7ff85df0bb60a5c14e866521ea1b1c21040758e5e1cb439c8789224201d403641378222230460987db06ee0e22063c0671c1e031620e8fac81370bbc033806901363adc7be815b22de03b40628f8705920b347d7824104aa263446f84e11321026e09b80d3050201a40638ead1d9200e403e810901361d4439e806d040e3b42063c2ef018e0b2407640c785de031c0764d05821204447af40c782c204dc03482cd018e0954682889b114a04fc0629073048240e2682c0c700d204247958f370482031446f813f1ec12bce12088a491cf088481e4137826e019c7078df905de103c5798107021a3a0c26b888b12720ddc3598a5f1d1a114c90588e7018a03b2473c0671c1e377c0348e371d0a47bc09f83b111cd2bce0b080671c1e377c177840f02b645bc44d84f11a0904de0338e0f00d238dc6fc82ef0546396c2fa830302160c7c4568af3026d341609f8e84982b055c659407580ea30540394cdd8482464c03a8c15801203c40f54c1382c222825eac207225d2bce051840f05de04cc15191f90c6e134a525c8cd118a184c45888d1115a0e2c8f847ff821a383a3edc7db0992133452547db9172131c468476587a60f54948455185ee1c3c488407980f236aa232c26b228201b21f6c247258106f60de825c870744dc02983ed2105094e3a587fe84a3426410e8e7282e305ac898407988ca4184739817121ae073403c9099043a09a413783b904a2437a03cd06100f2094c81682411dd9094e0348079047a05c486b92dd1ce6341c1c181df04a61ae435985e10b2a3bb43b2855124ae2bcc1b281f88ecb41840e68031217248d41fe87db17a24b3463f83e509c2434a129c38320c239cc2328ff925be05c40ef90d7039a00c412990b907fa44cc5e88bd521ba1c042eb90de84a74b74129806907a6104c25c8fa50966434c8308e7307063fe410c817121ae07340188eed026604fc26d8c7f0eca10147ab8443218509462eb825084a701e41299060870701e411e906102e608ac0fc82538b2a094686e82471dd901e67768e7320c2) (ReplayFast.packedGroup 6 0x236c4b6815f07e2258204dc007018a044420c90bc8103001c0838eed00ea04e4683810f022204fc040809b2462428a04dc40f02d2135c1e6870b1aa24292040c0071a0e044409c810700ea01a404080c702da40da040ceed1a0e04fc0038111021e042409c810700ea01a404080a302da026c682416d881e3c3c0b484f305d60db448840a381463d82040c0071a0e10640878139020e01d48c890910102431a07cc9ef137e26044a4899a810305a403fc36906da0a1a005c6710da5001e03f808101f205b444f816506ea001c1c48d40800f01fc07c808102da227c4968165123e055c03a885f05c2236405d8eed000e002c09f92208017019c6b2400780fe020407c816d113e055c0b2891f11e6236403a885f0402019c0348031000e002c7be416d940e0dd445a40f981f2020403f892281f3020445a808103d22552040c067060203e418388a1040e3e1c07c8301060e2284106820702da020414b8fd281033bb40408307113604fc18088a101f2081c0b690731826103c50b84f10c6e45b2183c16d026609de20c841d217903e60b6806901f204cc4c640f98602020403f80f9113d05b6180806902da0624450416d86020204033806902ca05b47be8d850062062403a8863001625420b6c30512a2258446d807510c63bb4207806711e6014418380071aca04fc1818dbd129a1eac279400785c202ec77680670062012c036800700161cdc13b816d1972448415987c923264432183c0671b3a0c1c7cb430580d20622180c07f00ea019c03482010602281c44f885f02ca247c1828f7d1b0a0c1e018800a860b281c18389151dda01a418282370ba228ba183c06903e20962182c069048208dc54789148603020403a836906ea05a20f4c41100d206241bc812f035e16cc527820711cd06be1768635032a0a920c4c189040e08448254189a01e087480e40f980ea10440348169114236ec54f88ad114a079c807821d0442086480e903d1f8a0db4768408180fe055c44f80690102063c11a85db03bd02060ab807f113e020445080f900d2403c1318815114903e64508207042a083410890771fa6412c2ed819505322bd483a88c50ad6233207ac2e505be21ca03fc07f0832416203fceed00d203d403f820704ce088403d8a8f207903d612382411b0a40fc0e685d5207501fe07a8eed00ea01a403f80f904b2251443388a500f60dd402d82371b3a17741dc8dc081f301a407c85d102ca22840b7c369046d03e603485d10bae175443f80f9128a229409ec375046d03e600c85c70b8a114c8a690e681eb01a445a816513e60994133898512aa09641ba81f08103055c0af88b080ff44bc8928d850e8600c4930407b93020594452400b9dda01b439b9121000e002400581af00e5002e776800700da1cdc89087610012002c07a82e100fe04e4495827701023bb4003806d0e6e1d8400580f5027a01ec07c82ff076601a4377816f199e05ac1818cc519de065c14882991dee0dd43328a4a82df001c13b8eed00da1cdc8908761001603d403f813d00f603e4170892b00d21ebc15987b1109e1ef43aa881701be06240b781e9060e451c89286d70a8a0c041ba88d5119232ac4524301860601a485581f18ba208da0f5c62b03b106260c48069203a0c2c77b83750cde23420c4c0690772403a07cc06d0e6e1d8400580f8810301cc2078069010245846678d111a2a092c6598d128103103c0349135232640fc81c8cb3208101ee003806d0e6e3bb44958761001603d409c808100f603e2040c40f00d206a40d7816d128a40e412a86e304b101ee45082e11dda01b439b807f2242001c004806912c2014403d83bf07860c0c28b91350f4a40fa03dc27700121f343d7910b199d014637787010e0625c44b68631231d001e036873b0e6e448477680750102062443188a1000e0c8c77b836b0f8625c44a88275071619bc170807b00fe07ac025805103e20a4414c895105c2037c3aa8fcb05661f3c31d83bf0f7225b20f8c07f05c23314159875501bd07ae3e18eed1d861c720a4cfc5052e3caa03dc27506463bb403380691efa32e448e8f750f7a0a5c785804f0e3a01ec3d7824900e5013e02780510f5d01fe3b0807e800f07ac0c488a100ea218c03687370ec24484776816502ae25444b088db11e60b8405d83010e0207c4495830501be1d7c7e5880b0f9e13fc1df83c30292001c8c9430585c21cec02588410e3a090403e8919078507c639f878d00ce3e5c19581f0860301d443182e10e763bb4140806712e2222c4a683011aca21041208f86860309d405d873d01e633bc18241eb8312228403a886300da1cec39b8eed00ce01a46678ccb1efa4074495903902ca254417081eb129a0c040ab88db017603cc182c71d00962bca0f5c40f0f561f44279418980da1cfc3e28eed050201a40c481eb07660da4182901d201e0d4c5058687048e40fc2e785cd02ca410443f8a92860b3bb403681eb06d21464140888f01a2412c343873c83d70624040806d0e7e1e34776806903d608c47e291c91fa507ae0f588b1031201a4503889f060a407480783b904ca410445288f78b9e0962182ceed00da14644478f37209507ae0c4808100da1cfc3c68eed00d20dd4182851903d63f149658fe283d70dd4503873722421cfc776807500d2065c0f58ccf1996407480788f71416)) (q (ReplayFast.packedGroup 6 0xd345018a87132a0d041318e430f06414207cc03f13c217744b28023002203e40d2829302de24c413081ed132905be011801112ca03e40d2829302de0f34501416f80d2098c4ca82590ba6274a07cc069111636ec1af8a03118a0b441338263126226540d983a704a900fe01f8a03079a177401f8a0301f205bc4b280070046004403481d918b105be034816e81f300fc50185dd00d203e41e6823681f300fc50185dd004600444b281a501f107b603485d704b103e603483cd18b100fe0f689bb05ae008c00880f9034a2594193838b07660bfc2ee86ef00ce0efc3e489c30ea223fc01f8161118a0df407883091c1208347b8403f8bba0bfc1d980f912ca0c9c0f68a6b0ea223fc1c589bb05ae1bbc1df87cd0fda357c0118011034a221c0b480bb0f7200fc3d280da807f26ec3778097147e1ab414287a5007e467c54146ad804600440d28e1f1c4a0dfc35687410902108c52b47b98f92270c3e689890f720a242f1830b040e101a3dcc219080d1d464dd8965002201a4010815b02ae221c462837d015a02447938df283db03e44b285dd03da1d444988267080d1e9624b8a228ef31264541475183da29ac17680071446122424b8a3f1fd6221a0f6c00701f2008c00881d98342288c2ef851714d503e61c585dd0dde01a411b8235064603e43e683bf05ae0b7c3a840f98bba01a411a817b046e0c8c37789891abe03e454182e30dc626ec1bb818f150e24c40f6861104ca19444ca856704b2171453f40f98bba01a411a817b046e0c8c3898a8701f224c40c787a481f317740348235046e008c00881c103da068c1328299132a03e40ec400d8ef200323d8c499110d1e964dd82d70c3a0a223c5c61d05151d46498818f13751cf65458a6b081e019c0b3816502be221c46288ff09e6126407884e31f5d1b0636086948e3b161c2fc46e38c2e0a2236fc2eb0daf18c421845458e2a0bdc52f4519867a27840288a868a2f12542448a8322ba28fa229c617233d0fc607888c486a71894330435180ce3af46f581091d610d3e4c4828a869b019c0348750860f03c409f89e10f560d945458a87060b1bd4180c66d0da50a4e0348407046a2592148c61700eb01d414442879dc204fc85841ed80d208d411b80230022068c6bf837505a223120f4c023002246442fc81a282db019c6eb8a131c0d05260348e8d2082085487f413b883e43f2063c41921890146033806906ca45a201fc03f1c91013e0a988fe807f019c7078ddf00d238dc003824100a21c4c38680691c6e377c12080671c1e322c64686ef000e175c74582591302268c4bc899f072219b416b861d01020a24145803f00fa080c0b5817b00d2251484682350f161c742cd804f23a502061c880758efe07b2028c3030e260c8c033806900a2458c1d3898112f20cf44cf4051939e269419e89ea800f019c0348281000e38dc6ef8e0f01020144083807506460c0c063824100fe1f041a6835107660ee43438e8d02760bc43158667054604c474186910bb23a2209dc71b0f5626fc4be40c7800e392203fd13f03dd01d60038e4900ea020402880071cb60dd4431836b12a20b843e1838b020e3bdc4b880a312da18ac17886650dde0efc3e4884900ce383c0978df900fa377c0348e370482251412c85b5241e25d436f8c571d09014602880811142001c6468c8b00d238dc6ef80671c1e01d442b807f11a2031c72d836911620d74456838b01462334178862b0cce19947248241114a03e62e98258818f019c03483230606281c456889f0f5636ec8b187d105ca235445883a711361bd4452813b19cd01fe028808100ce001c70780691c6e222c77b88ad0606396a028c08100ce001c7078ddf00d238dc140807f0d0e01441d9836d1cb60c0c1a787c1224244fc66e8e4880a301fc445808100ce001c70780691c6e0144191830307122532028c88b0102019c0038e0f00ea396c1bb886312c225444a682e100a203c41c58e8d077e236c35987cd0f923a0c3f68849021a132406d8959017202f44ae8a33084625d423584dd00150316329869701371ff4417407f80ce001c707840f09ae3a0c0868113026e37e472d863705260a5c0038e250102377c0348e3700ea026c03f8e8d079a05a409c80c51d16468484640c580d2173c2e9823503b2320c4a2407f8f7201fc210409b800e377c0348e3704823922040c00700d238dc0408e8904123922040c09b000e01a471b8e490406389414882990102199c2ec8664810301a40038e371bbe3924120809b010237e40338e0f018a24e41bc86b10d763a34741810d1162233445286f9137e2352062c00700d238dc72482031c4a377c120809b0102080420885b3035e14b42958e87018a031c1b580f90bba3a32063c8cd114a227c91185671191031600380691c6e39241018e250402104404d80811bf2019c7078c8f04f204349538e828137001c0348e371cb608147244081800e01a471b8e490406081471282971cb5001e0038107081e026c04084d70d661abc0338eb7021e107c7d940818136001c08380691a0e0424087890d0102031418286bb052e031c0a482272079031e10682152005031651d8f45042a1aec7b140a38c2247c2040c0071a0e043c040841f0189020631880071a0e043c8c8809b0102028a062d191215243fc1bb8f0712d9028e35d85af215a) (ReplayFast.packedGroup 6 0x357c327855d03c206dc0b74149882201a412182470b6e375453f857d036e07740c789650b66088476540f5873618f401f86ef000e11cc033827305ba467c41688490da21b4c12284dd09c60acc47f80b90746054a01fc007007e0744543814901ea2a2a0a4c007007e07440df80690f5627840a48795132a08fc06842879e5a0904757423f950e103c033806902ca057c46288ff14d6135c07884cd1d7209047bf4149800e00fc0e8823f140503d63798a6a807f103c033814904e203d4191803f132a090475e830313c21eac3e88a8b11fe29ac27984e31df500fe034803f12ca03d41918233004600441a689e1050e280c3ca83a1144e068a143c32306560e245434285869a278207ac285007e001c03380f51bd63af41438291118a04bc92f8eb08523019c75e8deb002200840838351022203a405784431df10a1e03380f51d7a0a1401f8965050e0a441b783f113c10a1e09c80f5000e0a1c08387d706a10a1e07a8deb050a2314099841d1df103d61428271029200fc4b280670482265407a88ff050e29ac1498a0311e60c1c1688e18860f001c239813f0a0620044058849126a0c1c90088c505ae0dd44dd42d180ce10647d4429384e200fc4b28067004600440348795052205941b4893113c223140d181c701e23dda143c271029209044ca80f511fe09c40a48241132a019c6b5813f1b92103c4df84f281eb01a412c806713520eb416681b302a624c426e85b502be056c50180f50b8e2a2c1c883bf117a1b52142c007081e019c7cd8e67050e055c14288c4850f3b840338f9b029209c41208995069a2784733803f000e103c47f80f1050e44bc39290a085230d5c32e4285822204248578f791e99076605e80da829301a47208419206100fe2088067004600440348201029239047c081d91f9a0694138821d0442408c8228297007e16ca0ecc0690292390410c8270829305241388207040638ba0a4c201082205242d98023002201a40d281a10542222c54189e103ce265412c82710b9a17141038ea102df21ac511414982923a94103827082930824138403f86f23cbc08488c4800f05bc01f8411029216cc0038a830c4a176c330400794d600fc0b789650046004400381a5050a076420881490b661c0c37b8a0315160e942e8908083b309c480282191d19001e535803f23222a0c0ec8006850b29ac0ecc495144505260b780230022052450181d915060a1414881a4850b0764541814914060a14148c00702ce1ec4535428583b22a0c0a48a0302de004401089bb050a265454f816702ca24c45358887015a23146b6849901223c72142c06902de259462c814914060a141ad837313c2079c46289bb00ce0044034802102ce057c44380ad11fe02440788f02850b0524501816f12ca26ec0348c5906460764541803f00ce0a141ac839f064219ac16842858292280c0b7896500d231640f6c165070907660a48a0302de259401f8023002201a42a282f72322034433281a50bea31640f6899504c207620f6c06700d20e840b28321070905260b78965007e008c0088149150646440d2829304ce076638e893082930eec0b78965007e006403482710292099c1318931132a06cc12c8a2304aa1714241848f09360b248a68a57147e486c443416f83b207b4501828515060b8c1848a870dfe145c0b789e107160a443e683be852301a40ec81ed14060a145418309150e1bfc01f82710a2e08d40b789e107160a444ca825902f6184417189891abe1b8c32889bb0b8a063c407429182f60b8c1328931031e0a444dd4517807e0a1454181ed14060c2454386ff04e2184417181d900d2166c28c8995071a09944988a230ba62a2c3d589e10cde1a544228d5f0bb629ac28b86528ba718443368695108a20fc6af88490ca6194490783ff048640c228cc06904b226fc2da8a8b072219b49078af90d290c2603483090b5e08d2184c1ed14060a145418309031e0764171817b13761b8c3bf87cb00a227841c583bf07771c0c535430980d216bc6bf8234850b07b4501803f00ce008c0088069004246444dd82850612297c523837b05760ae417d8887118a02b412a8931034602444ca823504ca1aec79c8f05022237c2184c1ed140600fc8c889bb05ae07640338023002201a4543871d1262068c11a85db0cc241ac33485f50c52221c15d82b9147e0c8412a920d13ca26543bf826507750a168c88023002201a411981a30b0e07a20f6c03f00460044034828503da2a0c2a282f720aa199431483090466161c0d14309947e2a1c4dd840f00ce0044010835706de278446280b509b2133c04c8f0d02be03c447f41ed850a26ec0ec803f03da0dc41ab836f150e278433782d1918a2a1c30b82dd081e019c53584d70dfa133474a8fbd0d2e04241a7884483db0a1401f8023002201a4119865d034627840f68d90850b00fc8c88dbb05d60da454189e107a207b61d2873c83b300fc19181d91406059432e8167118a27845358887065e26ec00391910ef10766191803f03da26ec8c88a071506076449841ed864a14620ecc069064608dc2d78a8706561bfc4f08271069a09944ca40f980b6075201fc6ef0bba00fc4f080f902df1eac5458051150e01a411b823506460d5c1ae817b140626ec1c882d700eb187403a40f9807e27842ee806700d2259407c865d22d2))) (q (q (ReplayFast.packedGroup 6 0x109e21d8426945f12cc3924a2781d224324bac44312e9288e045844e942f04e496d4a13a3d20b4200ac027002a4a6c0b080b48a331644168419b89663bf2042c067010a066c09584b90a3219c2503c6bb0b6513a609f84e89407297c332862909b127ce338819b23ca23624f7c8490da5279613d827d03fd2786173908a935326a420083f721c5275e4eb89e107fe0fd46d849e193ae36fc1f98db693af100c20083f721c9274e43f81a29377124c32a4915809632c2126c29704991b5e074813108861b5c4b8424d922a1ab2073c4b32465022625c80890262011403384b9220a0214073407180961cdc39d91210e6201c4039824d00bd144602a881c898718a42538510820b130c082483d8e8a1ed4917424d81760e64126883c8953110425449a99b7a0fcc6da49a3897204b426b48d9825623624cac30300fd263609a84da92eb04d493948d5825223524b8c44309b525b609984d692cb04c426d496181d204c426d81690dbe02c2496c0e9088624b24aec1cd22652566316853892ab1b4c92684fe92a304cc26d465f8cbe12ba4a4c219040e3f22498c303242924b609880ae8a4b2034292492b8e1642020eec1b303b9247e1d083d09233190c25746d78dae02c248ac02724851f061d286ea887b10f43e0490d8886075a3e0c0870f8106168eb818482eb05d428948ff860603da47bc37503450c1e19e8306853f063c1768375053d23ce30e886691cf05cc11586ac91b713b438d41d7852e4a020d3c1d7034d236625c84d891ab12e408048c5a382104a45ec2430b751ae645884d50d72401a458c4d709b61104803419b897246b20c6c19b031922b60099018914312842118448913f043c08a8d46911f09fc13d81028ff705cc16844c389864542168c1fd0ff607e20a5c40d0b65039e0a582d101cd222e00b802b033910c631a8430910f17d4301853690e7192406682d290d71aec0998f0e85231bd414840818de60202433c2db2451218e174920890bf18448f94841840e449a183c2dd060d013e30c804e826f041c09b41e9a0ca07a2419c613252d209e23a924e902f0c8c80b481584423f3a3c1c2210f05203e30a91fa900309cc41941b788ea06da371c2dd0dc50c161c8830480170e5c00547d78ac64ab23e2c61725611f0e16e92128f8312ec8ce47b9821a421a3d8c563104d1e961b58eac8dbf0db436f47958b224a922cbc59723350bbe1778fea8ef318c48fe40c98192486a2a3c5930a8d1d4632489d68473189c11c40fba23e03ea05bc0b7033d1d0625c92928e7b0fd4841472b8d5e135a36ac4b90252135a368c3a104b91b3e11e904c8d8318d4299457980d2473a285c50b0af23b5a356c045257119c60958d44824f053425f812701fd174e2e9909c8bd314b40d0409f813e00b22e9c4191ccd152e230854a8a330ea48d545178f8e1832208c413080f0f546f743f18c521982092c4bf02490f3e2c881f88777071c0258035069a01821a8c46109550d36396912123250c261fe9082860f1b8c39391c685a30f4c02b90888527118c27842918cda1b0490342858cde1a5a122c621051508fe084810d1d2100fe30c803e836f138440441498c6e02a48da40f585ce1942027c34703060a2201fc59f0cde0cd434a400780ce01a40038a87007e0c8c8b489e1009e2594193814914050146174927e809f001c543803f06460e2201fc007150e00fc02886b30292280c3778069009e27841c580f50f92270c424823f151619c4908830b0da216d412c899503ce092c12189651bae3b4c1bd8111118901460038a87007e06dc0338069000e2a1c8b489e10ce20524501838b007e1bbc1c48965048a014413187c9132a212412c85b50da109160038a8707122594033806922d2278401f8e43201608540f3905111ee265211fc007150e1c2401f41b78e122a2a0b7c4430545052601f80070e2e2a1a07ac38b00a3001c543803f0dde0efc17187131505013e0038a87007e019c011801100d2014444591690cf20c844b281a50d620e9c20382631329001e01f804f000e1c445014007809e1eac4f0838b0656001c23980f501462a0a07ac04f0e1a00fa027c04f140603d44ca814906460cac14240f5809e280c07a8149068205bc4b24149807e013c343871b14d6280c545866d0dde001c239814905560b8444384a7094a28fc52b911b249e45e441f41498292013c50192071515052601f804f0d0e1c6c5358a8b14060e4400387c90292212451f83050942137c52b416f86460cf450389ba82932a2c0278a03072219b401f86ef0f921f2c42487fd060a446c2718323065623fc3e889e081eb013c5018a8b0c7a00fc3778007126209940d582df01ea17a4308861b150628fc25084a714ae1cac44340f5809e280c49882df04ca2a2c1c8803f0dde03d446283c314d61f24424830509c6055c47f40f5809e280c13282df15160e44336803f0dde0d0c1de87cb0ffa1a5c2668a6a809f00fc0278995079e03d2027ca8b0cda00fc377800708e6019c0348a9f074224c438c8a8304b2095430882e70b6a0b34329882d10921b44367839d09ba013a07aca8b073619b4343803f0dde001c23980670e3229ac541861101ea24c41738653105a212436984dd09c6137c47f8a57074603340a940f5807e1c645418a6b0dde001c23980d101ea26ec0a49219109e) (ReplayFast.packedGroup 6 0x15ac60b4ca1882e32827fbc41f19313fae1238d4c9fc717447e9d245247632527e7c56515093366671841719b1332620c8cc889db13b41d880cd0dd218142384c41873202ec1594bb1988203c45d84fcd8bba14ca7e4cfc9201a08547224fc98412088471a4ef3a0ce3bcc42190329f8f0f5426b84509f8b1a142034e399f8a389c72582031c713f167e28219040e3f1a7e2cfd5041a40427e1c6350a713eee1d286e89d8719f489d4ded9c1639b40868df48ee3030c27081430ee61dc43f887bb08b217b41864bcb9d2239b42908e26977f3b0c10d8bbe8fcf105473945ef97963f52219c835105e20343f385270bde10ca11fcf69047e3eea6b0cc4d1ac237b270dce911b63105c7364bcb9b623a4410d8e26977f082470d41e79796079c5df494992923b0a7e0c79504ad3ef620c8f5096d72dac7474fb99a4a393c0e58e1c8fff37e43ff8e829f6f102c2d94fb383fe08da4aac66d09c60e744aa430d872a0c320a2c4dd02893ec6271839d06013ebe19b82849f53122c3278805900a13fa45bc8c7000e00b245ac8b5116e00b2439c2e710e53e6e7318e51040a38f27cbc221041238ca7c3c40909a9337620c8f9e96c7106484949e1835627825b0cb5d16c21bf45b1411382263e1c20c8cdc9f0f424c72b81171e85202627288089bdb3134738468f9f46425c0878e708d1b1a347cc8e628d1b1a3c34690cc84270844114902c82372d242b28b508233395c1098e348227046c08c8ded022637ea08cc10b0231046e08a811a96af2d345a986f716ad3e0626784cd14793dde69a8f75882e34a27b8c4171d212dae20a8e7096cb10648654b1996322dac5b284e516e52dae27184e116d52c6658a8b1309be2c627b1c41f1cd910c620f8e6e84a3094410f82211cad06360c68430814f1064848409f814e027a6bfc1b31afd3cbe82183e0801b05ac00691de9c873cbc7214f618f8e397a072c461103a1c940a880e48cbf100c89e454d883e398a243c443033503962a6805501ca197a0ecc48703b13d3619780910489127633d86e488af115c27c849c9e8b06cc12e4f378d5e136a797c4192091280e17b8a029e4f185c8e391bb105d061601a87990f361ddc398818483f716440fd4f07806a0172168c68305a132ee1258cba9df717d430185389df315bc2d1c1811a2d104635285a30d6a104277bc87f09613bb68bd911f25113b8603e810b01393b5e23884ae9da70fcc9174ed1888246a2765c5910ff53b2631984510c12456a439c1ab04c245fa34ec1b310e51a6634c85e30d3905be8c882f102dd0f161ca87e48783063c7d642a9878a0aa41e04ec3a222460a75bc1c7039a345a756d097102f148468b4783902e1e0a63ec33118f9258622189609a27019c3a04171840605c2683c2f71a2513063118d06884f13042134971826225c2450c62911413a5609a91169ccf08c49534e5f881a470272dc67b082539068838247237138de1fd91729c5f0fe41c14e2989c233ba3c1c783203e081c8284e0f8002464a0c3c21b030d38268438df385fe1e52509c173142537be0e68c7e9b93105c73f4949844225226e0c22b228932ee9648cbb0b750f9609f83e49b7f3e1482e813f1d9d23de47b81a09b7b171c1d786e69b7749b47104d67870e07d41c04c5b8c5a359c29c4815902a316a6d8c219044240226b6cd6d00f110b66d88e6d085a37d26d8c42f085637ea6c8c259074e07f26bfc3ad04b921ce1d688729aaf0bcc48f4c4d9aae31326b6c22704423f426b5c0791c8a086c7104d6180f214747104d578a36147c7154d4da3b601ca6a3c50f2299345e68b8e28809b0fec02691732286404a2aac0570aa93516221812b897204ac26a40718e6e448488380709a8305348374d1989661aec09a84d69a2f10647fb44e7806201b21f2c45709ce0f92226c6290942108c2264d158516047c3b687a89a271c642c086628f8b02443e243078dfe0c1a688c28923ce074a683c2db012e0a32682c58120c933de67b821d04323f7a67bd04904463f42677d0950832397a673c045052e069266ece5d1be6043470445138b1a144a076c2cd057603b266bc3f50705032e087821d00d9023621280cb01193356314866499a704c407484430161333e35d8950999708c46554cc78496331a662cce1040e334a447c129111d32e62c591ec996707241344cb1840629aa4f2c59113c932ae13d82790d7604cc1c24ca5a262090c3c3c78704d1327664a820719a9323e6478243048e3272647cca50482335a646c04b2325322e117827d84fa09ec9164801893620020fbc2c3058209f413d81f703fa165412e4c7d8c3a0a12447c4b9111d319e6408c59883233622aac50f0aa9117e31a860c884f117c2134c15883235ca425c84b0d59109e045842688bb11745374309809a0c22609c035039644ca587c41f15f3106c7364af5883e34a2579c41b1fe50a9e31882a6953f461c5034a8f883e4372412c825221d083e1078e21042a3f0a107c227041e38d2545c41f1cd52a1e20f8e709507252c0c089668b7714fc2dd4a7f882e38aa535cc7d18f60b4a52fcd171a320b4a08dcc67021e046c7864a579aae0dfa527c44323c1268e35d89a28d531aa4587437d825e0a5c1be4a4b887e021c057489f913e35840848d4c947f04bc35d8970947710a40cd408982620222519c3750165)) (q (ReplayFast.packedGroup 6 0x1ea42c087eb15c20f7407047f385ee18a45de8d07195a2b745708acd07c61f5c3f9915282370e943888167038a0dc41b783571a9221143748dbd0dce13742e1811b15a22abc5738ae315be1bf42668ad90aca125440291c6823718ec19182e91866046c59d8b51161a360c5964c3385d230cc24c8c5901762e145cd8b930aca352a619c2e918422e5c61f8c33012202ec2b28f0a98b30ba41998c291842184437e84cd100a194a5aac1b118812d360d58c40908b07141ab83a50e22352442282dd05d22b42422c1c506460d5c1b78371074a1c446a4884518422d345cb8adf01760ccc24d8c32908b19ac191884516aa2abc37e84cb18b1211633585f50c0a3f4c5688ae70c2e1bf426682570d2e2b6c42289891abe1e2c229808f08e6113a800cc410f413f4e24c8f8b173e30a405d83338c2e0cca7c5c6fd099a316264cc78b0f521ca43b688470246107c34d49ff81761d3a0e2c3a50e2227ec6a481c507a227fc33e867b0ce617d4302816502ce057c64c82bd0aa23e2c7e987c09fff06b40d88b1c9fef02ec9574fe3865e352a7e9c4f108260f4c014801708da02b47e384b09f1719f42e38d7903e1360e0d8827301763e2c24c87c31b0620b40488c4116593e2e5a68c3301223c2e24d8d838f86360c06d4cb181862b724ffc3a50e2227fc2e886e693ff1c441d28d4913f605946de86e7038a057c64c89ff046d14be2978cb09a97185c24c80910f221f0a64cc67f08b63e4c3738c99097e00a45074d4985d60da41e845178af2145a3bdc38d03560b7c3bd4193832645c268ad05f048240aa40bc51b102d2efe1208247205d252620f80788efb2efc4a48e3d0efa38aa428c0bd10a12efe4a48bbe961f105c5874bf3883e2f8a5f7cbef17e533962798470999312ac49e84ae9233192448c46b18d620a5c11892b6953f08c454f4cbf896e19d426c4cb7821232dc65ec4191ac5115e3268456996f042465f8109022a32f46644cb5996a32dc35cc8b10d7210ec3544cc78456352a65ec109022e339420f8cbd198e106465b4ce18d7610a44a84cbd999632f2663c1070212045c672841f19c2331a672c10919ca10647c28219038e4b5c7d385d124a1339620c8f7299c710647d34ce18d76399c20684d6918b401c4624cdd8c92191c1f44cd98d761acc2f04cc988323e52663c4191f49331610c8c74822f042408b8cdc81cb12cc0724cbf88323ad263ec73125b12fe67af81111e152fde04c828a97eb02642648d1497e31bf42638c7c97df2fd45f886f117dd2fd637c86f517e92fce5fc8bf30dfe2fda519ca33015d32c617582f303451aae35382311f6d1a7e34f86ab080d1a9e35386b7080d328e0e3803518cd328633a8d48993f0b1c15c81e08e9f0e5448e81430e9e1efa4aac48d12a932760d58265039d1f4e3e991a50e35326e1c680a2993312fc07f4c8f843632060e392d698f71c3c3734c798cde0c3207dc13f01f64a2262acc55251131ce944813f00fa470a5bdcc73249116662cc83131b812dce25d841296df2dcc5bd86fb16dd2dce37c870316e531d60e692d68b7f091c36585be904b14fc121882498e721ec03947878f0e05c2633c04b249221ec89a4955898e1bcc4aa4257899a0d24245809904ad31661748499018b1844062486385c64802157c09309261bfc05182af10c5306e17b866298330e947c54aa3899a2a8c903485189be0c144289152982f187419e828898170bc431580b71f592f9e31482fd094e19925dec62909421992260c4c1133247da5ddc3910df6036c36988490ea929ae24280bd01bd21463fa88508e171c2c1b683d081af016c06b425f8c56097a18cc0fd0631186e31582f10549182e309849b0ca9033e06792588c03187c2608527101a1e9a21bc48d017647da162c629259d0b0e3108181252a074a0dac36723a1062e0da818a84af186c14587a90e521fac42384370bda1a5a113c2052429079e0f38c6683ef176c68b41e78c020804113827d0bb6079c0fb8600844f18045f3822117c507de6628c9083cf180410081f703ce09f411382071991089e62c81e683ef079c2ae860104020b0c15b81f719c6089c65f81e10c1507de0f38601040208840fb8c9c83cf180410082c305820adc16281e704ae07dc5354257992a18041048c8083cf32040f38601040209f463d41e78aba302c2e88c99048631e42ee8c9b056e17ec33182c10c0e1b9c300820104fa0b0c12b827b04f20784631819f039a16ac0f38bbb0de22ef2605c6010402302c13e860105860b0415b82c519623202605cc950c02086c640460b8c1617ec13c8533033d2f962b185a297c7106403c4a5fa2ea44748a349e580622572300ca5f19b2297c7f182c3058209742fd82b70bb617744f2860117c6338252fcc171816157416182c11fc609742fd82b71832297c5f28ca294bf306460b8c0b0aba0b0c1608fe304ba17ec15b82c5183607340258feb14be2f962ee89e517c7198c5f28be29837306460b8c0b0aba0b0c1608fe304ba17ec15b8c7518e6091c2ee866317c530666058fe3194249e40e6804b1fd63fda60bcfe3182e1802605cc0b182f176c7e94c0b9922106467f4c09835a344207ac785107203d25f3d24519292f966478ce5198e327a5f1cbe517ce2f8c60685ad0abe30225f3c5610aca2f9c2d68c1897cb302c5f28c1b0b5a) (q (ReplayFast.packedGroup 6 0xdc4070815f0f6226fc20942498302016c60441d98c42187430b8b751a0e2de20a3c3a50e221b9c33d866b0bea18143e084dd017235240e2832306ae0dbc1b880e102be1ec40b3841300420044068889b015a135c05d81470eaa10dc22888b8828f0e4c4e1876f061609040a3411d81760e4c13a89c30ede0914185814716ce09243208c40817307141b780b911820dc41d287111a920c8c1ab80e102be1ec408e81419cb61b9a08ec8c1141d02e60e283cb02be03841d2871102ce0dc41b783570646352432281e70282023c058811d11f62b145c58bb30e0a0b6c30e826b0cde2e0c3d087a90efe0e4c4e18fcb105e24743cf8cd5176207645d38423051e02e4169846d00ae2e848a6849b2226036402d8b7e851f036c24d8ba0823b0e9438881671a9207140a0808f01c20dc419180f1051e2c0c61680bb0fd61dac08e841d023d1fae16d89890fda0a2c7a680db0c2e31742398d0518bd0a3e07080f1074a1c440b38d49038a0dbc0a080b1011e0c8c63c87bd13121fcc56a861d0f160a3c16e87eb16011fce4c480e10cde0e943888d49038a0dbc047832306ae0dc40af87b101761d3c26e87c104d626dc507426b85b61e2a0a0c26b01c20e943888d49038a0c8c1ab836f06e2057c3d8816711061c441d280c19cb647fa037c06f018205023f5c6291a0e32b457f8181159d09ae070826b01e20e943888d49038a0c8c1ab836f06e2057c3d8810101761fac78287f30f821b9c26e866b0e9d1fce2e385c1082635e44c88f0304823aa23f5c711074a35240e2832306de0dc4070815f06ae09ac05d80f10f62024461689b70cde1d3c26e8a0f0f8109ae13583a50e2235240e2832306ae0dbc1b880e102be1ec41e5816711f62b145c58bb3174a0b6c048866f0c3a1e2c3d087a90efe270c7e5882f0e0a2e0c1c9891d0f3e135c47d915f23fd1e7e23980db01b202f45d38bbd17622e8432a856b00b615745d68fe516fd1c161d287111a920714191835706de0dc4070815f0f621e7a135c201074a1c446a481c506460d5c1b7837101c2057c3d8810102ce1b241d9842909b609ac47d8ac517162ecc04982db0c4619bc2678f390f161e8439489c3108e1a6c3828b830f3f396c6de470587261f944218eae84d709d4078826b15aa2c0c04c84cf1e1909ae0498f0d1e0a3c5465484cf185a1c1416d862310aa0a2c3cf87a104de2d3413547b182020e943888167076600a400b80ad09ae1fac3e086e70bea19ac7e387b1110a23f44618a79147a024c0788f811e191ec626e84d7002e00a405681010fe621142648859121621744728093091a0b6c3d8878a90b3132479880f110da024c786484591ea21f4402c0f113fd1fce42c8ecd1156234c45d82db086e025c4cc878a8fd7135c00b8029015a040413a85b50b86171c6bc87eb0fe6201446588591d9a22ac453863f03620e5405d82db0fde10da402c4c9100a0264049886c900b3c347578f2d1e7203c412088e08fe71fac00b8029015a1fcc485889d10ba23d43378fc71f1618a448347f3802e00a405687f31196216445588a7117618fc0d882db1f8e3fdc31486331032233c90b88c68fe7135c00b8029015a03c43f98805112a21a42668eb91efe09047c44805812227244d9866f1f8e3e2c31489c48fe73c347828f031d52133412089a08fd709d44428a7111fa26e44618a79132602ec31f81b1072a0b6c0488757a2561e2a0c5c62103023442070c15f01c1046e240921e81c307141b8836f06ae0c8c1d287111a92046c070818b184e27a45ce8b531896279c13982db01221e2c3d087eb1b7a1b9c60185c3188e091631f8b54831703841d2871102ce07141b8836f06ae0c8c6a4818b0eae183c2fa86290c4e1ba46de86e709b602c426e85b50fe6091459d8c291842308c60f84cd012612347af865b1ece158460e4245817607141b783570646201412288450f421ea44098fcb032206c45ff843717f9211616d828b13b602445a54245838a0dbc1ab87110aba09142399054900b0b6c139863f187230044ed81b120010916191856104891fce314860f170a2e5c5868b9f172a0b6c26689db091a1ec63d4880709f91d5e0c587111836341c656855d0eae0ac415580bb170a2df45868b931732024402d82c28eaf1c4417b866508e6306c2ae8cad1a0e0e943ab8bc1134e269460e8c2305ca016c06f875510261ec42da8c7b0fd719f472d47578fd609143ab86210c3a3112122c2db1692091461a47eb85b62c845e38245812228dc122475785b606b402d80df1a221d5c0c0877f169e3114048878a83170bdc38883a50316306c6838cad0cca15ec5e48473186e30945cd8b511892310c02d8181012202ec479418b8c1e17d431486e70b8630fc6128b9b18760b6c4ed8999086d038608d83a50e22059c0e2835715ca038457185c30af631ec2fa8c1a81c31c440e28357074a059c08d8ae505ee2b7c6a48ad1157e0dbc557837115ce2b643f58323031613742708fbb15ba17d45de8cad09b602c456d80e115991fae23984890cca18a456d418b838a0d5c1d2871102ce352455f811b15ca0dbc1b882f715b20c8c322818b177a32c43f9418b95b22b9c5578adf099a21bc4388ad103ce136c0588adb01323d7c7b284ab243a118c04682d301c22b342c3818b03bd038604c84cd0c3a0b642b48bf71ece) (ReplayFast.packedGroup 6 0x3046de84dd1a920ecc33780f302022e345c484db099a2e3c3148b871d86306c1f18cdf0b9a3bcc87540f38cde306426e84eb04ea0b6c079826b07261e844e187e503ca06645d78ba70c7e06c405e82b2833309ac39488470c3a0e9433e86e7183213742758645023613347c5869b1752166c31482351d86151c60d4137874a1c440b38d49038a0dbc00680b1011e026c60c84dd09d6057c0708371064604dc0cc8ac515961334337861d19320b7416c8ac9127a2aea0ccc0e101e206641d2871102ce07141b781e70c8a0f2c04d8c1909d619f437385c301820dc478784bf064617542e88059035208fc0ec841f1f5508fe078839515d21dc457541d987ee0ff47d141a99c2238647068e131c2a0ff43458aee8333026c3888c19097e03840cc80f1197a347a0ccc1e70c8a0e940e283cb01361c4460c84eb0cfa1b9c2e180c102be0dbc1b88f0f02ce2b145658ac715861334560814187c636ca09bcad3157a030c0cc4101971630b407880bb03b103ce5c1811b170102561d2871102ce07141b78d49155a026c60c84eb05ba0b6404a82dd05b22adc2c38aa881bf18fc3208b66818301541f7407b80964b52006c3a50e22026c33e86e70b8616d40af81c5079636f460c84dd06de0dc478784bf09d603840b383231a9217542e883e90182016400684c1095e0344255400d80b2003407980df020201ec55a83e3156504065a183e3167d037e59b83e3166501ee16d80bb04ea040409b8b6916ce1874122807b0eaa0ff406f413785b619041f18ff716ee2db440584cb09f903ce02c8b5d16b62cf45588b5f1662190490f82db03623fdc04b880b16b2140c5b080d18c52306a006c059072a09d406880bb001a2d6c59e8b5f166219048a982db03621fda068c059155a2aac55981010186034416e82d9012b2adc04a8aa8801b01641ca8275017600345958b3f0202034417482e5168a2c7c04accc920a90166239905515d9003616d80bb072a09d40068b37166603440d481e11ffd003616d80bb072a09d4100810101a22da45b3866f0c3a18fc122807b0e9e1c7c3aa87a10ad2158407987bb01b6037c14483c5012a016400640d18c820342080c1a9036206ac0f08b24818309d40608b1516262a9c58b8b0b16122c443208481017a06c416d839307c6034615a87f522a503060608101083a38047028d1d1bee03446ff4101996e043470c8e0d1c2a347c70980d18d160ff45d140c1847e02e465b8d2f1cf637847258e8f07fa00cc6f740b9883e37ea04dc09b137e1c1204dc711038a0e946a4832306ae0dbc1b880e102be1ec401180b902ce030426b806901a2004404d88e31212237c42d8091099a0a1a008c021002202b204dc02301c203c405c83a50e2235240e2832306ae0dbc1b8815f0f6204041e58167024213242668513013604dc33581470176030c57b8bbd15f904de37486e70b8213c422681370825026e388815f038a0dbc1ab81010172008c07080f10242144c2668395074a059c1b883231a920a3c04d8b07186202ec16d8091028e050c2f1834f0ee5026e05c802302be07141b78357020203840788121099a0f2c1d2871102ce0dc41918d4906662b5c0a08b0508c6026c2fa85d50dcd118e0788121099a2bbc2b28f11196e384a0a0c3a50e2235240e2832306ae0dbc1b880e102be1ec42e18140866703c40908513099a0e5424c82e901761b0c2608771066630ac2318bfa8a2713dc78a8cb71c31118e32281e7035206c41698c2f08c6480a147c9c71126156454d82db09320cca090cf0d196e384204dc55d05ba185c7f181211596133437e8faf01361942090c55d05ba3f8c30b864503ce03c45fa812118f20c3457b866b0dd21b9c2e6828f1ef613c2090c61705ba1ef43df89891abe1db414587c3238e32dc27d8120823f1db408f8cb70241136e55e8f8b172113063ff8cb717f10a3e66f84da83332af40cc8ad683b319bc3a741998cde051e078874e80f70e4c13a863f03621edc3d782b310321ef43d08541051217ac0bd830b03ca08d2011c3a50e2235240e2832306ae0dbc1b880e102be1ec40b383b3028e008c0cc807b10ae283a03dc5c70c1e17042e1827505b617442098d7900f6226c464828f046906664548a0e80470e943888d49038a0c8c1ab836f06e203840af87b1028e171c2e180231f7619ac0cc8a0f02be038413a83a50e22059c0e2837106de0c8c6a483b300d2215c454807b1136232411a82db03b20a3e0bd8245234d06662e187110b3616b42e68a0f183622a446888c9119a2a4c003855f1e4d008e1d287111a920714191835706de0dc4070815f0f62051c2e085c70b86059c32281e70dc213c414784230c1a337c0cc85ad0a26008c5074199846a151c0ba819909ae104c764802101590a3e0af814701720e943888d49038a0c8c1ab836f06e203843d88167051e130450744db8a8e08d2260c06910ae22a444d88b9046a02ec246817b09810a3e26d85c30e2216b42e68a0f1836001c46487db119a2a4c2af9102828f0e943888d49038a0c8c1ab836f06e203840af87b102ce1b9c33d814710ae104a0a3c3a50e221b9c33d8d49038a0c8c1ab836f06e203840af87b1028e22a420941478e220e946a481c506de0c8c1ab837101c2057c3d886e70cf60a3c0a388a508250a3e1d287111a920714191835706de)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x170c2a947eb87ae0f4c32385570d4e1f9615d91548fb70f5c1e98a990f5a250a3ddc3d707a628243d68920858f16ac0f3842307ae0f4c54086470aa6155c2e186a705760b1c54683d10df228123d7c56f0ae22a123cfc3d30aba0f5c34d87070f5e1e7c3dd47d5883a416a3ddca910ae228a23d7c7070d36157421187af15222a5437e8a708f5f0f5c1e987af0aa51ec61eb83d315021eb449947af87ae0f4c3d685c3127624fc37889428e0f15741eb83d30e0e1e7e2e885528e0f157443f864303ce1a6c015801713821e7c2d785ab0e46189435381a112d624dc146817d0e0e28223cfc69b08462a543cf8a990de629c23cfc69b152a102c3cf8a09018200342d9479f88461c0453847578c8a1cf633984068d371a6c39e855d0eae3edc39185c08ee728342af8a048ee30b5c60b47679aae27ec2e547578ece08c439e869b0aba108c2e8867b0bc60ee48ab87568edb2a242b08a308ed7102c353822f0b6517062e08fcf144917062b085c08ecf15740ef873c8eaf28142b089f48e9f28642b08a408e7b1a6c39e85630ad2289239ec9330ac22492383c3391fbd1a6e2d6869b0aba14dc2d5870708451c7e04b8f1a8e0f1ba449f870592761bf449746e98ace15a451646e1898e230a362d057204a081c734469b8ba21a6a0f6c1ed13f51b0e67b8e571c8a085c710469b847216b40f3853d081600ac1ea83d30ab219ec34d85e30bd6086410385cd03fa0c4c36192b31fde14fc7fd46c387a633cc29f8d0a8d3719ec10e85ea8cf70f4c831853f20ad15662ac89568bf70f5c1ea867b13da284419c86f9139217ec552467b87ae0f541a383410de226ac4e88a150bf718d46e245ed92de2a741a08a0c8bd70f4c734853f1ce9178e1e9908f0a7e426a2e6c3d3204a14fc817453787ae00ac00b92270c4e14da2e0c55f1459169e015801710fe162e11c819c8ab70adc2fd86628a8f151c54a455992de15944b5454795221bfc504454187c642da28cc9f5145a1bfc518451393721bec4e644eb80b62252211c5131cee36bc27590df084609c42ed85d121b627948704513883213ac75285db04e2106469c80371d4213ac752842312ba174475344eb883e105c73b44db89b6125423e8a6089b728b423f8a1c893321e424c8a2c8983176c75044858812135a231c5c50ab511360188a9688470f4c85d84191d010fbe4d5833113a10cd68d989f8864f0cd4193832b12e50cd64a9833514210f161e28953065a26aa1e2c327064a252a1c9c393129e0d1c4f64393865a0cc44b9434f90ca228c048894a866f07346334317943a1d9443c42b5947a292413fc3d507a6126423f887d252228e2045c62d0a6501fe45989d1066e284203bc52d1ce209fc03b852b0a5a4a0c64985311922401c4b640778a5a39c413f852d192639c4648852b0a62401c03f806702520c5c04582b51a82164403b8de51d2e1d143da9293229e39f47698e86862f1a9426b42b581164a3203bc1290a5a324c29585311922401c3ca904d062e08f404580ff0272379403b804b1a6501fe2968c930a5614c464890071cc20ad46ff85151c26042c1a7807f0b1e1a941e28e711bfe0fbc02083e1072638ec03492931cfa0fdc69943ef8852134a1c9c34f0216421c3b38e4f1bca1e3410289f680ff14b47308e13069e0ad46ff810b192614ac2988c91200e101c95983931c760c7c03f83ef0b16169c74f84d709a6393c0ab8243084613c457d407f8a5a0ad46ff807d192614ac2988c91200e39c40208515040216c472784d3085210ec2118de51d0e090403f874d0faa02741f08485092e30f21f7c413129a081472743c58faa1d8484343938a5614c4296817324e214621a7c2ff06061e5471d42b58b5614b4649853119220ad429590070262135a199c045052e08c4097884a8633401c269427f882a3a3a045c27f01164aca16cc4151cd50b0e20a8e74856b14b45b542b180a61cf2147c41d1b49045e6f6811712063d42146c71518350a1e25e92b2849f1064699423fa0c608d65df8eee83c7106465741d98e0e078c15c908083a7178c36941c5816628cc7d641b58b5e1c4c36341a98ce6189438386be833315b443941438cf21b1209bc7092101035e16d8621030215bc14682c30f520ac47e580d6823b18544dd411b8c221bf4329410185b6024430e8349049d03ce38c8cac81c303f41d481b481bf0d8c06f40c3831e4aea02cc0c309c21c0c43182e308fe1f346af87f100b1037e0fa83188183189c6834095835a15a40e9405988b2179c329400d874a1c446a481c506460dbc0b3815f0136306427584dd001a023c02c8095162a2c4c553811b161502560e2836f0e22026c60c84eb074a19f437385c300b2037c0b38d49001a02c40478dbd09ba0f2c070827506e20c8c1ca80c115722ab45558ab5156602540d880c30ead0306060866f01e62d045958b3f0902040417482e5168a2c7c4d68cd4820302ec08e8a1a81e719bc16d826b0f42047459a811b166503065b88b4702362da202cc3a50e22059c6a481c506de0034058808f013619f43738c1909ba0dc478784eb0796057c0708357064604dc060839501e202ec0a381430bda19bc3b987ed0fe2175402c845901b60b6c61540c18e22306426e84eb074a35240608bb31722046c5d540c183ce19141d28711183213ac33e86e70b86) (ReplayFast.packedGroup 6 0xd54283819c84ab0f1c1e581dd08460f5c00b83d5005225bc4b188a30dee1bf44bb89730c8a47bc339870b0d52049c35e81170c5e02d208cc55703ba108c00b87e502320e846ab891f0da2095417585c71b2e084c4b789770dee258a08cc557004a0774205802b03f204644a385d5047d155e01281dd0b861f942ab85d50da214be205802b002e08dc11d81ff073e25a429783d08aaf155c21145c388460dc42abc00d0bf5098646988cf0dfa230a114c40b00560dbc1b9835903fa3f244b789730dfa258a109cd6d1ad507de1eb83d30fd907c61cf81fe804b00940fb81dd07ae0f4c3f28557084600ac00b800d0bc2172c0f887670742247c11d8d4905ee068c2fd862d24e107de01281dd08120f5c01483d303ee01e43f2816502be155c07f821304a208a472242139226255c451896b0ad21a3a08cd2c302320854109901a845308a482441f7804a455a086c93f14622a2477c89c8804b00942118409002e00a40b2815f02ce03fc086836906e202b426b81170047102446188d300461bcc46b410d83ba108c0fb810d1146230c2f08261062b3f2403c4261881600ac0fc81fd0b8e0d6c46b86f311a50436014840901fe043408b41f7802e108c205802b005202b41b6887f06aa0a5c2fd81fd0efa17842e18558821b005c014840901fe102c1eb802b07aa135426b915b0c5e0d6c1b681a503fa02b43be844f11ba253c0788cb4804b0774211840b0812009401490d71a0633fc0b2815f02ce417c07f8fa3021a39c411088a3021204447aa8e9521950436204801700520da41b880ad09ae3d54865810d0d16234a0eec5d10bb607dc3f981dd04c243643618eeb048e059c4348315130d1b0e0fb83a104c2176c67f8d030846096412e87e50d4e1b0c3b58313018236f42fd46c3881600ac11781fc8bf717ec3618a7d0de229e2361c6f70dfa2a922fdca9d15421bcc53a45e991fa230c4ef88051109099e3cf8a1083ef176c0fb85e90462099c0ee82611a2e17ec4d581810b5a28122fdc26704c233fc0fb8d030d4e2844211887f0fb517a60fb826703ba0704130842303ce176c68186a71f6e284429b87da83ef07dc133895303ba07042fd86c30056005c2f445fb84ce07743f981f712a607041308423081600ac00b9097042e081468b902b244e06840fe8a0d0b560bfc2fd41f784ce16bc50884230fb607dc2ed887e88c70f5c1e984628feb10747f941f784ce26ac0ee81c10056005c7ee826703ba09842d68a05030207da0beca8302fa05fc4de426784ce1fce13085db20bd13ae2758a308e0b1fac305caa50df629e2133c5db04cd168e117825884cf108c305826705f31c1416a426785f2108c13083b9212e077413382650c1621fc2d187010fe60bf44c986630bea36f23f9c1dd04c22884442831580b636a217cc26108460ee484b81dd04ce182c17c831510fe168c3f5c7010dea29f22d1c973139216b411885a31511182e13084230bb6340c67f905f0d4e0ee484b42f98df20be44bb45c58c5e11222a3c47914a9148e50a86f714011466174860a87630f8c4fe431595421bd454e42f98dfe1be42d78aa485db0ec484042c78fb6284211fc23f058e2efc125900c858f3b1c1218ece846b25bc381896283bb176c130905f19fe340c211823503ba1a9c2d785ab212e0c541dc895283bb08d41638fb703ba08e429b41dd884607743f5893f14220bec16aca9d0e0629e2163c23503ba0b5416382610b36108c2d685c505f60bb417c85470fe62a7454489c9112a185c28485230ff220bc30585188fe7077411a85c505f6108c3f5c7050fb728343cfc6fd14011c1637f870114e9171621189210b8a24fa11ac1dd08460bdc179893b0e0a24fc3788943001a077417982f71276108c382893f0de2250c175891b04c2417c01580171f6e244c0ce83471a2e221c84b82031b7a08d481547058b5e16ac18a891283bb0b1c130905f19fe340c21181dd0d4e425c1dc85af0b560c54489895312d61d9c6ab89fb21b2251c2db8976862b098467f8d030d4e425c1eb840b004a3f6482f802b002e085c1028d17205606943ca8679148508d6205802b0e09077611a85d104c2417c67f8d0308460f540ee81df062a1c1c1dc909704621aac73885a725662fbc2cc820720550c56130905f22ae33fc681840b08120f5411886ab1cce39c495990cb0d0a166418a835920563e8c103811111451c1e211869b942a28443798a0083bb077413090d920be108c383869b1342284412183b904c640ac84b822f12e51c1e130905f07a642dc205802b005227ec1d287c110d6049c3738e7121963e8c33f8eeb022207fc5ea902a83bb36f41d781dd036619fc7e0469b8d36091c775469b8846260c3808992846b108c49f823512421716380892e846b0b1c130905f084608d41e8869b0e0e171c2e289428e0f102c01589171dd63454382c22f03f11a6e130905f058e08d4211869b12861b9c2fa86630e091a6e2e28422846b24dc205802b07420e941cf89171286172c0ff85b704690b1e1eb83d30f5a0b1c49f85530a7a108c2e187db0b8b1bcc49742c78a7a098482f8cff1a06108c35387eb212e0ee43dd426187ae0f4c2ae869b0e0e1e7c2d785ab04c20b1c2b6856b14521eb4492426187ae00ac00b83d315222a144b785530f5a171449d81a1133a05fc1308fd08fdb)) (q (ReplayFast.packedGroup 6 0x417a09bd20b1326102c0158137075607fc11f420f841e29f437c8a74841f1c0c37d8aa0839f04b40ee8423039e18941078289035232b449786fb12850a26321815507ae0f540f386a8841f073c312820d02aa07c428a812d03ba108c107860719821afc1bd817c841f189432183d707aa1aa420381a90cf2144c0c08fdf064a277c37d89f0839f07c428a812d0846083c4e482d70c4228c414c893f021a06042b7857b152a06b4284852710221ca43c282890772073a14cc29902a9083e10781f0853310241bf41f1825a05540ee842303e20a6216ac5830a6907c61eb81f112b209565368703150907c61eb83d50c86095453686fb03e22a3214cc12d08460a64544870114d90a660aa81dd08120f5c16a8538838b1bfc0e2412d82aa077420483d7025a0a6429c862d05ab18cc2694299825a0554262820d0046077421183d707aa0f4c50281e7041e28442688a0113f2187c14c8921112e272c5048a0d0ee61bdc2458a150c8a1aa416a89ab0f8610cc1b3c1830476254a14cc023140a083c50881dd00f2079c0968155041a0f5c1ea829906f60d9c354817d19850a66011820d02aa083c50884d113f2187c500812d098a0b544d5818107422834245856d05310e860968023041e284450082d5135606047ef81dd0c4a1afc33c89d104760f1216ac02303ba108c3188fad0d7e283433986f71429083e0ee82fc825b0834015812d002e083c47b8323004628140aa81dd081201e41b389ab034a18841bd82d5141a0dfe656862909a50d9e1bc83751422167c4a9420f804604b450281dd041e284417ec59d00f10b56502817b07ae00ac00b83d31356068c37188970f4e2824406855f0a12149a107c12d02aa1314106802309a228044fc8023140a05ec0158017041e0b54506872313a50b5630f802303ba108c37b848b142a19cc0fb86bf141218c42af89ab053310cc3e1420f8046281430f817b03ba108c2ae820f141a1bdc2458a15086619cc3e186bf0c6226aa107c55d140a187c0bd802b002e272c2bd81a3141227d412f85090912023c29387e9086904b60aa802303ba108c1eb812d041e18b435f8a010a6619cc50a86f70b022832107c02314220774211820f0b021f6a107c40907ae0a62096c155041a008c0ee842308120f5c096837b041e0a668ad84d2841f0bf4508412d841a0554096802303ba108c1eb895305aa284410782990a660bf61b487da841f2844211840b0056005c1bf819d047228343788a150cfe0eac107819306410b5620583671b820c520aac20d00460774015801702aa0b5450886c706f20dec1d082fd03390e86205802305aa28440ee86c706ce00ac1bd81fd004a254a16ac42303ba0b521b4c02b002e16042c388f682ab108c0ee815505ab01e43458f62846b0f4c85c868b216908a602d918082ab08340ee802b002e055411486c706f20dec16a823505fb23bc0d2423588160774363837b00560d9c0fe8423004a08d216ac40b045208340ee86c706f600ac1b381fd06f20c8c0aa8423002e067462d802512de252c489896705c61be430b817d0ada25dc144920b0f4e251c3c08c9c845305540e2420f881600ac1d785c71b7a19fc0fe825a838b0b542114155841a083c114809502aa0dd47d64155812a27240aa8cad03ba09545448017005218a452682fd112a0da40e280971eae14747aa865b1e9e124451842fd8c5229341eb83d305fa196c25287ad1462299454a85610a810bf617d83d507a619a4948857f14ca28c454a847707c642ca0aac9c903ba0954544862107aa0f4c49f81811fe60e845f38a4d02aa0bf49488ff114ca11dc51842fd8cb604320aac2fd084610243328a79094a13dc7fa815509e10e861ea889506d22284314845114ca112404780bd08e613ac4334369912a005c0148a4d038a1c7a12ac3d704a902560ee83d7012a08de31380d98b0214ca04ac17b0056005c04a81a307ae0f4c2c38cad112e1c743148a9501b21294518876d0a82299206cca890a1229344e488950eda180204ac17b10fe0dd48c8818f04be4b14239893f011e225416f857b146213ac54a80d90eb60252114c02b002e08a411b81a50542068211bc5810b4d08a61078973041a07741eb8237045209563138538846f102c0158fad06be07f40124229841e2a244b981dd1392060c2d08ff8841f08340ee86c70c4a0de41bd820f045229b41bc837b0056005c3128229034a01e42d089cb122605f4579422987ae14cc29c85851115083e205862503ba1af433c802b0d8e0dec0fe86730846005c37d897700f2272c913820e841b008c0ee84231166083411488cf11861c0437d88d311ae189433986bc8453008c45982290845083601188b30846083446782298e06230a106c023116612140ee842307ae0f5432188c30df6235c0f8c1e70d5206a208cc4090c523f1a012c20f205a39cc1068ff8804700940ee811905ee07c4211802906de10241ab810306e20da426b80170052059c01180ad022d07c6205802b07a2247c0f88236804b077401281190c86161c114802b002e489c2bd82f70816084c2a8891f03f2251c2e5823e8453079c20483d700520e84489895702ca057c0b388a301fe21944b1805b092e34a465e8da302221ae46d2411983ba01e40f380250846155c08c822904aa0e8603c840b0056005c1098fc91b82) (ReplayFast.packedGroup 6 0x2f94538422988461c0401182158472161c43b8a6d0c5228f40eec3dd1441071611c85810a6d05be2d680d882ab259c1ee895a824f265c1ee898a823b24041ee88f482230f5c1e98a29112e2492012c4230e02009408882f9023a2f9c09a8a20823b023c083842307ae005c1ea8029015a462c057919108e612843828885199229546e2857b05c224bc32080bd13be29c40d680db04ea0e2c3f74111820e005c0148111039e21fc0e24111820e108c00b8029016a21fc17c4025839e009408e81270aba0444083848502320d0c211857b0b0e16046fd868b0d12133c4d98a451252290416b878b0a12060429287a6826b008c51e8581025b0f745364127804a156c0888107090a04641a184230e020ecc7c08f471ece0e04321802308460f5c1ea87051b8a189c536851b0a3e3da43558f1e823b10640114111820e121408c864308461c04011840b07a609e4315887f0c36097c2038ef5023a04447ae8a2107ee3552088c6430d16044478985810d5504767c08dfa804b041c21187010046102c1e9802504f2073c3218485023218ac12f84071dea32dc7c08e7b14420fdc697409987aa18dc2284025820e108c38082f9023226e404c8a3c8047108c0118127004a0256382869a804b009408e8643012a041c20483d707aa00a4312812d03ce101c3548679020604d465b8e570216382a09acf431e12043c6fa412d823a18940128095020e077420586c70d7a3bd408b4025804a047404a8107002e00a41064025812a041c01181dd0846102c204802b005204b40aa8103026a1b1c1bb81fd022e085414b802512a61bec4b14135825a047431582790c860254083840907ae0f54354816f09a904b60938423025a1fac21181270c1604b609380230e0d049e08e8095020e008c0ee842308120f5c1ea802907a604d40938a11025a18ac43f8dc50206274450084d7099a08d47cf80f10af623b44fa8a0909da0ec2096c11d012a041c00b8029025a083605a81c597ce02b2096c023026a049c4d58a11023a025408381dd08460f5c1ea84850d1a0e046e2862913f2133c0964135823a189414c4127823a025408381dd0812005c0148135024e2f9c26c80b5038a02540838017026a00a408e812717ce02d420484d91392293404c8f5103e3132453c4127824e02540838135002e00a4056848503ba071603c809506860a247cc4127812a041c09a8017005202b401188951392024419d8f430702116c0938f0f022d04d608e8095020e0774211840907ae005c1ea802907a618ac43f91911b8a040c26b82a10af6071408b80af114204d444a8a65146224fc1148a94838b0254083840909ae04740ee842307a62f9c252813514ca29345188a79152a0f8c26490b4826b1c0411a8a5514420f8c538411d8846047417c811d012a071409a8422838b047416381c5041a07c413c86310ead07160e7811d8046108c50682670046283416381c503ce1d5c3168631140a04742b6855f0f7508361638095020e108c00b802905fa083408e80b50c9a18bc2218cf50ead0b1e2118023041f083c7c841c580460c3c21181c5058d0c3e21182f9038b157421181c5023a09e43188757041e09e431887570046148c21142fd8046108c13c86310eae148c13c86310eae083a10ac2790c621d5c205802b06ee0a5c0fe802512ed047604a81070046108c00b802907a6047405a80ad0c5e03241068443042a083c14cc6450ce6079c203421593fa280423f86f719ea33e439e8a14841b02540838017005202d4317802303ba108c35e8673041e148a08ec095004607741ea81f113560b7430b820d0d8e0c8c08e882f0efe2fdc3c989f8823b0b743e18473089627e408e847910ea1d944fe420d8846008c04a81e70a4619cc32281070812101c31784d483e3108c1eb83d50df207c4317844f08a2083c322867303ce12a20f8c09503ba0834363821503e20a2604a8107081200a408b8103046f049c22d4215812a045c0ee8f570d8e025408384090052040c188830f06ca3ca46fa8127042a47bc4bb420d812a041c7c341f194a202644e641c5812a008c211813514190556318867906c21afa09ac1070812005c014820f14ea191433981e7080e18bc31884d5016a29244e284c9025b02647a8409583ba108c20583d70056005c1ea820d02aa04b409a8095038a0be4268820f0c8a19cc0f3920b0d5217f40d291e31f263eca0e7c2f90845071604a81c483530f5c3604095826a05540ee83d70056005c32181cf03e2079c06c81a30c5602540b781a9063103661eb8236812b00ac09a81f1002e489c0e7812d02aa08340ee84230fd6025431280d9034604c412f40d987ae03620f8c1550812272c1bf41cf839e083409a81dd07ae00ac00b88f70c4e0da429941cf85120a6209bc02b002e162c0d2413582aa083409b81cf1f5a04d430d41cf826e0716096820d03ba108c17c842306f218c48c2820e826f07740f881cf026e071417e8a9c838b073c09b8423038a04b209bc423025a073c1068155041e191426881f103ba0f5c1ea81e70d5204dc38189c50742060c11d896e8743083c7ef832513d2478c7c9413783ce108c10786450ce6101c307920b137228f453a8993026e24bc0c0856d04ca2784239849308f222143b28a54826f077403c842307ae0f4c44b8a710abe04dc2ea8ead0772))) (q (q (ReplayFast.packedGroup 6 0x27340558a50869728144d5834b02f60d9a22ec47304d609fc3b2848b0a8d11662ef85db0d8d10d64fe84df142910ce1ea85c4868b005c1ea802908a20d1422443ef8c4a1d5a1dec0a50c5e0e7a1d8c62f0ead0e7e1ea84d108a10d6e33c839f06b60c6a0eac4170d3103d617381ad0ace03d40ea43af89ba137c1908a5c8743372c6cf86911b850dae0cb836a872b244404a43818b363c9a1bfc41920bd0a36146893e86f32a244de833d14090dbe3718727101d0dae1eb8fc286d307d48d2427987ae0f5413c845e86cb254c19e894a86c30a841f743599cc62054627927c86af02f43aa875f22f220e422c85e7061d078615e82cd03c109ae13f826b0926123453a426b88e62214135889085eb0d5c44082f510f90d5e1ab82f5090228f21abca55091a28e21aac40907aa0f4c234846d019a13ca1a5c2dd251e114a190c3d507a60334238430f85d2194a185c2e905c2283217ec61d0c22271217ac47b08ea2212178c259074e1e52172c5c10f6228a42b58a9085b716dc90c42c7941a27a4160c66f07160cac18542b585c60f0c3e68d5f0ca218443098a88855f00941ea83d3019a236c2384025804a04dc5084095826e025455242a589c229a2150c33d0656269a149c38b06560ef2146c91b067a248209ac4b502690a262068a6e82071c44081427f88e60ad2135c48b04fd099e102893080df0e6403742498c462fda11cc3d516e508de16d89da84530d0c1574215843e3e5a106c3fd1d7d07762b58518838b1bcc7d8417d8a5245920aec625051905061d2892a826f1a1c0794071806201c209ac60508b902264478088825b05f4499891b0306244a086c12d147903ce04a802508120f4c04880f3142a28040e28a0903ba21d408688b302d2135c26684ed026e27f4150892113ea016c0a0410d804a03cc048816f140a008c086813502b90436012809101e607744d5810d026d07760b78a0500462f9c0ae4137935605bc502802310ea04dc0aec21513f104de0b78a0507aa18a42288cad13ea023c49080d780b6035a086c02501e602440b78a050c32025450a81c514121024269813302522f9c3148f9310ea32b44fa89d105b624842b48331049103ce048809508120f541e9810d05920b041d283a3073e03cc1e38a7d13e2243c279862b08e2273453483311c51043604882f707a204dc00b8029021a0dbc6a4820d06de024408c816f012a008c0068234826f10244b6410d812204340b78fb7004605741b5812f026e1df44b1896702c6256c26384191795058e1ea862908a1057604a809102de3edc086815d05ee00ac00b802907a60e1443f862b054215ec0d082a50efa059c05789631146244c4b5895710ca2ef4266805b0282257a0aec029020204dc3be8977046e040a086c16f1f6e02542058409005607f4188810106b2043409b84d711ae29f44bb89cd151a13340c185ee829f053c14940918846024437e80251402108c04886fd081200a40ae81070bf60e94006815f02ce258c47e80ff110a0d2c08189df04ea19bc1ca8c790bd21ef426e8f4b0f82480c2e38a710362264a0aec165118504862c18fe4820704347c94101873e0bac1aa83d081230254012840b0056283455083a501220bac6a483d112de0d540fe836b119e00a42048355020627a40af8a7509ae241c2668e3901e20a5c0904091938a009450680910692058a048c025141a2714080815d112209ac048816382ca233a0aec02502ce2832086c3a5081600ac0864101804a283404a8aa1074a102c204802b00521e844e1810111220bd40ae816307a2241c07f88cf18f227a4086c67f06ae36f40fc83208203025455083d3020202ec05e890709da2982080c0d30f523f2c0128a0d138a29d420480170052057c0b28907119e135c056843702022924239844a81e7102c20482cb073e3f1204ac423012a1b242fd409582de03cc544809505ee1b24011840907a628c41ee810d149a15ec2c38be7177a29e454a893f09d6299427784df07c636d2079c16f08461bcc53684230de6025417b86c90c7a10241e981dd144228f45f38629177a221460d80f314aa13bc2bd892f017a29c402d82e507c606b43eb8c6d1b6a206436687b683bb108c37981dd004502563648095084508561ee89f4804b108c1d980250d9202520e7ca4d07ba2a22012c423004a0be20c5c57703ed00960b78025154a071454a8a8900460f5c1ea81cf0b0e24fc51883dd149a18a46e2818b13d9073e0128a31021b21fc54480230056005c1ee8a4d0c5232b40d1810c838b15ec0fb418b835a18fc1c5827517ce2254170805b031627248c884a114ca02f43f78a6a8317158c0d68325031504d6314822910fd009621183d707a61c0401281cf042a230c38285c91b7a05bc53885f50cfe29b465689df125e071419582df035a158c510813517ce221402d818b137208a617880ab05460da41524215839e08541144235946a2a341ee8a50842b108c380802307a61c144c984ed14aa08542118705125e071416f81ab04ca15742bd858114e229b4510813507c62f9c2a1888510321e1407c4229839e108c3808705132623f4114892f0472071611a8a6d02df05bc0e2423984ca108c38283d707aa15742bd8a71144218fc09a8be70c5222146e280bb00b6277c13a877a846b1454497802b002e21fc0fb81a31372) (ReplayFast.packedGroup 6 0x185432a8839126a05fc17c81958c5a1d5a0bfc42305520f0c3848323071a0e2c53c899313be0d041b48962828729d417183d707aa0ec431982f914f2371430889df0ca23b14149411b94ea0b8c0f38a6d07ba184c2b58a3d07620be415a8651055a0e3c1c6882d11fa264c40982af08c6295469e8a708193079c06482f90e061d5c317862d09150326211870901920b7c171830b05ae24ec54e8891138a037c4f4866f06560aa43e587fd22362924177818f032a25bc01f8a8481bf19141eb83d50cfe371413c863709150326211870901920aa488683c306460e341c580df134223844bf83430cfe47d445340df80b2108c38480c905520f0c1c6838b01be02cc41b8807092a44346418111229627b4474834302ae22ba088c4dd0a05037e19185ed133a0da44f440c980b21f346af80b301be0324239849709b61d9444840df80b2037c2ae87af01f307dc17240df88460f4c06f83f70bbe41a206fc5df1b25032621187090f9a357c0598a9d0f9e201c29d818b1522032406f893b035a03e444881610a0a133446740df87a6160c83483f71b2503261e983f508063632059c4230e121254419811b0cae2a242b2818b1529016651080b313ea032406f8a2d0e060b8c21180e100b21c2451881110f9a357c08d84730eca136a088c02b002e007c0148293055244344ea8323068623c433f91f5116903864fa8a2101be28b438184230e3628d41c88a21145a1c0c21182e303ce0f5c1ea83c30f9a357c4078a1901c2044432486a31c8504463e488490f9a357c5168a1d09b6137c0e9865281c306bc0d040df93ea036c51a86fb0722066421183230e2628c40888341067a214c4ab89af126a0f0449282df0785036e0f380da8193079c05980510192036e38683ef00490326059805113ea28841e98a2d0e060b8c21187091462016406d80c909b6046c41c893501be23c49008323067a05244d740df816601440ad805881b728b451889f505c628843818a19098e203c416883722f2201c516845d143228841ea83d309fe137441d8a1d036e06d202cca2d13ea288438184230e1228c4308802b002e0f5400f802907a621e424c830f106e201c02c8a19098e08a427f88b509ba055c41d88f109c2287202cc9f5144228b438184230e1228c41eb83d500b20cf419589af13aa18dc6e240599442126451689f50e06108c3848a310c2221e41878839126a20d43c082e307ae0f5442f8c9b077e23c44c3838b19063d244ea8d7f1b8a07d4319817e80a3079c4fa8a2107ae28d437d83910846037c516871b05c6038402c88790932014431783bf01b61f3448c8d5f0d3e195c187855d0c2614cc5124059944228d41e981431432032450e8059036b056c478414385c61bec4078839126a4812070ca21146a037c51682e30df6079c20483d507a606840d78a1908ba203c416917902861de44d7832513aa038427988f11076202450e4143864610240158017003e00a445a84d506760cfc19489af12ae275431885af028506be191802b002e007c01483bd029222d419d89ae834328b41718a21146a1bec1eb802b002e0f5400f802910f21264028862f01b62464306867913aa0c9419489af073e22d206dca3514420f541aa844f143a023c26f80bd06ae036a028c879145a28d45108a19096201441aa882d143a45e426f80bd0bfd037e37d84230056005c00f80290e2628c40cc832306820d0c19e832b12ae22d44d789d507824b1412f892510f202ac1328a19130e255406f88f083331bec2118713146204444298935109a1ff4336911b1432481c16f82e1124a21e42c384c282230c140e284dd09be23c41908a1c816704440cc816710f200ac00b802903ce00343ab89570c5e18b43128631143202cc1358a25034a12c44d7809703063c720ccc11114420f5c015801707aa00a451a81e70e2e108c37b8a2d0c86272c2a282f702ba0304312857b0c1a19e40cc836d1272302c49681b4833327545128925081600ac00b89af034606040cc83710d4e255c0fe877c833328a451a802b002e007c0148165123e22d44c385cb065e16dc7f64111946204dc3888a31026e1bbc5108a35022224940d78a1d055628a438c8a2d0dd2136c308864f105a21240cc81a0855706bc51881370e3228d45108a1d09be28c433681370dde28b426d82e708c6046c4c3882d073627ba0d7ca31146a19b409b86ef14420d5423981af14521c6451682e708c6046c4c3882d0736212436981c509ba0c8447841af946204dc38c835508e628c451a81370dde288451686e90c22193c4168849038a06860af88f0822328c451a866d026e1bbc51081c105e6079c38c8111145a18440d0835508e606bc416884905b607144c3869d11e106be187816710f106865168611026e1bbc26d8a1d09be06844278d5f0fe2046c3278453061e0aac2e089af10f2209c0d780a91431068633681370dde0b6c0cc92a1130e23c42da8d7e83330e74272830082ff28b44928a250ada00ac00b81a112ae05fc0cc8d17130e118c2c44317826e1bbc30883d707aa213442787fd1abe194c18b8a190c6611248ad84c50b361a4a1b5c5ad06d50c5e23c8493062d122e5248485945a0f74542447f90f20f74444447b8c5a18c44de437786ee12b223ac339129d11a650286fb1519117e1eb85ab0a710e7e055839e86cf)) (q (ReplayFast.packedGroup 6 0x3f4417814281fb10243bf87fd0ee20a2c34a8521011e29b4061c6331f8d02ce7c082e303ce19141eb83d50cd619bc30689df0c6603e45368651060e060c41c8963126a0efc0bf838d132501fe17180c3240223f41578a55090601fc22940a5807e0164027806500ea026417181e7023612540598837100e029407e88aa814b01640f3803f0236013c032807501320b8c059882f0efe125420484230e120bf43b8828b011e029426684c711763f1c31980f9118e414c29088a31e4e19bc457817f1936229a052c0b300ff01fc41740998812079c08d84230e12135c1e98a75119e271426682d7018648041df8907071a0abc4ce8a6108c63d2454883e31ace427a03ac04f00ca0bf402c81e7007e046c32283d707aa0f4c04c813d138a09cc16b807513d219fc6e28633150a02941df87cd0f9226243b89053030225bc49d836302fe225c8fa899d1522058448382451121029601f838f02ae241a03ac2d7071619bc0528a8502221a54290807482230b5c4238935077d02961c5842303ce0f5c1ea86330c1a028c0bd87710efe1ca43e5884702220a1444884c5014a114209ec04f00ca0bf402c81e7007e046c171813d018a050e32983ff238d04f6417803f009e016420a87fd03ce046c0ea40c59372271417180b28133016401f804f00ca0f6417e805903ce046c21187090c8a292413f89b305c6194c417877f0ffa1dc40bd80990bba177c29a40a3910e176477d409985fa0f5c1ea863914821834290866b0d290196027805903ce00fc08d80c900ca028c04c810d0286292413f82e30c22194c416882f1072270c3fe8935018a02a433f813c82870164242861509120b8c329882d105e20e44e187fd126a031488d80a90cd604f61af91f524020472062c66f05821a540f2859b041204f40aa40a993b20f744f14099884619141eb83d50c6e02ac6e2860d0132113c33586dd0db2131423980a905c60312054c0ab0132131431b802b002e27a4542838b0c321a5c41f8847138624d416381e50222224447582ef06ea23dc4b7825b04c62672051c065009e01640f3803f0236108c384840909ae028c53a88cf01be27a42428a85099a0e2c5248619050a02a44238891126a044618583be8147102402c81e7007e046c211870909ae019402782e30c2203e432888371072201c49a8143014618dc08880f48147079c32283d707aa3714306866b0145044602c80170052117425880af1f0204447af8885012628f20a1c2e30812135c02c80a92402056c08e4111892a03f6266850481eb22ec1ee88c6815302a404c40a381ea277c442838b0936028a07ac61105c61254059882f0ffa1a5c26688af0716028a061c7cb00ff1ff40ea4065807e01640f3811b0c6a050c211404f80b2079c01f811b08461c240648a9d14f20b8c059882f10721dfc49a80650186013c03f89ec809f0b8c21187090c8a0f5c1ea867f1b8a09e43078633139229341248237009e234a061c7090c8a102c19180c313da19fc1d587d304f2272419c89730b5a05fc4d0823b04ca064c49f40c3864a0c9c1b589c880cb01640f3811b08461c2454e8a7905c602cc41c8935105e1dfc416864507ae0f541e98a8907ba293403289c90c6e371430689ed0db601fc19183290292234c05582a3089e02fe15e8ed680ff0e2c1df406585c6108c384905312e601941df838d071626840bf89ec80cb09cc17183d707a60c8c19d832511a627b433f817f23ea26844858265127e225c54a8245009f058444a403f83ce016401f8a110762065419a403f9402016450684950c76032434386110dfa03d450280f907ba48944fc882d105e20dc41c877f0ffa3f2c02789d1033200fc31b81af12a60c8c03f88eb0156055c43a80c311da0c2c33b8ff703862482027ca0507ba27e437e849507ae0f5433f8dc5075618dc4d582dd009e254c0bf80650dc61484265869880cb260c4d58a0507be0f74308813706460d247c188b301fa23b42ee839912a626ac16e82730c760f5c00b83d306963dac0e0889704de28243cc81b1048a01943db80bf013903d650086fd0c221a1c24a864507ae0f540c58a090aca193c41788370efe1ff47e581a10cfe371413c8633135627e416e84c704ae22cc07a832323ea23b421b816110e903d6371869902f6086c2cd895306c608ea064c1e70c8a016420483d707aa0f4c0648a01141a1254088818b141215940ca802514221bbc308864f105e1dfc3fe81a10cfe371413c8633135627e426984c7036a1b8c34c817b0b360b54490906707ee03d20dac323068e254c2d6926b20fd06865088611004a1bbc4e881a1035e0dac19341af8cde446c14289f9098a133404c80ab116506864e8866f13560d841c089ab13a20f5c1b08bf10dc627e40bd9114822303245008059141a12540f383d707aa281407c83dd0c2627e41d8802514221bbc2eb9225105e20dc3fe8fcb022218dc6e289d1007e254c0d0832300fe05240ab80ab053e21d4476892100b60c2c33b4111940212540f383dd13f20ec401286ef244a20dc403882f0efe28440cc8111229506861428e43099a0dd44594199935627441b0866f0dc61484793417f83ea3d2207cc55d0ae203e20a1c3d70bbe3f3208dc2f90eae0ec4316825507ba28f43818a488193079c02c80c914ea0b8c08d818b14e215940a18a3d08ba) (q (ReplayFast.packedGroup 6 0x130c2508861111a26d4440409787ae0f4c01f8065004a175c2a98059001a036c0488409046a01bc08684a509de02541ee8a39125229141f184df0ade43b204ac3d31266296454083e309be15a48764091812216040064091816600fc032802507ae003432c8fcc80cb019404b813680cb00fc0518a9d007e024431482f70c8610240f38719080e02541ca8c1b0cfe026c2ed816500ca0e12051c64b0019024e0498a4d03e2234a049cf810dc222ea048c091007e102400b802902ce059426980af01460f3409b8a4d112a234c53c8093099202e47b440a382ca1024014815f01fe005c0b380af007e134c05180a902260984388842281530594204802902be03fc7c9801702ce02bc387825f01e602a2048c0a3007e102404d80908153102401480ff09a6293446989ed14f2242c79889c881230594204802902be03fc00b8167015e134c20585b30e22040c060842301220984526889513da29e448580931e31028e01f8095012f1c64006403f807e0032045c4171d1101d61eb808a807f01d4205840907ae00ac00b83d50c861894062803f0a8a057417b87150532079c4e5816f012e1aa4054816507a2247c07884ef1ef20e8c0b3852f03fe068c04c877d069e02fc7904097807e1c540b789cb02ba151402c80c50c4a01d4205802b08b24aac051837306da07f403f877d02a900fe06d80bb08e61c4c2118097018a190c03a840b07ae00ac1ea81e7139605bc3548059007e2f9c2508163011e030c50a8a8d1132250c06b851306ee0a5c0fe877d12ed030e20484ef0c7a030c4ef8a0114aa22144978275072e016c17080bd01ba1d5415981ab035a264c2318a7081870f4c23486fb124221d44fe84350ade016c6e38db50af60f8c50440bb8e26108c04b86250c860f5c1ea8665056e1aa4219816f007f00fc02c40978e26189406186610b020f541e980c30c4a199415e846d05f6464452380750d8e00ac00b81a301be134405d82f500b204b404b40df802e0f5401480ad089e3e1a061c075018a272c0b780f1002e3dac06f80c30a9903c603a86c7002e00a4496825e81bf00ac00b81a31ed604b40618e1e81930ebc53840758bba01d4015801707a6190c06280590bb6079c2d785ab1396057443f86a7244e04b40618fe107ea345a062c27b0cf2031205fc17b017e1b7c09640c58c86189420340c3878a274423a89a6817f0f5c4ac40bb802e0dec7b5403f821a00fc19a404f8176284402789aa817702ec4e4833912e502ee1a0836480ff005c1ea8029094e1e8a01fc6fb046900361eb807f00ea003431685ab0bbe14ca006c0bb00ea01fc00685df0bba06a400b80290e36059c0b284b1015a00fa05dc0750bbe02ce02c83d313ad025e6ba83f71ff901d603f800d012a18b41eb85ab0a66160c22f8423041e028c03a82bf05960f441b8809681471b1c955809786da222a03fc097001a00ac00b807f0846025410780a300ea191c15f82cb059e16241e881db06e20db40d24075801a108c107809500b2102405484ef02ce057c257809900e9028e006807f0846083c04a809700b2028c1e989d7016602a4529407f83ce025c02c80a300fe00341eb83d30bbe275c05984a90d421c6c0b288b08167343c1fb8c70812f0164051807f001a025c1fb80b3049d025e02c80a300fe003405983d3012d02ce2ef8423012a083c317845906e60db41a240a988120f5c1ea83d303ce1aa40af84f308e20af416483d0814b21a42db888c81470f5c1e9855d0f5e170417287b10f5a15ac49d4099813229f4152890e8133026447e84df11f1026627184e514a9025e20a90e880ff01641ed805907b2290203ac3d3135101be23f887c809f0a041a38364807f1024061400d8c8a016420581e7007e0e943888167084604dc027818b032a2a5444a8a9d0aca126c00689c905d6040413c83d113da19ac0af816506463bd453c890b11a602ec078830d028e1efc27b811e801b1c440b3813703ce065444a800d08160f5c01583d50c2e1f0c417877f00de19fc6e28dbd0c6607e452691a5064608da037c281001a1c4409b8973072607b469d893e809f00fc388813702ce003402c840b009e16cc4b98895153a2a240ee83dd105e29343bf80651392060c3e2816511a501960068711026e25cc1d2840b081200ac17581010f4a18dc1e881fd0efa0a5c7e3404f807e059c00681e700b2102c015920b0eae0ec40fc860f0c62122c1ad80f90152013c1ee848f08fe11ec4b387c305d2025c1968790809f26cc520895b10fa060c1968800807f00fc0278065067a0cac03789c501be27a2037c059009e00fc032833d06560d0c03a834101920ed41db832303ce046c211870907ae0f4c03f82a11296031433f83ab1f2647d40bf882d01de23944bd88130ede0994037828d112e27042b281b1013206440908378813316d47f581450dd901fe308805903ce046c211864507ae0f541e9809901f21944416917900fe18dc05581490c1a113c15186db017d026632282790cfe028c0cb894e80ff184402c81e70236108c1ea83d3021a03e4054867f23ea047403f83dd098e3ea40db84dd1076296203fc95b02fe262c1328929031e177411d40758c8a0f5c1ea88ab115e19fc6e282790c6e03d2032c04f00b2079c01f811b08461c2403282fd00ea026417180a5118626e403f8f810166) (ReplayFast.packedGroup 6 0x3433a4097801a47b204ac00d0af1024e006882a812300345074085801a104a016c00d0059020625a84b72566052a03fc24b1e8101d616881fc80df1d1c07b40658d060c7a02dc10b18e501661dc826e80a3421c7f48266809f090c0e382030f0d00fe0068084805727cc35d88d8805300348df8cb908b500967288023882e391200fc00d00d2104c3e38ce91cbd005e20f841920c10036006802307ae0f4c01f855d0bba175c03c8553002e01640e082e50242156400f867b044217aa00fc00d0046177401f855d002e0f5c1e985d70aa601640e082e50a6a05ec090855922b606a403a86ef14e22a5454889c1148a0b741a3836e802f00fc2ae83d707a6003401185d70aa6177438c80db01b2014400b856f0ad22a0200bc00d00461c6406d80510bba036403c85d7007e005c01480250ac219ec00f89330646087c1e08966804b003401187130816102438c80db03ce190c00b80290c56101c342802b0bba036401f855d07ae0f4c2eb855300f224dc540859f12d60d741e0401f801a008c389840b08121c6406d81e70c8618ac203868500a2177406c85d7007e15842f1835d06260c544b34017807e003401187190bba036406d8051003e00ac32181e7067a0b5c00b804f080e158432c8025126500ae00680230bba0364389803f0aba0f5c1e985d70aa61db454a4029801a008c38c80db00a2177406c803f0aba0f5c1e985d70aa626f42b089c0802f00fc00680230e32177406c80db00a2007c16b8016803f15743dd85611409005e30e800d00461c6406d803f0aba0f5c1e985d70aa601442ee80d9012e19b4389840b08121a1403c86ef0056005c00f8029009e158433d85e314da281418980930b9a22dc104836312cd013e00680230e32036c01f855d07ae0f4c2eb855300a2177406c809700f229c43dd8a81010214743b84025801a008c38c80db007e15741eb83d30bae154c02885dd01b2025c027835522ba009486290bf2166026429f80c880b3016401f805b0ae21ba4548405b9276159449b4059807e157400680230dde0f4c4928a2d0dd20b9c2b68a29144a118c0fb92bf130e28d42da85cf073601d40d48a31135e19b4907884f062e357c239845280a30144070403f801a008c2ef85dd007d013e204835509dd00fe5438078804b0094244847d1471009652a84771479003601f8065004a0f5c1e9800d014601bc069807f00b6024425080590bae154c04a804f14aa24bc4938a70812b0f4c49f84eb14ca26d454a4091814602ca027c09b014a00fc205840900ca003406d81e70c86016c31484070d0a01fc03780a3004a0f5c1e984a100b2175c2a98091012a013c1af825e812b0f4c4a18a69124e2a62048c05b001a016404d80a5085201fc051806501b6024401580170156068c0278943151a3be41b3404f805601fc00b80910346028c1eb83d3007e0194012800d00b6175c2a9840901b612842778059012a013c4908ef91355013e051802b00fe005c04881a3102e186401f8065004a177403782e105220c8c11d804e814b079c006864300b618a4203866b00de00fc03280db08120f5426b81191166235c4508449011e0b8445f8473017a137c5dd409b814600fc20483d3020e133426b80590152100c1fa8db281270d0c551405b807e0194012840909a601fc03780a301220f5c015801707a617742eb80590aa6073c086809b014a02a404984c7148224a402d8dcb074223dc40b407f80de034c051803f00ca003406d809108120f5c1e9889700fe134c02c810d0136029424b80a9012602e487280af095502e603f8091007e01640e78065001a04341e980a30812134c1eb88970136029405484c70126036c1f18a39015f10241ea83d302ae078467240a9a1d20fdc6e140a5812200fc02c81cf07a6100c1fa874f098e36ca04dc091148a0f74540407f87ae0f4c44b806f014600fc032800d01b602448ae84730942016403f83f5012e026c54a8a0914e2214452e409b80b20fd4037803f00ca02443b6856114da28144288a58812f2a342b08a9880ff00fc0328025001a102406d80a322ba128427785dd00b218a41eb83d3112e024404b8aa5151a2a6453483e321de43b440b859f0132055c4bb84d7031e01fa04bc03f001a079c3218629080e19ac051915d094211cc1eb83d3112e019401286ef012e28245388a5d0722137c369924d0a05025e01f8065004a003420480db0146457425084ef0bae01641e98097013235fc04d90f10b6e263c26f89928137028c032800d01b60fdc1f180af131d025e1e990ed07ee371a037c0a3007e0194012800d01b6024420483d707a6175c02c8553012e01bc261915d110a2264444888d09421584277888107c602a2037c09b012e028c1eb83d3007e019401285d70aa6016400680db0122102411a806f13ae241425281b309de049c05783f51b7202946da40af881213bc1eb83d30aa637346e380a58b6e032404c409b812e028c1eb83d3007e019401285d70aa6016400680db0c86079c04883f70806275c48290f10cb206cc04d84c3039e0c6411a810d024e43a42db84c71489026e0528898812f028c02c8065001a036c20483d30136275c1fb8403012e130c25088851132220427780a989be43b2051c03f00ca177c012409b87a601644eb83d707a600fc03280250bae154c02c800d012e))))) (q (q (q (ReplayFast.packedGroup 6 0xf601e80631bca393c74381f1192604c4699804b220e328c3a187451a2e1e2439887b5008a39c401b8c6700be070406980c90112384c20b8e9d00ee0ccc8d78e6104ce38ea064cd331ce2324c7438e7d07ce48ac71b853d08aa120474b841720da095474e406380c6020e04183ff080634b2041ce6b080a34a2031c5b5035203240318ddf1a36376c0e684171bce17746f5864d0106378c27c86cb04ae17e482a8353031a0552041cc77026204f2031c0630106073401b8c668107091c0988d2d18ca07b40418d210112347c2ee8d390c9a0654698813d8966066c78783f114560612041c247039205ac021851f1a46028c0498d310972347c8c6813f0e8647743ac821707c233846934063848e04c46438c891a5231d488381cd194608043a4874518ce38843ce8731005e022413680630766034c0b48a4b010639ac64485dd1cee06043268a2b04aa096a041c2010262094418a8083049a007c64f8152819306a40988dd7190a349472284171ca203240448e07190a39242ee82710c9a04f412a81968193349401b804b011e3ee470e8c7f00c2147c09c872f01921d6409f83e1147639320cbce4d09f2065a0d4c1a904be346c6ee895d006e376a12fc3831a56073463380371cd106a66eb8e471a4a4b2460987e31c3a1d2c89291c51c8a08f47188417209a394201ec03d035234b474384031cd506a601e81a903e334cc2008e70835300f420283ff1a5100f601e8de51c9e37fc7438d330217012c0d49106807b00f46ef8dd71b9e346c06a8033039a018c39787330eb21f746ed842f082e0f846f3851f1ba631dc2ee824f1bd6374432681f1093e21ac27c8de2807b00f46968df9042a392201ec25f007a37d41308d1c807b097c10a8d29085e00f420b8d3518ca091c2ee824f1a72347c32682531a42042c4358d31032b13e40ca425f84be37c2130c03d066d097e6928e450096404c019842f0e5e1cb420b8759224239441f080730a3e08f4125825f1c3907560ea8dda830f022c73540099fd609a400481870f31097e8268e3084b739dc2da8e6f0d9613e412bcc6114e6067a12ac4b3030a3c3a0f8cdd903e23b846ea87530f1a099a085cd1d1a3e01f469381f10216348c18191d504cd094e0e4851f0aea1f641f0424f80ce12e40c286d4849346fc18e8d50848b0bb42774237882e39420c8c19111cd08d611e904d047d061e3bb8186845312cc67486b8844b492c112416b839205aa110c4b91ad1031674d91490189080e0e38fea83f312fc04240c383f234c205bc173045a164406185b30d6a02da0b5c16b0406329210ac1cd042906ae0d59176842b00cc633420f8d960662105ce5d042e389a0ffc137008e02320fec22f03e907e668e8d271a3e042c91e41f7877206da0fac591003a015c0fe9195079d07c63ca904d01260e9c8ac41ed882e34d20f4c10f1979042e44f8d1f02163472082c0891ac5039608280e483cb053446a41e1849640d20eec2ff06f905e620f8d5a82df0c6c340816e82ef05e40fc41058c8e4422013cc8b045e1644079831103fa009c0bb817904ba1b4416582b9075a041435b8a570b65076e10e82072035075620b8de683a74ad484941cf8482091c71f41c5842a1e0c7cd4195832a46320e1c129229d06de10e8039022a11920dad277198d06ce82681b185e206f20d7c3cb078e0b4a046c3eb037202320bfc29b02fd06b60c891ae83570aec12e4187839214740c341279d6e049a0aec1cd02ba139a0d2c20725a102d63a881a5016906a643d9012834b413c0564013804e004a0d0c447087e02e203dc1cd00f5067e24e86e50cfa02120ccc24700964b020cbd289032b094c274419381d204aa0c8d04d031f0bc47a2416f82de458c0338084831b1bac37282b90bea198a041c0830235007e259801e815f080c4124013802602ba0c0d065030101962068064828f088c0a34075881a01d2014c7ab005103e629580f88317110c4c6418583ce1042057c425015e11c20c1c16509ad060643f85f9033d010625d8286807b00dc020803d1a39019603286830ff50236046802c82ff1114058417580962dea0b7c6830635059e380832b0ba505560aa8bcc82c70ee406e415d98fa1cea0aacbd90dea2f6a0a4cf6f25123b020a3c217041638c20a2c2230432390a071c045052e04bc0719240824f049c6994143847a1d7209ec1e9145504de4b88cd301d2110c3578ef6825b14b4095c2310236009c673406f827e01ba06ec0dd232501660c28058824f049c0e48d20824f3adc7dc4121882a3a4208fc4151c89047620a8d2882370a5c09792428233045465b92db1cc5044e10e82072041044622391b0821b08c45034103a4660406396877481ff1b3c71f40fd818616cc1d386b504ba3d1415d80b6819f163c06740f98b1a05d207ac4151c4103ce2c8822f255103c625c809a81d7106486e40d9888604ac06c40e182661ae206fc72d202503763a482411415036e6d3886b1b35036624380d792c229ec36b40cf897a0212064ce070ce237c2062ce170ce2380a061c591045e281a052c58d0149030607584d2817f090c0b8878f206902f635a8ed080ff014c03f400d801a32fa05dc00d0a2d02e600688c48167003465040af801a033a04fc00d013d02ae006818c8153003465c40a5801a45aa051c00d0871026e0068d988133) (ReplayFast.packedGroup 6 0x4c400f8f8509ae096411f900d083e41842ee886b0d4a390c1248303021e2cb2016c4050b6a052411e823f209a05f200fc131003d00160008473007a061c016800480832c3c739402d882a106c02a400588e600f420a81a3010611cc01e82470b6a39c46448c871a52073463a80f5220e042c1008005005e1d0c3a48df50f121e7413683b3083639cc0168e35040a07cc0ee8e56805b01a40b9859103ea02148cb802d008222b20d1c473007a10547388e2f1cd1020e239808303e1066e20e9100830300c407ac1cd080a319a031c0990d79010e11e817480030004021819b01ea106420e8ff30bb6018a07ac473007a10547108d29191e01562ed8e72808700040cd80430832107486581811b49010e239803d01ea068c02180550856105c6998d350106094c32685dd1a71068e7388d290106328a0cdc001030e065e20e818d8832416a0c3c473023e00f20c0c031080a05120b6c1c70096091c10c8d4c82d71064866414981aa1132026c4151cdd009620d8e72802b012c202913c800300042ed8473098a00540a4818d083211cc262801502fa323c03c401f9f1e10fc00f4001809a11cc2628015000200940b58a5f02da086475b92d682db0dfc01881cb080a106463f900d0272028c3388dbe82d700c468b8405028a05b2012c025002e015410c8c8f18ea435a012c0311a2e061c2028417028a3f6a000c001182a068c9298219048e10640e4816b1b02477405180931b4e12e409f8d62800306040128197083200046d54119883245f2058c87f07e202c2026c473098a005408c804d02f2066c9348c8f00aa176c7ab419b88323c6a026c473098a005408c819b01aa10640d48a5f027a4034034841f20c2028c2c8905d1dda01347c2874120ad06a620c85db030d066e23984c5002a04640a4c41f0bb610646d5411988e6131400a81191a2e052479e8d590432499496b41498292035452f813d202a01a40cd8591014642140268eed20d21d047c6419b81aa04f453141499b26091c10c841f1b9605246cf886b1346371c65b92631ad1052620f8dcb048e045401d88410e6e361c89080690b22028c8928dc71b6e350c1109292823311cc2628015023205240bc8031080a051478b8a5f1826072c7928f3518fe01a42c880a325263cec25c813f1e0905e620c8d4e829305e40188405028a107c79f41459d6e319a08cc473098a005401c8119028a012c20280d508320854809844d122a1cbc396824b0e7244840a4803b1c8621ac4d18dbe82933efc05180931fae12e40a4414588e6131400a81190336077c2da81450266268c65b81a3048e072410c8b1b0b462c720d1c4191b1505160a284191b3505160a2803b08321cfc3ce8d8b048e32ca0cdcd6f048e066c43589a31aee32dc91e8d5c833735c40db83b90bba35f208cc119080a106410a817c823300e40c0841f1b2a091c0e4821902d647741348d8902721e6408c9260807700ec9434197883e372a0c6c419030f107c7fc4181883e35ea0bec41f20c105b620c8fd082a7107c86b413d806a012c0e39166824700dc066c403066d03261ff84051a7d02e60f590471b2d014e0298153224902d625c80848013091c89b91b70b7500060e4821b001200047f540b38bba09c2004c1c9048e086c00440639b4a323c86640558802328a01ec015007a36c42ed8e90803b3e3c0598f0e802b005401e80550bb6007202acddf1a3610046ed401d807a005405a8cdd0bbe079c02a8d2d00c63a34724804b048e3904960853d0d921b2c923914d07d200747424055816a079c2ef8cdd01723ddc200804b1cee39141238e41258214f436486cb248e45341f48e6f003b003c00c801d08ce354404b815702a2397c7c78f0f034e01542868cd1016502e67bb8401009639147108213040502d604e8d2d1cd60fdc73c409d813a0fec2008e68813b34ac1f98d288117091c1258e3080c734b47448e25191e3922012cd95082e362a00ac03d013a00f4045818d004a176c0318123002a48dc0cb8186802b04c4031812319ba177c0f380c9008a0334678896509aa446400684b502fa1aa405c85f1053a005405a81a30afa0fa2066c045026210fc09e80b5209e11ac14a8297059203341e88168827b33741f583e9003215240d040c9994629fc06441238b6a39242ef81c104e1009601e85db0049037e12284f0804b009409180df246d048e01e808b026206340cd843f004a091c2598ce91e1e1374025808f0b6a177c0f3801f04b226146038b310342025c05980990a1e0c8c144924724de4b0409180570ed206bc4018c050df61402045c08b013b176c0ea408b831a027404585b50bbe04f401980d502162454726827102da1b2c27c81a8813b0274045ce6b0bb6022a06fc4b3030102762ed809d021649ea04ec0df03ce177c259804b0b6a37c401980d5202624543968139224235442788073237e119c12581e51c62381c00f8107013a391206fc4b301be042c0c08df681bf012c7238df101ce037a0e0c6cb09f2287c0d4c19f18a5065e41e9136831b176c7bb4181848e014c89b8153a5821d1436487b5251613ba09ecdfd1c0a1b2c02583ed1be1027606a842f00fa02743a69121220e08da064ce4519463882031d25b1d3100f601e80631d1e3a0c2028d2e80c700f46f08e8f1a5e392c0e68c67006e39b202fc64d1819)) (q (ReplayFast.packedGroup 6 0x3d42010c5d1004201e420f805e80e70ff4081405f80be00840398b0f1c8a12cc2ea809b1ce23f2403d8e3480e7008491f802100022a2c0108431083e01cc58740819b76077c29a8bd709ee0282039c05f0baa0084019804b1c8a39c46448c87039a017404a8e0b1c6a01f409f805b0b2a315407d8c7f1cae041c17f83fd0d7237040398e6880431754048841700be000494f8419006e020409080211d3a39fc72880e70201020620180810042066c74e40918baa105c02f8419006e3a7474c84031ca20734924872d224210540d18e908103100c1fb90ee80e7153c29a859680bb019c36a91e3016a026402e405f833a2bd46d5405d8b2612a201dcff522f63dca010c81d00324a742598090802b000420f90c28007000420c8da2800302e4055807300421064001800100763d6486790631ff63424685809d0bb600ac86c8fa7080a00541dd872d205e4484051928921a900ee0018001015601cc010841920c63fec0e38219219e00c402580d5013e0174817872f0e5a1ce489084e700762bc465b8a17213500860558073013a000c00080c5219e08d48318081004204c412c85dd0bb6438423990d9005a101402f408181560274001800108e63d64040909b043a04540ae811c818b1064039c003000239d403980ab009602740018001080200dc078808f1d2638b472981c70776492471f872d014644848de80c481e301cc055809d0bb600dc200804b000600047168e031d3e10bc89e851f1e5d01ce055809d000600047498e750802394c0398e03026200842ee8259039e176c75384731d3e00b402f40738802027402580030002404c3969121191a03fc03940b9883a000c07a40ab800600040c080aa81031aec1188ccb0266254426b85f3010102ae00180011a6d027605c80038ba2000a044cf8906064042030c2090111000e030800300f1020e27c88288007107c001809d0baa01840418e6d1c8a11cc7388d29039a175c73b84fb0c9a2f442fc8c50810717540308e451ce6000c05584b3013638d41208e71010634a2055c09d161e39bc2ea8e691ce2028491787df0fba13e40c3842923c60f9470540839c8a073471a83150329000e0308e7315f201847228d290baa020c73881cd008a000c259809b1c6a0c54044c241032901166948e451ce207347398dbb0a6a077c5e9400380c2391469485d5010639c40e68e6f01e237d46448c8708e602247059289027e1d0c3a4874518fe1d8c3ce8731000602ac41880fb01a6011472b8251065209ba022c131008a292c071829703ae046c23580110342006c92a40f181aa00cc48a8175027e090470580f11c69018620c819d082e175401b840100963a7472881cd00c21cb489084151d22068c74c84b30136464c71e41a3a512323470a80f11c79067620c81ec832b09a43cb879b22421cc47079248830f0fe422b40b580ce02d20c0c4191b59054e20e8f9e829308c41264111883233da015c4b900ce024c0428111005504762ed90d8822f10647ac41058832426a05cc0010172021c75140f580020b0a076c419219d02e620f80ea815710147f3409f8096027a050c5d71ced027e0e3834d1e0d025610492d4810f105c73a406f882a3dc2034c3cf1b2206f2017c0690b224a4a010c591045a01bc0b991970d5a007a002c5db21950006076841d01da008400285b5020a000408e802f00de047c20a91071c6a1d2441180871cae1ac40f08e76810f081463a814880df01142398069045a1e548268173035a0e9c0c7852d01720974473819d059a0aec0dd809f0156021c050881e805f03b408e84f5098a16d4239842d089600bc12c808b182100be076811d00420004082804b098a1e5417f802f0622105408b806f1c1500be000802101da04142da8095005e047c20a80f50293176c738411d81da00140264105823a03b6239803d083200842ed8473007a054c07681050302416a082c5b50042000411a8105006244e43a287b51c6e052407a8d03216e177404490db032a3e8a0a4c5b50042000411a8cdb20ae17740448271032a3e12082c5b50042000411a8c6b1b52362c2ee8e2f1b5e36840ca810481db00842ed80ec8217087427340ed8b6a0084239803d000200140a98235029206040768259021600c407a8d031eaa3bb41278fa2821736046a782070216366c1188133134632dc59341819b4a060486540ed88e601a42c8822d04fa1e548268173232e0e9c0d8825d01f20b3416782bb01da02dc2988667200e4a4c2378aec8293362c82f8f33080a05220a9c473007a00840028da70062417407a85db21a102562c8822d0f2a41340b99197074e06aa010c09508e6106401040b1843e31d204ac079083611cc20f803c8043105401e401f80d2164404a81f9004100160028419003e176c4a48004803f001420e80b1000a007c0a99107006203d43a190cb0e721e2443580a3212e40ac06582271f460bfc0f241538162001400f824709ba16d46d48c6b18d2369471780db0966028c6d082591b02042c6a781251dfa04c40f48111114a4a4a085c21d007204540db806d07721cdc6d789950d5e1b546b140b1800a007c8be803101ea054a00fc0050832079c0008005003e176c0be8004804f4ad40134055821e23fa016d06b016100861168eca80270084009401f883a16d46c5905f20b612cc0168f33024a) (ReplayFast.packedGroup 6 0x107c20c90cd001e05b47f9400f81d204bc08d8193025a052400d850b001e453485a406f8082065a030d107251241f2020c003002a00c400c800b02660104513841f00c201bc35d8ccf0462332c26b843b096e052c0f192b280df3db479f80cd1ead01860018041144e002c03740418006005400c8041147e2fca020c00b0082107c030806f8bb64a62030c031001605140b68d1708063c6a020c00b24d100ee111810f09cd005620c841f0016353c0018dab0bb604dc14740038006106400a85db0032106401c85b50002430401d8ff120b231d410e820721220644813403b8002430466290588073002c0008f4e8033000400380c7000e10740768019000e00e420c8d45006243547d392890e861ce401d909b0196418a01dc18b0d762a3a01cc00b022d006600381808027207400c8012804f02f48c34013a21220742aa80968017107401380130016001c0764027883a002c0c64013883a009a005c4190016176c4a4400b808200e42598ce903ce10640098007000200ec220843b0176096411f800b1e1e060c09981571aa2469403085dd129101860f38ce90bc2461c042899f130225f40b38990801712cc26284d119b2002c38480610946037a005c08f09e613bc0a6815f23120b1465b8b2f165a2ce459a8b6f0016493427e40618e120504176816880773e3c8d4815702c235440ec84b08073106400984c5000e417401390d4802f079c0728a2f22124a7400b81511042144200bca2f253a11840ad89b08027005c20c8013008200ec8f1843b0882223c003806120c6336c82f817d230e344c82b83fd0071005e2ed8017002700ec44784c5004e004a01dc4c5007610640308eed1f0900ee013807280271374020800700c21b5409491e3083e00ec4d186af0d4a1b94082811500de1cdc8908af1027241bc58c801b0c92004c2548d47016901ce0308eed000e338a01dc00701d5009e20f802717c601cc0998061009644d43a488230e861d8c39c82470082268c35d886b196e135c2738419081a080410c85dd140e32ac01d914f0b7a34343658cfa80e7018402591350e861ce4037841f0082001c731807300f610646758ced03b6028c3ca904d19de0e9c0c7825d1dda0aec7ca81c3016d01ee20c8c750bb6425a039c061009644d43a1873900de044420c8c811fbd009e0308027009644d43a18739196e139c10c820708321d8c20f90cd20523e7c7048ff2804f107c0b5807300c2001c047802700f6176c5b2407b809644d43a4879d042a073420181a5205101ce030804b226a1d0c39c806f16c501060208071800209da020c001008229dc03989a300c201c409c8af10e861ce400080a7022a1064273821d20b101ce20f8001247101c6020800114ee023c36a91e320de18bc511404180c20004776810900821064273841f217e430c43580a30311010620f80611dda1cdc890807b00fa01cc0778001008243dc2e8807080830004259804100ba024487e809b207902462e880a3207d0106020907880fb012c000807c8103403c051907680f7018402591211dda000403d807da28e44d480790730146107c83b407b8baa00042ed813a80e7000483a9107000e43ea038c00121f23bb47da4039800e018401c821520ae4b2460987e31fa21d2c11a91388073018401c8d0119fa340c85b8cff20be441c0a28ca30e8a01c43da91cb0a7a03e4070909700df0454085406380024312030c061023210640038d9b1b5a362c12385dd03ee36ba030c06100c608f420c8007064604640478027196e358c03e8c5701b60a3a031c119045e10640038dad064600e40fd904d01e60bfc6b98cb71ac6362c10c806d00fa091c39b8c570ec2036c3dc8da480c310640038dad064604646c0824b1b16081c20e8da51346036c65b92631ac50176103807a80432f7c5f08bd901a21bec5e740078ba2000401080071516430a022c13f0121008620c8417004101062e890768043001c00085d11d1100362e88078800f001c2e8800d1291003e82d87752195003620c8007804203a4006843d000e33741a891090a9e111400784bd03ce1832007c81d001e006c0748461095e152c392912902ae21fc05640078ba2001c020823b0baa077c04e8535008a35845dc4045844a0d62003c0410042003424380e9025e05fc2eb85d50a6a3ddc0038e71008a0ff47344007813a077c6268f71000e2c8c5eb84cd00c62f72020c00d004203a42ea85d10bae01042308351221220742578cc9088a299c43f91a28083175c2e885d500420034243812500ba3ddc0208dc900c205cc01b84171ca23a747528e63039a01cc3ba83b900ea1cd410091d880c33dc492e841b1ca23a9471e8e63038a058a02ec5d70ba2079c2ea8021001a121c074812f02fe0a5c0718f7700de39cc6448e451ce239a40e683fd00c238d42cc81b504561af41e58386801b003402e85d11ce501762ea800d0ba23a6464b8e51192a34d474e8037039a100c63f813f1c2a0174037400d8b36020420b8e571a52391410f800d047638840e385d50a6a077c6dd8bb8801b008420b80810b362be40988cd3088625c414e8cf1001a175c35f40818b36008420b8d291cde391404f8e21038e175404c80811cd9027e010841701d2243457c409d824e3ee204cc0e919a6110c4ba8ef6812b3a3c32f8e268123100c63f405f883a))) (q (q (ReplayFast.packedGroup 6 0x176c04a8e6c802f002c003801502f6001400180171d26082c6408d2e802f176c015801502f603640058007000602740ef80191cca34dc7018e17042e016c74d80a3039e005a00cc02b0016001c00a817b0006091c01b91070e861d143c487b502e200e47308e3318ea006410081b900ea00ba01cc00b048e00dc00a817b03be000c04e802b01b2001c10b8c75002e37fc70980a300b63a5a01bc01502f6077c001809d0056036400580071a4e085c00b80a3018500ae00a817b01b2002c0038003111e1b548f186b50d5e0a9c21d85db013a077c01580371a4e34cc6948d1d042e147c1418bb70b622f0a01bc01502f6000c09e8ca3220e034c3a289190f6a461c68980191ce20fdc73e402b8006399469b8e031cea3a9c74f82170506100c02c400b8bb6000c01b8e4d002a349401a804b000e394c0028e4b03ce3214727803901c2333c4d186090bee180c722802b0852381c28f84031c6204fc1f0822f0286002a01cc003002a05ec0ef809d006e393469280051c96001c72980d91c8637c4141805b1c0e1b543578941054e09c43658bc4802f096400b40378006001472580071ca600540bd85db10d6028c04e81df1c86022c12c8147002f08cc5da4015802e0052012c1350471005e00180251ca200940018e73000e3a8c00b8ea50bbe3a740918d34802f000c01280071d46091c0008e89000a3a447398c971a6a00cc74c84b3002e39fc1fb80528067000c003820f1d450096002800300020094008c03d002100960028003000e00947498e6d0bb6392c74781231a5d00960198025000e000c6328c631a4a091c2ee85db1a7200dc6958013049e04dc06180e10c1217dc2958a9e806f000c6998d290a7e0ac401b87e1004e208c05185bf1a6100de29f83f500fd00ce0128007000634da012c0070006009472985db0006001c0128e751d3e100c01b81cd00661644116804322e100ce00380031d3e07340e78174804b001c001802500ee00c401c85db1922324c2ee8033046204340a580c08073001c001802500ee00c435786bb0bb600ce02580031c9e38ec7508e610772081406e40318b2208b48b8879502e603f2012c007004a164411691710f2a09f41d381b3031e097407c82cf057602dc2989007012500962ae8003004a009c71840258006009401581231cde177400f402b8496012c0018e4d25a602ca012c55d000e004c0128c75024608343624025800639147238403197500560018e2b000638740018d210bb6000c0038e2d1a2e048c710400588360012007ce750a7e39c2002c00500061f9a002c007000600540268005001d0056001811f0bba009400a4027800638d469181231c75009620a801f800639dc1078d288037000c73b80031a72048c2604019800631d41848e59042e388a00ac003058500460038e8a801f000c00082d880173c8c0bb860c800b105400180051bea00940018d290066001c73a85db1ce2391463a895d220e08047348749103a442441181f50a7a22f471a40058006001c73a8e4501d210f40038003000a34a488387450f6a106c73985db1ce231d418482011cd207d440e4005800638d40928c87191234a470591070e861e2413381711cae3884012812f052e004409580cf2565000e20e801b001e106400a800b00322fcc00185db000a121c81490cb040e31d200dc419002a002c001841d090e416a007c41917e6000c05187d5000600142da8bf30016003c0518419003205b43fa400b8832002c0018bf300323ccc2ed8f5500ba01540518f288033002c0bc8419051e00542438002802b01c45f98003000a002c00084b3014633a400a8d5318de361468c802b049636746b281e904220c0c4ca81ef0e6e1e343a480011b1e383c0364015800612cc6748bf30146166c0058001006200643a18739002a3cac0408ccd1a3200ac80e80cb1ef9005600c87430f12000c5f980a3000a000400a8d19007e10647ce909104ce416200cc00317e6166c0028001228e441c0404005800e107c20c80050016000c20c841d1eb210f46858d0921ba433c22184b3149e009c8d490e103a2021200ac4190071003e0c8801e800b001c0314003800a003c001800b083a10647c28f331a8a416a002c0190006005400784190076010400d8d45220e1d0c39c8031083a00140368219040e08747f981d32051001620e80190006005400784190076010400d8d4500d631d4002401b8032000c00a800f0036106401d8041220e1d2441187430e72091c00580550972268c7a1821d09ce041c39590351eb50156005805e8083002c7848153147e3e5410e8c750bb63e8a01dc41f1f4a107c01d841f00163d5a01dcd45258d006e20c8003001e00ec20e801a8077002c7a9401b9f423514864400f802a00c400c800f003633bc01d91072246032a01dd2670037003c00a803125121d0c39c841f0832006c73180cb20c1006e00c8003002a003c20c92890e861d8c39c8031083a04fc077800b003600ec06580411e86015410081db0b221e54509806514b5015601880cb00f5010600a92890e861ce4018800b0006003c09f87630832107400d803b019603bc06b8f428077390c087803b00aa03dc17f8fd10f2a403200dc0ef0062424c08780cb007603dc0448df31fa9003e20e800b00823ef400c80150062107402080610e8a1cc400185b500de) (ReplayFast.packedGroup 5 0xc6032804300be01140e6800f006e100c184853f041a1f8401c872123d600c200cc35307e246a2007c037001e018c021400f80ba00ec20a8059001e072428f8019008e0fd42e880450a7e02bc01c85730146206c01785dd0f66018200cc03700d600dc02e85d1001e00dc03180430a3e01040e58403098a011401e803b03be013c20b892317a600e401985ad003207d40ff406b882a0162032c03700c7105c2ed803280c316e4365803e80bf00dc20b85d10065017620b803280030004064405b80023af202cc0011bc1015e0008eb080ab000476f405380023ad2026c0011d75012e0008eb280930004763404780023772022c0011bd1010e0008de48083000468d403f800237aa01dc0011bad00e60008dd4806f00046ed403580023aaa019c0011bcd00be0008de28057000476a402780023bfa011c0011db500860008edc803f000476c401d80023bc200dc0011ddd005e0008d3e802b0004767401180023baa007c0011ba5002e0008ee6800f1064003400980023ba2003c0011dc900160008ee2800700046f084191dcd00060028001082e000c0048e6f0966004400b8001000e39d46438c890b36053c6948e41191e066429e8e210d9244246a884ef1cd2054400781a70bbe39dc0ab81bf1f1e007411484a10a521622004c007000600240058e748013000c00a80010012008a00bc0010006008a004c017003e000c0048d330036390200fc0010b36000c91b40178bbe005a00dc001000e000c20b800e802f000420b801e802b000400a85df082e005a00cc1e719ba12e409484271ec2344a00bc007000639d400f8e44802b00040038003010e000c00a800b1c8900560008003002a14f47208f74802b091c00080070b36004400285e103ce33748a683e9248e012402b92c107921b2400a84170002000c7388d290162395a00ad2750d663c02002c0010b3600140018e1a8017105c000c0010006002c7448017000a3a4464a80151cfe00640728e988033002c00180170bbe3a9472880331a690056001800b1ca234d4001800b000e3a8c00a8ca307ee39ca00bc0030016001c7518e9d1ca234d40918e728023001400180010021002e0028003000200442ed80170032268c4358007002a05ec001809d001634dc74f8e171d3639d401a80448017005c00c81330d76135c207801502f628fc02389a310d6002c0038003004234cc6988d2919ae34ac2ee808d003607f405f80268043002c123801502f6077c001809d002e006409986bb09ae103c667886b000e441c3a485dd0f3a006c0cf826d00420ecc38081548033002c003801502f600140018e931a5e012c88387450e62)) (q (ReplayFast.packedGroup 4 0x7942598ce901520094013802b00aa044c0268303021e008c0b28a0316ad0086014816f0752354200cc86b0b6a096400c80cf007a00840148249029a354201ec86b006100860f285b504b2008402d82710606043c121803d008a2cb2010c21103ca12cc2da8259003202140108303021e008c0b284d70b522ca2011c4b319d2008c5f58be90e0206145f640238966169404240218832014a00cc04310d612cc033804700320844011804f0096090c1dc8021128a26041c484d31e1e267c3d2833112f1013e1088303194e25344ee804f00a305944e7404f8e020e244f540238fa21eac6a8402184860ee44be865d1301006672180230486176c00c80210c9a266a023c06700b6174c138810f048600f445280458262015a021c5b510d612cc67481e7090e02f42ed8043004a011402d80570ba600f41384045837e074443b91570841009605e81e70966021401280a4808712cc674806702523952020c003001e107c0518be2807f1064007403d86060454028403b8832010201cc419003900de20f800e8067107400740318832007a017c591037201a48a640138bb60042007c03700d600dc02e8041001e131402f8045007a00dc0328043080600ec2ee803f0062011c009802f0d9600cc01c8259048626140cf8c0e806706cc11681f52299) (q (ReplayFast.packedGroup 3 0x5c0088035001e009400a801b13ca001400e8207043a0124010801e803b0054008801b13ca001400e84e6804b32dc08a89a3003d00760088015039a1cfc3ce826f04d208fc01085dd003e0ee400e400b801e106420e800a804700dc01f8078804308bc0fe802e8013106400440178076005a00cc033001e2fcc2ee8003001e010420f8be300321064024401990d600840f28019004a00a405480cf004e00ac02a8113009a1b9c18183a5004500a64358031003221ac01081e50ba2009c015804d0772329c1818050804b0064435802103ca354401285d100aa009c015804d0772329c1818159139d009600c886b0042) (ReplayFast.packedGroup 2 0x1004600fc00940018016003c0018007000a04c400c8023000200242ee855d001e000c002802d010600e2004c009001d000e0198037001e000c2ed8be2800700340018005001e334c098844310fe3cdc5f1400d8006001407485e4800b00cc001803f006e01e42ed803f006e003401f803700f2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33297 : (runProg 6 (evenMask 217) (s33297,get4 s33297 0) p33297).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H4_R1.H2 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z947 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1371 := (m.upC 26 0 [30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [30, 10] (by decide))
  have Z1374 := (m.upC 26 0 [18, 10] (by decide))
  have Z1376 := (m.upC 26 0 [10, 58] (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [27, 24] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
  have Z1382 := (m.upC 26 1 [27, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 30] (by decide))
  have Z1384 := (m.upC 26 1 [24, 18] (by decide))
  have Z1385 := (m.upC 26 1 [24, 10] (by decide))
  have Z1387 := (m.upC 26 1 [30, 18] (by decide))
  have Z1388 := (m.upC 26 1 [30, 10] (by decide))
  have Z1389 := (m.upC 26 1 [30, 58] (by decide))
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
  have Z1391 := (m.upC 26 1 [18, 58] (by decide))
  have Z1392 := (m.upC 26 1 [10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 4] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1902 := (m.upC 36 1 [44, 4] (by decide))
  have Z1903 := (m.upC 36 1 [52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z4050 := (m.poolC true [11, 13] [4] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [4] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [4] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [4] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [4] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [4] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [4] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [4] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 41] [4] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 42] [4] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 49] [4] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 50] [4] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [4] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [4] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [4] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [4] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 42] [4] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 49] [4] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 50] [4] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [4] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [4] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [4] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [4] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [4] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 28] [4] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [4] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 41] [4] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 42] [4] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 49] [4] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 50] [4] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [4] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [4] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [4] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 28] [4] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [4] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [4] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 41] [4] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 42] [4] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 47] [4] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 49] [4] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 50] [4] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [4] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [4] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [4] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [4] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [4] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 28] [4] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [4] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 41] [4] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 42] [4] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 49] [4] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 50] [4] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [4] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [4] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [4] 1 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 28] [4] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [4] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 35] [4] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 41] [4] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 42] [4] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 47] [4] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 49] [4] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 50] [4] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [4] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [4] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [4] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 28] [4] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [4] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [4] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 41] [4] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 42] [4] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 47] [4] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 50] [4] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [4] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [4] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [4] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [28, 35] [4] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 41] [4] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 42] [4] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 49] [4] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 50] [4] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 62] [4] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [4] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 41] [4] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 42] [4] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 49] [4] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 50] [4] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 41] [4] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 42] [4] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 47] [4] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 49] [4] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 50] [4] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [4] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [4] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [41, 42] [4] 1 0 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [41, 47] [4] 1 0 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [41, 49] [4] 1 0 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [41, 50] [4] 1 0 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [41, 59] [4] 1 0 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [41, 62] [4] 1 0 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [42, 47] [4] 1 0 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [42, 49] [4] 1 0 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [42, 50] [4] 1 0 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [42, 59] [4] 1 0 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [42, 61] [4] 1 0 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [42, 62] [4] 1 0 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [4] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [4] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [4] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [4] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [4] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [4] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [4] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [4] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [4] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 50, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 49, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5963 := (m.poolC false [3, 9] [58] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 34] [24] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [24] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [58] 0 1 (by decide))
  have Z6053 := (m.poolC false [5, 23] [24] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [58] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6073 := (m.poolC false [5, 43] [24] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 43] [58] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [58] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [24] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6167 := (m.poolC false [6, 63] [58] 0 0 (by decide))
  have Z6171 := (m.poolC false [9, 12] [58] 0 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [24] 1 0 (by decide))
  have Z6187 := (m.poolC false [9, 23] [58] 0 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [58] 0 1 (by decide))
  have Z6219 := (m.poolC false [9, 51] [58] 0 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 33] [58] 0 1 (by decide))
  have Z6267 := (m.poolC false [12, 43] [58] 0 0 (by decide))
  have Z6276 := (m.poolC false [12, 46] [58] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6375 := (m.poolC false [17, 43] [58] 0 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [24] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 33] [24] 1 0 (by decide))
  have Z6421 := (m.poolC false [20, 43] [24] 0 0 (by decide))
  have Z6422 := (m.poolC false [20, 43] [24] 1 0 (by decide))
  have Z6423 := (m.poolC false [20, 43] [58] 0 0 (by decide))
  have Z6432 := (m.poolC false [20, 46] [58] 0 1 (by decide))
  have Z6434 := (m.poolC false [20, 51] [24] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 53] [24] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 54] [24] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 45] [24] 0 0 (by decide))
  have Z6471 := (m.poolC false [23, 45] [58] 0 0 (by decide))
  have Z6478 := (m.poolC false [23, 51] [24] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [24] 0 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [58] 0 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6507 := (m.poolC false [29, 43] [58] 0 0 (by decide))
  have Z6516 := (m.poolC false [29, 46] [58] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [24] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 43] [58] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [58] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6553 := (m.poolC false [33, 51] [24] 0 0 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 51] [58] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6635 := (m.poolC false [43, 46] [58] 0 0 (by decide))
  have Z6647 := (m.poolC false [43, 54] [58] 0 0 (by decide))
  have Z6651 := (m.poolC false [43, 63] [58] 0 0 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 20, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 20, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 20, 45] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 20, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 43, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 46] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 43, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 45, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 43, 54] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 46, 53] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  intro h8 h38 h70 h72 h80 h98 h104 h120
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u71 := (R u104 (R u80 (R u72 Z388 72) 80) 104)
  have u68 := (R u104 (R u80 (R u72 Z397 72) 80) 104)
  have u88 := (R u104 (R u80 (R u72 Z399 72) 80) 104)
  have u16 := (R u80 Z777 80)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u39 := (R u38 (R u37 Z1873 37) 38)
  have u33 := (R u38 (R u37 Z1874 37) 38)
  have u45 := (R u38 (R u37 Z1875 37) 38)
  have u53 := (R u38 (R u37 Z1876 37) 38)
  have u5 := (R u38 (R u37 Z1877 37) 38)
  have u102 := (R u38 Z1905 38)
  have u40 := (R u104 Z2011 104)
  have u103 := (R u120 (R u104 (R u72 Z2047 72) 104) 120)
  have u100 := (R u120 (R u104 (R u72 Z2056 72) 104) 120)
  have u112 := (R u120 (R u104 (R u72 Z2057 72) 104) 120)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s33297 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3758,Z7547,(R u1 Z3 1)⟩,⟨Z1095,(R Z4528 u112 112),Z1095,Z1095⟩,⟨Z1833,Z5526,Z1833,Z1833⟩,⟨(R u121 Z2938 121),(R Z6914 u70 70),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u1 Z424 1),Z4092,(R Z7676 u88 88),(R u1 Z424 1)⟩,⟨Z1307,Z4676,Z1307,Z1307⟩,⟨Z2230,(R (R Z6054 u70 70) u88 88),Z2230,Z2230⟩,⟨(R u121 Z3149 121),(R Z7008 u70 70),(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨Z668,Z4232,Z7837,Z668⟩,⟨Z1450,(R Z5039 u112 112),Z1450,Z1450⟩,⟨(R (R Z2459 u16 16) u40 40),(R Z6555 u98 98),(R (R Z2459 u16 16) u40 40),(R (R Z2459 u16 16) u40 40)⟩,⟨Z3280,Z7174,Z3280,Z3280⟩⟩,⟨⟨Z898,Z4378,Z898,Z898⟩,⟨Z1549,Z5227,Z1549,Z1549⟩,⟨(R u120 Z2684 120),(R (R Z6808 u68 68) u98 98),(R u120 Z2684 120),(R u120 Z2684 120)⟩,⟨Z3512,Z7331,Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3823,Z7586,(R u65 Z28 65)⟩,⟨Z1111,(R (R Z4564 u100 100) u112 112),Z1111,Z1111⟩,⟨(R u57 Z2067 57),(R Z5591 u112 112),(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u57 Z2955 57),(R (R Z6949 u70 70) u98 98),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z495,Z4130,Z7704,Z495⟩,⟨Z1355,Z4728,Z1355,Z1355⟩,⟨Z2252,(R (R Z6130 u71 71) u98 98),Z2252,Z2252⟩,⟨Z3187,(R Z7033 u70 70),Z3187,Z3187⟩⟩,⟨⟨(R Z695 u16 16),Z4272,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1499,Z5076,Z1499,Z1499⟩,⟨Z2560,(R (R Z6717 u68 68) u70 70),Z2560,Z2560⟩,⟨Z3326,Z7210,Z3326,Z3326⟩⟩,⟨⟨Z932,Z4416,Z932,Z932⟩,⟨(R u91 Z1584 91),(R (R Z5270 u100 100) u112 112),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u38 Z2772 38),(R (R Z6839 u68 68) u98 98),(R u38 Z2772 38),(R u38 Z2772 38)⟩,⟨Z3563,(R Z7357 u98 98),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3874,Z7617,(R u1 Z44 1)⟩,⟨Z1151,Z4600,Z1151,Z1151⟩,⟨Z2155,(R Z5690 u112 112),Z2155,Z2155⟩,⟨(R u57 (R u27 Z3015 27) 57),(R Z6970 u70 70),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨(R u27 Z529 27),(R Z4162 u112 112),(R Z7750 u98 98),(R u27 Z529 27)⟩,⟨(R u91 Z1383 91),(R Z4927 u100 100),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u101 Z2320 101),(R Z6362 u98 98),(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨Z3207,(R (R Z7083 u71 71) u88 88),Z3207,Z3207⟩⟩,⟨⟨(R Z745 u16 16),Z4310,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨Z1515,(R Z5120 u112 112),Z1515,Z1515⟩,⟨Z2616,(R (R Z6739 u68 68) u71 71),Z2616,Z2616⟩,⟨Z3382,(R Z7236 u88 88),Z3382,Z3382⟩⟩,⟨⟨Z989,Z4452,Z989,Z989⟩,⟨(R Z1630 u16 16),Z5340,(R Z1630 u16 16),(R Z1630 u16 16)⟩,⟨(R u120 Z2834 120),(R Z6868 u68 68),(R u120 Z2834 120),(R u120 Z2834 120)⟩,⟨Z3598,Z7490,Z3598,Z3598⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z4060,(R (R Z7649 u88 88) u98 98),(R Z164 u8 8)⟩,⟨Z1202,Z4640,Z1202,Z1202⟩,⟨Z2201,(R Z5851 u112 112),Z2201,Z2201⟩,⟨Z3099,(R Z6988 u70 70),Z3099,Z3099⟩⟩,⟨⟨(R Z591 u16 16),Z4200,(R Z7768 u98 98),(R Z591 u16 16)⟩,⟨(R u27 Z1400 27),Z4996,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2389,(R Z6478 u88 88),Z2389,Z2389⟩,⟨Z3251,(R Z7127 u71 71),Z3251,Z3251⟩⟩,⟨⟨(R u80 (R u72 Z814 72) 80),(R Z4342 u112 112),(R u80 (R u72 Z814 72) 80),(R u80 (R u72 Z814 72) 80)⟩,⟨Z1533,(R Z5154 u100 100),Z1533,Z1533⟩,⟨Z2650,(R Z6768 u68 68),Z2650,Z2650⟩,⟨Z3441,Z7273,Z3441,Z3441⟩⟩,⟨⟨(R (R Z1040 u68 68) u88 88),Z4490,(R (R Z1040 u68 68) u88 88),(R (R Z1040 u68 68) u88 88)⟩,⟨(R Z1736 u33 33),Z5417,(R Z1736 u33 33),(R Z1736 u33 33)⟩,⟨(R u120 (R Z2907 u88 88) 120),(R (R Z6895 u70 70) u71 71),(R u120 (R Z2907 u88 88) 120),(R u120 (R Z2907 u88 88) 120)⟩,⟨Z3649,Z7513,Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3763,Z7554,(R u1 Z10 1)⟩,⟨Z1099,Z4536,Z1099,Z1099⟩,⟨(R u101 Z1898 101),(R Z5545 u100 100),(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R u121 Z2942 121),(R Z6921 u70 70),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u65 Z443 65),Z4100,(R Z7684 u88 88),(R u65 Z443 65)⟩,⟨Z1329,Z4688,Z1329,Z1329⟩,⟨Z2234,(R (R Z6064 u70 70) u98 98),Z2234,Z2234⟩,⟨Z3170,(R Z7019 u70 70),Z3170,Z3170⟩⟩,⟨⟨Z676,Z4246,Z676,Z676⟩,⟨Z1468,Z5059,Z1468,Z1468⟩,⟨(R u57 Z2490 57),(R Z6562 u98 98),(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨(R u120 Z3292 120),(R Z7178 u98 98),(R u120 Z3292 120),(R u120 Z3292 120)⟩⟩,⟨⟨Z908,Z4386,Z908,Z908⟩,⟨Z1553,Z5239,Z1553,Z1553⟩,⟨(R Z2697 u100 100),(R Z6815 u68 68),(R Z2697 u100 100),(R Z2697 u100 100)⟩,⟨Z3519,(R Z7337 u88 88),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3835,(R Z7591 u98 98),(R u65 Z32 65)⟩,⟨Z1115,(R Z4572 u100 100),Z1115,Z1115⟩,⟨Z2117,Z5596,Z2117,Z2117⟩,⟨(R u121 Z2975 121),(R Z6955 u70 70),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z501,Z4138,Z7715,Z501⟩,⟨(R u27 Z1363 27),Z4905,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R (R Z2270 u100 100) u112 112),Z6171,(R (R Z2270 u100 100) u112 112),(R (R Z2270 u100 100) u112 112)⟩,⟨Z3194,(R Z7037 u71 71),Z3194,Z3194⟩⟩,⟨⟨(R u80 Z701 80),Z4280,(R u80 Z701 80),(R u80 Z701 80)⟩,⟨Z1503,Z5090,Z1503,Z1503⟩,⟨Z2571,(R (R (R Z6721 u68 68) u70 70) u98 98),Z2571,Z2571⟩,⟨Z3339,(R Z7217 u98 98),Z3339,Z3339⟩⟩,⟨⟨Z936,Z4426,Z936,Z936⟩,⟨(R u91 Z1591 91),Z5289,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2788,(R (R Z6844 u68 68) u98 98),Z2788,Z2788⟩,⟨Z3569,(R Z7361 u98 98),Z3569,Z3569⟩⟩⟩,⟨⟨⟨Z88,Z3880,(R (R Z7633 u88 88) u98 98),Z88⟩,⟨Z1160,Z4612,Z1160,Z1160⟩,⟨(R Z2164 u98 98),Z5700,(R Z2164 u98 98),(R Z2164 u98 98)⟩,⟨(R u121 (R u91 Z3041 91) 121),(R (R Z6975 u70 70) u88 88),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R u91 Z548 91),Z4170,(R Z7754 u98 98),(R u91 Z548 91)⟩,⟨(R u91 Z1388 91),Z4934,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2342,(R Z6410 u98 98),Z2342,Z2342⟩,⟨Z3211,(R Z7100 u71 71),Z3211,Z3211⟩⟩,⟨⟨(R u80 Z751 80),Z4318,(R u80 Z751 80),(R u80 Z751 80)⟩,⟨Z1519,(R Z5128 u100 100),Z1519,Z1519⟩,⟨Z2623,(R Z6750 u68 68),Z2623,Z2623⟩,⟨Z3388,Z7244,Z3388,Z3388⟩⟩,⟨⟨Z1002,Z4464,Z1002,Z1002⟩,⟨(R u80 Z1642 80),Z5358,(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨Z2850,(R Z6877 u68 68),Z2850,Z2850⟩,⟨Z3614,Z7498,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u101 (R u65 Z239 65) 101),Z4068,(R Z7656 u88 88),(R u101 (R u65 Z239 65) 101)⟩,⟨(R (R Z1224 u8 8) u56 56),Z4648,(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨Z2217,(R (R Z5990 u68 68) u98 98),Z2217,Z2217⟩,⟨Z3103,(R (R Z6992 u70 70) u98 98),Z3103,Z3103⟩⟩,⟨⟨(R u80 Z604 80),Z4208,Z7783,(R u80 Z604 80)⟩,⟨(R u27 Z1404 27),(R Z5013 u100 100),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R (R Z2406 u39 39) u45 45),(R Z6491 u88 88),(R (R Z2406 u39 39) u45 45),(R (R Z2406 u39 39) u45 45)⟩,⟨Z3260,(R (R Z7132 u71 71) u98 98),Z3260,Z3260⟩⟩,⟨⟨(R (R u80 Z826 80) u112 112),Z4350,(R (R u80 Z826 80) u112 112),(R (R u80 Z826 80) u112 112)⟩,⟨Z1537,Z5170,Z1537,Z1537⟩,⟨Z2657,(R Z6775 u68 68),Z2657,Z2657⟩,⟨Z3452,Z7280,Z3452,Z3452⟩⟩,⟨⟨Z1053,Z4504,Z1053,Z1053⟩,⟨(R (R Z1812 u100 100) u103 103),Z5443,(R (R Z1812 u100 100) u103 103),(R (R Z1812 u100 100) u103 103)⟩,⟨(R u57 Z2918 57),(R (R Z6899 u70 70) u71 71),(R u57 Z2918 57),(R u57 Z2918 57)⟩,⟨Z3712,Z7518,Z3712,Z3712⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3783,(R Z7572 u88 88),(R u65 Z20 65)⟩,⟨Z1103,Z4548,Z1103,Z1103⟩,⟨(R u101 Z1903 101),(R Z5552 u112 112),(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨(R u57 Z2947 57),(R Z6926 u70 70),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z471,Z4112,(R Z7690 u98 98),Z471⟩,⟨Z1344,Z4700,Z1344,Z1344⟩,⟨Z2238,(R Z6086 u70 70),Z2238,Z2238⟩,⟨Z3178,(R Z7024 u70 70),Z3178,Z3178⟩⟩,⟨⟨Z680,Z4254,Z680,Z680⟩,⟨Z1481,(R Z5063 u100 100),Z1481,Z1481⟩,⟨(R u121 Z2529 121),Z6635,(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨(R u120 Z3299 120),Z7184,(R u120 Z3299 120),(R u120 Z3299 120)⟩⟩,⟨⟨Z921,(R Z4394 u112 112),Z921,Z921⟩,⟨(R u27 Z1560 27),Z5245,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u101 Z2736 101),(R (R Z6823 u68 68) u88 88),(R u101 Z2736 101),(R u101 Z2736 101)⟩,⟨Z3536,(R Z7341 u88 88),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3860,(R Z7596 u98 98),(R u1 Z36 1)⟩,⟨Z1139,(R Z4584 u100 100),Z1139,Z1139⟩,⟨Z2135,Z5650,Z2135,Z2135⟩,⟨(R u121 Z2979 121),(R (R Z6959 u70 70) u88 88),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z508,Z4146,Z7726,Z508⟩,⟨(R u27 Z1374 27),(R Z4911 u100 100),(R u27 Z1374 27),(R u27 Z1374 27)⟩,⟨(R (R Z2275 u100 100) u112 112),Z6219,(R (R Z2275 u100 100) u112 112),(R (R Z2275 u100 100) u112 112)⟩,⟨Z3199,(R Z7052 u71 71),Z3199,Z3199⟩⟩,⟨⟨(R u80 Z710 80),Z4290,(R u80 Z710 80),(R u80 Z710 80)⟩,⟨Z1507,(R Z5105 u100 100),Z1507,Z1507⟩,⟨Z2585,(R (R Z6726 u68 68) u70 70),Z2585,Z2585⟩,⟨Z3353,(R Z7227 u88 88),Z3353,Z3353⟩⟩,⟨⟨(R u27 Z954 27),Z4434,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u91 Z1598 91),(R Z5295 u112 112),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2797,(R Z6849 u68 68),Z2797,Z2797⟩,⟨Z3575,Z7379,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3885,(R Z7640 u88 88),(R u1 Z100 1)⟩,⟨Z1187,Z4620,Z1187,Z1187⟩,⟨(R Z2168 u98 98),(R (R Z5771 u100 100) u112 112),(R Z2168 u98 98),(R Z2168 u98 98)⟩,⟨Z3074,(R (R Z6979 u70 70) u88 88),Z3074,Z3074⟩⟩,⟨⟨Z560,Z4182,(R Z7759 u98 98),Z560⟩,⟨(R u91 Z1392 91),Z4979,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2374,Z6432,Z2374,Z2374⟩,⟨Z3233,(R (R Z7111 u71 71) u88 88),Z3233,Z3233⟩⟩,⟨⟨(R u80 Z760 80),Z4326,(R u80 Z760 80),(R u80 Z760 80)⟩,⟨Z1525,Z5133,Z1525,Z1525⟩,⟨Z2639,(R Z6755 u68 68),Z2639,Z2639⟩,⟨Z3417,(R Z7251 u98 98),Z3417,Z3417⟩⟩,⟨⟨Z1012,Z4472,Z1012,Z1012⟩,⟨(R Z1654 u88 88),(R (R Z5375 u100 100) u112 112),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u120 (R u104 Z2888 104) 120),(R (R Z6885 u70 70) u71 71),(R u120 (R u104 Z2888 104) 120),(R u120 (R u104 Z2888 104) 120)⟩,⟨Z3619,(R (R Z7502 u88 88) u98 98),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R (R (R Z322 u5 5) u8 8) u39 39),Z4076,(R Z7667 u88 88),(R (R (R Z322 u5 5) u8 8) u39 39)⟩,⟨Z1254,(R Z4656 u112 112),Z1254,Z1254⟩,⟨Z2222,(R Z6016 u68 68),Z2222,Z2222⟩,⟨(R u57 Z3118 57),(R (R Z6997 u70 70) u98 98),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z621,(R Z4216 u100 100),Z7792,Z621⟩,⟨(R u91 Z1424 91),Z5021,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R (R Z2430 u103 103) u112 112),Z6516,(R (R Z2430 u103 103) u112 112),(R (R Z2430 u103 103) u112 112)⟩,⟨Z3265,(R (R Z7136 u71 71) u98 98),Z3265,Z3265⟩⟩,⟨⟨(R u65 Z859 65),Z4362,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1541,(R Z5176 u112 112),Z1541,Z1541⟩,⟨Z2667,(R Z6795 u68 68),Z2667,Z2667⟩,⟨Z3462,Z7309,Z3462,Z3462⟩⟩,⟨⟨(R (R Z1067 u5 5) u53 53),Z4512,(R (R Z1067 u5 5) u53 53),(R (R Z1067 u5 5) u53 53)⟩,⟨(R Z1817 u103 103),Z5462,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u57 Z2929 57),(R (R Z6905 u70 70) u88 88),(R u57 Z2929 57),(R u57 Z2929 57)⟩,⟨Z3719,(R Z7524 u98 98),Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3792,(R Z7577 u88 88),(R u65 Z24 65)⟩,⟨Z1107,(R Z4556 u100 100),Z1107,Z1107⟩,⟨(R u38 (R u37 Z1912 37) 38),Z5574,(R u38 (R u37 Z1912 37) 38),(R u38 (R u37 Z1912 37) 38)⟩,⟨(R u57 Z2951 57),(R Z6931 u70 70),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z478,Z4120,(R Z7694 u98 98),Z478⟩,⟨Z1351,Z4708,Z1351,Z1351⟩,⟨Z2242,(R Z6094 u70 70),Z2242,Z2242⟩,⟨Z3182,(R Z7028 u70 70),Z3182,Z3182⟩⟩,⟨⟨Z690,Z4262,Z690,Z690⟩,⟨Z1494,Z5072,Z1494,Z1494⟩,⟨Z2551,Z6704,Z2551,Z2551⟩,⟨(R u120 Z3308 120),Z7204,(R u120 Z3308 120),(R u120 Z3308 120)⟩⟩,⟨⟨Z928,Z4402,Z928,Z928⟩,⟨(R u27 Z1570 27),Z5252,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R u101 Z2746 101),(R (R Z6828 u68 68) u88 88),(R u101 Z2746 101),(R u101 Z2746 101)⟩,⟨Z3546,Z7348,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3864,Z7613,(R u1 Z40 1)⟩,⟨(R Z1146 u70 70),Z4592,(R Z1146 u70 70),(R Z1146 u70 70)⟩,⟨Z2143,Z5674,Z2143,Z2143⟩,⟨Z2998,(R Z6965 u70 70),Z2998,Z2998⟩⟩,⟨⟨Z512,Z4154,(R Z7738 u98 98),Z512⟩,⟨(R u91 Z1379 91),Z4919,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u101 Z2311 101),Z6267,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨Z3203,(R Z7062 u71 71),Z3203,Z3203⟩⟩,⟨⟨Z724,Z4302,Z724,Z724⟩,⟨Z1511,Z5114,Z1511,Z1511⟩,⟨(R Z2592 u98 98),(R (R Z6730 u68 68) u70 70),(R Z2592 u98 98),(R Z2592 u98 98)⟩,⟨Z3373,(R Z7232 u88 88),Z3373,Z3373⟩⟩,⟨⟨(R u91 Z977 91),(R Z4444 u112 112),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1621,Z5321,Z1621,Z1621⟩,⟨(R (R (R Z2827 u39 39) u53 53) u56 56),(R Z6854 u68 68),(R (R (R Z2827 u39 39) u53 53) u56 56),(R (R (R Z2827 u39 39) u53 53) u56 56)⟩,⟨Z3589,Z7384,Z3589,Z3589⟩⟩⟩,⟨⟨⟨Z150,Z4052,(R (R Z7645 u88 88) u98 98),Z150⟩,⟨(R (R Z1197 u71 71) u88 88),Z4628,(R (R Z1197 u71 71) u88 88),(R (R Z1197 u71 71) u88 88)⟩,⟨Z2193,(R Z5799 u112 112),Z2193,Z2193⟩,⟨Z3090,(R Z6983 u70 70),Z3090,Z3090⟩⟩,⟨⟨(R Z587 u16 16),Z4190,(R Z7764 u98 98),(R Z587 u16 16)⟩,⟨(R u27 Z1396 27),(R Z4992 u100 100),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R Z2380 u102 102),(R (R Z6454 u88 88) u98 98),(R Z2380 u102 102),(R Z2380 u102 102)⟩,⟨Z3239,(R (R Z7118 u71 71) u98 98),Z3239,Z3239⟩⟩,⟨⟨(R u80 Z806 80),Z4334,(R u80 Z806 80),(R u80 Z806 80)⟩,⟨Z1529,(R Z5148 u100 100),Z1529,Z1529⟩,⟨Z2645,(R Z6760 u68 68),Z2645,Z2645⟩,⟨Z3434,(R Z7255 u98 98),Z3434,Z3434⟩⟩,⟨⟨Z1030,Z4480,Z1030,Z1030⟩,⟨(R u38 Z1723 38),(R Z5401 u112 112),(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨(R u120 Z2896 120),(R (R Z6890 u70 70) u71 71),(R u120 Z2896 120),(R u120 Z2896 120)⟩,⟨Z3639,(R Z7508 u88 88),Z3639,Z3639⟩⟩⟩,⟨⟨⟨Z406,(R Z4084 u100 100),(R Z7671 u88 88),Z406⟩,⟨(R u121 (R u91 Z1284 91) 121),(R Z4668 u112 112),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2226,(R Z6046 u70 70),Z2226,Z2226⟩,⟨(R u121 Z3138 121),(R Z7002 u70 70),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨(R (R Z643 u5 5) u45 45),Z4224,Z7825,(R (R Z643 u5 5) u45 45)⟩,⟨(R u91 Z1428 91),(R Z5029 u112 112),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2441,(R Z6544 u98 98),Z2441,Z2441⟩,⟨Z3271,(R Z7162 u71 71),Z3271,Z3271⟩⟩,⟨⟨(R u65 Z875 65),Z4370,(R u65 Z875 65),(R u65 Z875 65)⟩,⟨Z1545,Z5190,Z1545,Z1545⟩,⟨Z2677,(R Z6802 u68 68),Z2677,Z2677⟩,⟨Z3495,(R Z7320 u88 88),Z3495,Z3495⟩⟩,⟨⟨Z1091,Z4520,Z1091,Z1091⟩,⟨Z1826,Z5508,Z1826,Z1826⟩,⟨(R u121 Z2933 121),(R Z6910 u70 70),(R u121 Z2933 121),(R u121 Z2933 121)⟩,⟨Z3729,(R Z7528 u98 98),Z3729,Z3729⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3759,Z7549,(R u1 Z5 1)⟩,⟨Z1096,Z4530,Z1096,Z1096⟩,⟨Z1834,Z5529,Z1834,Z1834⟩,⟨(R u121 Z2939 121),(R Z6915 u70 70),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4094 u112 112),(R Z7677 u88 88),(R u65 Z434 65)⟩,⟨Z1324,Z4682,Z1324,Z1324⟩,⟨Z2231,(R (R Z6055 u70 70) u88 88),Z2231,Z2231⟩,⟨(R u121 Z3150 121),(R Z7016 u70 70),(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨Z669,Z4234,Z7839,Z669⟩,⟨Z1455,(R Z5040 u112 112),Z1455,Z1455⟩,⟨(R (R Z2460 u16 16) u40 40),(R Z6556 u98 98),(R (R Z2460 u16 16) u40 40),(R (R Z2460 u16 16) u40 40)⟩,⟨Z3283,Z7175,Z3283,Z3283⟩⟩,⟨⟨Z901,Z4380,Z901,Z901⟩,⟨Z1550,(R Z5228 u112 112),Z1550,Z1550⟩,⟨(R u120 Z2686 120),(R Z6809 u68 68),(R u120 Z2686 120),(R u120 Z2686 120)⟩,⟨Z3514,(R Z7332 u88 88),Z3514,Z3514⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3824,Z7587,(R u65 Z29 65)⟩,⟨Z1112,(R Z4566 u100 100),Z1112,Z1112⟩,⟨(R u121 Z2093 121),Z5592,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u57 Z2956 57),(R Z6950 u70 70),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z497,Z4132,Z7712,Z497⟩,⟨Z1356,Z4730,Z1356,Z1356⟩,⟨Z2253,(R Z6158 u71 71),Z2253,Z2253⟩,⟨Z3188,(R Z7034 u70 70),Z3188,Z3188⟩⟩,⟨⟨(R Z697 u16 16),(R Z4274 u100 100),(R Z697 u16 16),(R Z697 u16 16)⟩,⟨Z1500,Z5082,Z1500,Z1500⟩,⟨Z2562,(R (R Z6718 u68 68) u70 70),Z2562,Z2562⟩,⟨Z3331,Z7211,Z3331,Z3331⟩⟩,⟨⟨Z933,Z4418,Z933,Z933⟩,⟨(R u91 Z1585 91),(R Z5275 u100 100),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u120 Z2781 120),(R (R Z6841 u68 68) u98 98),(R u120 Z2781 120),(R u120 Z2781 120)⟩,⟨Z3564,(R Z7358 u98 98),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3875,Z7622,(R u1 Z45 1)⟩,⟨Z1152,Z4602,Z1152,Z1152⟩,⟨Z2156,Z5693,Z2156,Z2156⟩,⟨(R u121 (R u91 Z3029 91) 121),(R (R Z6971 u70 70) u88 88),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R u27 Z531 27),(R Z4164 u112 112),(R Z7751 u98 98),(R u27 Z531 27)⟩,⟨(R u91 Z1384 91),Z4929,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u101 Z2322 101),(R Z6364 u98 98),(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨Z3208,(R Z7088 u71 71),Z3208,Z3208⟩⟩,⟨⟨(R Z747 u16 16),Z4312,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1516,Z5122,Z1516,Z1516⟩,⟨Z2618,(R (R Z6744 u68 68) u71 71),Z2618,Z2618⟩,⟨Z3384,(R Z7238 u98 98),Z3384,Z3384⟩⟩,⟨⟨Z995,Z4458,Z995,Z995⟩,⟨(R Z1631 u16 16),Z5346,(R Z1631 u16 16),(R Z1631 u16 16)⟩,⟨(R u120 Z2837 120),(R Z6870 u68 68),(R u120 Z2837 120),(R u120 Z2837 120)⟩,⟨Z3602,(R Z7491 u98 98),Z3602,Z3602⟩⟩⟩,⟨⟨⟨(R Z166 u8 8),Z4062,(R (R Z7650 u88 88) u98 98),(R Z166 u8 8)⟩,⟨Z1203,Z4642,Z1203,Z1203⟩,⟨Z2203,(R (R Z5954 u68 68) u70 70),Z2203,Z2203⟩,⟨Z3100,(R Z6989 u70 70),Z3100,Z3100⟩⟩,⟨⟨(R u80 Z592 80),Z4202,Z7777,(R u80 Z592 80)⟩,⟨(R u27 Z1401 27),Z4997,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2392,(R Z6482 u88 88),Z2392,Z2392⟩,⟨Z3257,(R (R Z7128 u71 71) u98 98),Z3257,Z3257⟩⟩,⟨⟨(R u80 Z815 80),(R Z4344 u112 112),(R u80 Z815 80),(R u80 Z815 80)⟩,⟨Z1534,(R Z5155 u100 100),Z1534,Z1534⟩,⟨Z2651,(R (R Z6769 u68 68) u98 98),Z2651,Z2651⟩,⟨Z3443,Z7275,Z3443,Z3443⟩⟩,⟨⟨(R (R Z1041 u68 68) u88 88),Z4492,(R (R Z1041 u68 68) u88 88),(R (R Z1041 u68 68) u88 88)⟩,⟨Z1773,(R Z5421 u100 100),Z1773,Z1773⟩,⟨(R u57 Z2915 57),(R (R Z6896 u70 70) u71 71),(R u57 Z2915 57),(R u57 Z2915 57)⟩,⟨Z3651,Z7515,Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3764,(R Z7567 u88 88),(R u1 Z15 1)⟩,⟨Z1100,Z4542,Z1100,Z1100⟩,⟨(R u101 Z1899 101),(R Z5546 u100 100),(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R u121 Z2943 121),(R (R Z6922 u70 70) u98 98),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u65 Z450 65),Z4102,(R Z7685 u88 88),(R u65 Z450 65)⟩,⟨Z1330,Z4690,Z1330,Z1330⟩,⟨Z2235,(R Z6073 u70 70),Z2235,Z2235⟩,⟨Z3172,(R Z7020 u70 70),Z3172,Z3172⟩⟩,⟨⟨Z677,Z4248,Z677,Z677⟩,⟨Z1469,Z5060,Z1469,Z1469⟩,⟨(R u121 Z2516 121),(R Z6564 u98 98),(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3294,Z7181,Z3294,Z3294⟩⟩,⟨⟨Z910,Z4388,Z910,Z910⟩,⟨(R u27 Z1554 27),(R Z5240 u112 112),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u101 Z2729 101),(R (R (R Z6819 u68 68) u88 88) u98 98),(R u101 Z2729 101),(R u101 Z2729 101)⟩,⟨Z3521,(R Z7338 u88 88),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3854,(R Z7593 u98 98),(R u65 Z33 65)⟩,⟨Z1126,(R Z4578 u100 100),Z1126,Z1126⟩,⟨Z2128,Z5630,Z2128,Z2128⟩,⟨(R u121 Z2976 121),(R Z6956 u70 70),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z504,Z4140,Z7716,Z504⟩,⟨(R u27 Z1365 27),Z4907,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R (R Z2271 u100 100) u112 112),Z6182,(R (R Z2271 u100 100) u112 112),(R (R Z2271 u100 100) u112 112)⟩,⟨Z3195,(R (R Z7043 u71 71) u98 98),Z3195,Z3195⟩⟩,⟨⟨Z704,Z4282,Z704,Z704⟩,⟨Z1504,Z5102,Z1504,Z1504⟩,⟨Z2574,(R (R Z6722 u68 68) u70 70),Z2574,Z2574⟩,⟨Z3341,Z7220,Z3341,Z3341⟩⟩,⟨⟨(R u27 Z941 27),Z4428,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u91 Z1592 91),Z5290,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u120 Z2790 120),(R (R Z6845 u68 68) u98 98),(R u120 Z2790 120),(R u120 Z2790 120)⟩,⟨Z3570,Z7367,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3881,(R Z7636 u88 88),(R u1 Z89 1)⟩,⟨Z1164,Z4614,Z1164,Z1164⟩,⟨(R Z2165 u98 98),Z5705,(R Z2165 u98 98),(R Z2165 u98 98)⟩,⟨Z3052,(R (R Z6976 u70 70) u88 88),Z3052,Z3052⟩⟩,⟨⟨(R u91 Z554 91),Z4172,(R Z7755 u98 98),(R u91 Z554 91)⟩,⟨(R u91 Z1389 91),Z4935,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u38 Z2343 38),Z6421,(R u38 Z2343 38),(R u38 Z2343 38)⟩,⟨Z3219,(R Z7104 u71 71),Z3219,Z3219⟩⟩,⟨⟨(R u80 Z753 80),Z4320,(R u80 Z753 80),(R u80 Z753 80)⟩,⟨Z1520,Z5129,Z1520,Z1520⟩,⟨Z2626,(R (R Z6752 u68 68) u88 88),Z2626,Z2626⟩,⟨Z3390,Z7245,Z3390,Z3390⟩⟩,⟨⟨Z1005,Z4466,Z1005,Z1005⟩,⟨(R u80 Z1644 80),Z5362,(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R Z2858 u103 103),(R Z6878 u68 68),(R Z2858 u103 103),(R Z2858 u103 103)⟩,⟨Z3615,Z7499,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u38 Z267 38),Z4070,(R Z7657 u88 88),(R u38 Z267 38)⟩,⟨(R (R Z1225 u8 8) u56 56),(R Z4650 u112 112),(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,⟨Z2219,(R (R Z5992 u68 68) u98 98),Z2219,Z2219⟩,⟨Z3105,(R (R Z6994 u70 70) u98 98),Z3105,Z3105⟩⟩,⟨⟨(R u80 Z610 80),Z4210,Z7784,(R u80 Z610 80)⟩,⟨(R u91 Z1421 91),(R (R Z5014 u100 100) u112 112),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2420,(R Z6494 u98 98),Z2420,Z2420⟩,⟨Z3262,(R (R Z7133 u71 71) u98 98),Z3262,Z3262⟩⟩,⟨⟨(R u1 Z836 1),Z4352,(R u1 Z836 1),(R u1 Z836 1)⟩,⟨Z1538,Z5171,Z1538,Z1538⟩,⟨Z2661,(R Z6778 u68 68),Z2661,Z2661⟩,⟨Z3454,Z7282,Z3454,Z3454⟩⟩,⟨⟨(R Z1063 u5 5),Z4506,(R Z1063 u5 5),(R Z1063 u5 5)⟩,⟨(R (R Z1813 u100 100) u103 103),(R Z5447 u112 112),(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,⟨(R u57 Z2923 57),(R (R Z6900 u70 70) u71 71),(R u57 Z2923 57),(R u57 Z2923 57)⟩,⟨Z3713,Z7519,Z3713,Z3713⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3784,(R Z7573 u88 88),(R u65 Z21 65)⟩,⟨Z1104,Z4550,Z1104,Z1104⟩,⟨(R (R (R u101 Z1904 101) u102 102) u103 103),(R Z5569 u112 112),(R (R (R u101 Z1904 101) u102 102) u103 103),(R (R (R u101 Z1904 101) u102 102) u103 103)⟩,⟨(R u57 Z2948 57),(R Z6928 u70 70),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z472,Z4114,(R Z7691 u98 98),Z472⟩,⟨Z1345,Z4702,Z1345,Z1345⟩,⟨Z2239,(R Z6088 u70 70),Z2239,Z2239⟩,⟨Z3179,(R Z7025 u70 70),Z3179,Z3179⟩⟩,⟨⟨Z681,Z4256,Z681,Z681⟩,⟨Z1482,Z5065,Z1482,Z1482⟩,⟨Z2537,Z6647,Z2537,Z2537⟩,⟨(R u120 Z3301 120),Z7185,(R u120 Z3301 120),(R u120 Z3301 120)⟩⟩,⟨⟨Z922,(R Z4396 u112 112),Z922,Z922⟩,⟨(R u27 Z1564 27),(R Z5248 u100 100),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R u101 Z2738 101),(R (R Z6825 u68 68) u88 88),(R u101 Z2738 101),(R u101 Z2738 101)⟩,⟨Z3538,(R Z7342 u88 88),Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3861,Z7599,(R u1 Z37 1)⟩,⟨(R (R Z1142 u70 70) u88 88),(R Z4586 u100 100),(R (R Z1142 u70 70) u88 88),(R (R Z1142 u70 70) u88 88)⟩,⟨Z2138,(R (R Z5665 u100 100) u112 112),Z2138,Z2138⟩,⟨(R u121 Z2980 121),(R Z6960 u70 70),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z509,Z4148,(R Z7734 u98 98),Z509⟩,⟨(R u27 Z1376 27),Z4913,(R u27 Z1376 27),(R u27 Z1376 27)⟩,⟨(R u101 Z2304 101),(R Z6246 u88 88),(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨Z3200,(R (R Z7056 u71 71) u88 88),Z3200,Z3200⟩⟩,⟨⟨(R u80 Z713 80),Z4292,(R u80 Z713 80),(R u80 Z713 80)⟩,⟨Z1508,Z5107,Z1508,Z1508⟩,⟨(R Z2588 u98 98),(R (R Z6727 u68 68) u70 70),(R Z2588 u98 98),(R Z2588 u98 98)⟩,⟨Z3355,(R (R Z7228 u88 88) u98 98),Z3355,Z3355⟩⟩,⟨⟨(R u91 Z967 91),Z4436,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1606,(R Z5296 u112 112),Z1606,Z1606⟩,⟨(R Z2804 u102 102),(R Z6850 u68 68),(R Z2804 u102 102),(R Z2804 u102 102)⟩,⟨Z3577,Z7380,Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3886,(R Z7641 u88 88),(R u1 Z101 1)⟩,⟨Z1189,(R Z4622 u112 112),Z1189,Z1189⟩,⟨(R Z2169 u98 98),(R (R Z5773 u100 100) u112 112),(R Z2169 u98 98),(R Z2169 u98 98)⟩,⟨Z3075,(R (R Z6980 u70 70) u88 88),Z3075,Z3075⟩⟩,⟨⟨Z565,Z4184,(R Z7760 u98 98),Z565⟩,⟨(R u91 Z1393 91),Z4983,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R (R Z2376 u102 102) u112 112),Z6434,(R (R Z2376 u102 102) u112 112),(R (R Z2376 u102 102) u112 112)⟩,⟨Z3234,(R (R Z7112 u71 71) u88 88),Z3234,Z3234⟩⟩,⟨⟨(R Z776 u71 71),Z4328,(R Z776 u71 71),(R Z776 u71 71)⟩,⟨Z1526,Z5135,Z1526,Z1526⟩,⟨Z2641,(R Z6757 u68 68),Z2641,Z2641⟩,⟨Z3418,(R Z7252 u98 98),Z3418,Z3418⟩⟩,⟨⟨Z1013,(R Z4474 u100 100),Z1013,Z1013⟩,⟨(R u101 (R u65 Z1698 65) 101),(R Z5376 u100 100),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R u120 Z2890 120),(R (R Z6887 u70 70) u71 71),(R u120 Z2890 120),(R u120 Z2890 120)⟩,⟨Z3620,(R Z7505 u88 88),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R (R (R Z323 u5 5) u8 8) u39 39),Z4078,(R Z7668 u88 88),(R (R (R Z323 u5 5) u8 8) u39 39)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z4662 u112 112),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2223,(R Z6018 u68 68),Z2223,Z2223⟩,⟨(R u121 Z3132 121),(R (R Z6998 u70 70) u98 98),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z630,Z4218,Z7819,Z630⟩,⟨(R u91 Z1425 91),(R Z5022 u112 112),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R (R Z2432 u103 103) u112 112),(R Z6536 u98 98),(R (R Z2432 u103 103) u112 112),(R (R Z2432 u103 103) u112 112)⟩,⟨Z3267,(R Z7139 u71 71),Z3267,Z3267⟩⟩,⟨⟨(R u65 Z862 65),Z4364,(R u65 Z862 65),(R u65 Z862 65)⟩,⟨Z1542,(R Z5177 u112 112),Z1542,Z1542⟩,⟨(R Z2670 u56 56),(R (R Z6796 u68 68) u98 98),(R Z2670 u56 56),(R Z2670 u56 56)⟩,⟨Z3463,(R Z7310 u98 98),Z3463,Z3463⟩⟩,⟨⟨(R (R Z1068 u5 5) u53 53),(R Z4514 u100 100),(R (R Z1068 u5 5) u53 53),(R (R Z1068 u5 5) u53 53)⟩,⟨Z1820,Z5463,Z1820,Z1820⟩,⟨(R u121 Z2930 121),(R Z6906 u70 70),(R u121 Z2930 121),(R u121 Z2930 121)⟩,⟨Z3721,(R Z7525 u98 98),Z3721,Z3721⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3793,(R Z7578 u98 98),(R u65 Z25 65)⟩,⟨Z1108,(R Z4558 u100 100),Z1108,Z1108⟩,⟨(R u38 (R u37 Z1913 37) 38),Z5578,(R u38 (R u37 Z1913 37) 38),(R u38 (R u37 Z1913 37) 38)⟩,⟨(R u57 Z2952 57),(R Z6946 u70 70),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z480,Z4122,(R Z7695 u98 98),Z480⟩,⟨Z1352,Z4722,Z1352,Z1352⟩,⟨Z2243,(R Z6098 u70 70),Z2243,Z2243⟩,⟨Z3183,(R Z7029 u70 70),Z3183,Z3183⟩⟩,⟨⟨Z691,Z4264,Z691,Z691⟩,⟨Z1495,Z5073,Z1495,Z1495⟩,⟨Z2553,(R (R (R Z6713 u68 68) u70 70) u71 71),Z2553,Z2553⟩,⟨(R Z3313 u112 112),(R Z7205 u98 98),(R Z3313 u112 112),(R Z3313 u112 112)⟩⟩,⟨⟨Z929,Z4410,Z929,Z929⟩,⟨(R u27 Z1571 27),Z5253,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2753,(R (R Z6829 u68 68) u98 98),Z2753,Z2753⟩,⟨Z3547,Z7352,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3866,Z7614,(R u1 Z41 1)⟩,⟨(R (R Z1147 u70 70) u88 88),(R Z4594 u112 112),(R (R Z1147 u70 70) u88 88),(R (R Z1147 u70 70) u88 88)⟩,⟨Z2144,Z5675,Z2144,Z2144⟩,⟨(R u57 (R u27 Z3003 27) 57),(R Z6967 u70 70),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R u27 Z518 27),Z4156,(R Z7740 u98 98),(R u27 Z518 27)⟩,⟨(R u91 Z1380 91),Z4921,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u101 Z2313 101),Z6276,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨Z3204,(R Z7066 u71 71),Z3204,Z3204⟩⟩,⟨⟨Z735,Z4304,Z735,Z735⟩,⟨Z1512,Z5115,Z1512,Z1512⟩,⟨(R Z2593 u98 98),(R (R Z6731 u68 68) u71 71),(R Z2593 u98 98),(R Z2593 u98 98)⟩,⟨Z3375,(R Z7233 u88 88),Z3375,Z3375⟩⟩,⟨⟨(R u91 Z979 91),Z4446,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R Z1627 u16 16),Z5337,(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R (R (R Z2829 u39 39) u53 53) u56 56),(R Z6863 u68 68),(R (R (R Z2829 u39 39) u53 53) u56 56),(R (R (R Z2829 u39 39) u53 53) u56 56)⟩,⟨Z3591,Z7385,Z3591,Z3591⟩⟩⟩,⟨⟨⟨Z161,Z4054,(R (R Z7646 u88 88) u98 98),Z161⟩,⟨(R (R Z1198 u71 71) u88 88),Z4630,(R (R Z1198 u71 71) u88 88),(R (R Z1198 u71 71) u88 88)⟩,⟨Z2195,(R Z5820 u112 112),Z2195,Z2195⟩,⟨Z3092,(R Z6985 u70 70),Z3092,Z3092⟩⟩,⟨⟨(R Z588 u16 16),Z4194,(R Z7765 u98 98),(R Z588 u16 16)⟩,⟨(R u27 Z1397 27),Z4993,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R (R Z2381 u102 102) u112 112),(R (R Z6456 u88 88) u98 98),(R (R Z2381 u102 102) u112 112),(R (R Z2381 u102 102) u112 112)⟩,⟨Z3240,(R Z7121 u71 71),Z3240,Z3240⟩⟩,⟨⟨(R u80 (R u72 Z808 72) 80),Z4336,(R u80 (R u72 Z808 72) 80),(R u80 (R u72 Z808 72) 80)⟩,⟨Z1530,(R Z5149 u100 100),Z1530,Z1530⟩,⟨Z2646,(R Z6761 u68 68),Z2646,Z2646⟩,⟨Z3436,(R Z7256 u98 98),Z3436,Z3436⟩⟩,⟨⟨(R (R Z1036 u68 68) u88 88),Z4482,(R (R Z1036 u68 68) u88 88),(R (R Z1036 u68 68) u88 88)⟩,⟨(R u38 Z1724 38),(R Z5402 u112 112),(R u38 Z1724 38),(R u38 Z1724 38)⟩,⟨(R u120 (R u104 Z2897 104) 120),(R (R (R Z6891 u70 70) u71 71) u98 98),(R u120 (R u104 Z2897 104) 120),(R u120 (R u104 Z2897 104) 120)⟩,⟨Z3642,(R Z7509 u88 88),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u1 Z408 1),Z4086,(R Z7672 u88 88),(R u1 Z408 1)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R Z4670 u112 112),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2227,(R Z6050 u70 70),Z2227,Z2227⟩,⟨(R u121 Z3142 121),(R Z7003 u70 70),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨(R (R Z644 u5 5) u45 45),(R Z4226 u112 112),Z7828,(R (R Z644 u5 5) u45 45)⟩,⟨(R u91 Z1429 91),Z5033,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2447,(R Z6552 u98 98),Z2447,Z2447⟩,⟨Z3274,(R Z7166 u71 71),Z3274,Z3274⟩⟩,⟨⟨Z883,Z4372,Z883,Z883⟩,⟨Z1546,Z5191,Z1546,Z1546⟩,⟨(R u120 Z2678 120),(R Z6803 u68 68),(R u120 Z2678 120),(R u120 Z2678 120)⟩,⟨Z3508,Z7321,Z3508,Z3508⟩⟩,⟨⟨Z1092,Z4522,Z1092,Z1092⟩,⟨Z1827,Z5519,Z1827,Z1827⟩,⟨(R u121 Z2934 121),(R Z6911 u70 70),(R u121 Z2934 121),(R u121 Z2934 121)⟩,⟨Z3754,(R Z7529 u98 98),Z3754,Z3754⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3760,Z7551,(R u1 Z6 1)⟩,⟨Z1097,Z4532,Z1097,Z1097⟩,⟨Z1838,(R Z5532 u100 100),Z1838,Z1838⟩,⟨(R u121 Z2940 121),(R Z6916 u70 70),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4096 u112 112),(R Z7678 u88 88),(R u65 Z437 65)⟩,⟨Z1327,Z4684,Z1327,Z1327⟩,⟨Z2232,(R (R Z6056 u70 70) u88 88),Z2232,Z2232⟩,⟨Z3155,(R Z7017 u70 70),Z3155,Z3155⟩⟩,⟨⟨Z670,Z4242,Z670,Z670⟩,⟨Z1457,Z5049,Z1457,Z1457⟩,⟨(R (R Z2461 u16 16) u40 40),(R Z6558 u98 98),(R (R Z2461 u16 16) u40 40),(R (R Z2461 u16 16) u40 40)⟩,⟨(R Z3288 u56 56),(R Z7176 u88 88),(R Z3288 u56 56),(R Z3288 u56 56)⟩⟩,⟨⟨Z904,(R Z4382 u100 100),Z904,Z904⟩,⟨Z1551,Z5235,Z1551,Z1551⟩,⟨Z2688,(R Z6811 u68 68),Z2688,Z2688⟩,⟨Z3515,(R (R Z7333 u88 88) u98 98),Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3825,(R Z7588 u98 98),(R u65 Z30 65)⟩,⟨Z1113,(R Z4568 u100 100),Z1113,Z1113⟩,⟨(R u121 Z2106 121),Z5593,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u121 Z2973 121),(R Z6952 u70 70),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z498,Z4134,Z7713,Z498⟩,⟨Z1357,Z4732,Z1357,Z1357⟩,⟨Z2259,(R Z6162 u71 71),Z2259,Z2259⟩,⟨Z3192,(R Z7035 u70 70),Z3192,Z3192⟩⟩,⟨⟨(R u80 Z698 80),(R Z4276 u100 100),(R u80 Z698 80),(R u80 Z698 80)⟩,⟨Z1501,Z5083,Z1501,Z1501⟩,⟨Z2563,(R (R (R Z6719 u68 68) u70 70) u88 88),Z2563,Z2563⟩,⟨Z3333,(R Z7215 u88 88),Z3333,Z3333⟩⟩,⟨⟨Z934,Z4422,Z934,Z934⟩,⟨(R u91 Z1586 91),(R Z5278 u112 112),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u120 Z2783 120),(R (R Z6842 u68 68) u98 98),(R u120 Z2783 120),(R u120 Z2783 120)⟩,⟨Z3566,(R Z7359 u98 98),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3876,Z7631,(R u65 Z69 65)⟩,⟨Z1155,Z4604,Z1155,Z1155⟩,⟨Z2159,Z5696,Z2159,Z2159⟩,⟨(R u121 (R u91 Z3038 91) 121),(R (R (R Z6972 u70 70) u88 88) u98 98),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R u91 Z541 91),Z4166,(R Z7752 u98 98),(R u91 Z541 91)⟩,⟨(R u91 Z1385 91),(R Z4930 u112 112),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2329,Z6375,Z2329,Z2329⟩,⟨Z3209,(R Z7093 u71 71),Z3209,Z3209⟩⟩,⟨⟨(R Z748 u16 16),Z4314,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1517,Z5124,Z1517,Z1517⟩,⟨Z2620,(R (R Z6747 u68 68) u71 71),Z2620,Z2620⟩,⟨Z3385,Z7241,Z3385,Z3385⟩⟩,⟨⟨Z999,Z4460,Z999,Z999⟩,⟨(R Z1632 u16 16),Z5351,(R Z1632 u16 16),(R Z1632 u16 16)⟩,⟨(R u120 Z2839 120),(R Z6871 u68 68),(R u120 Z2839 120),(R u120 Z2839 120)⟩,⟨Z3603,Z7494,Z3603,Z3603⟩⟩⟩,⟨⟨⟨(R Z167 u8 8),Z4064,(R (R Z7651 u88 88) u98 98),(R Z167 u8 8)⟩,⟨Z1206,Z4644,Z1206,Z1206⟩,⟨Z2205,(R (R Z5956 u68 68) u70 70),Z2205,Z2205⟩,⟨Z3101,(R Z6990 u70 70),Z3101,Z3101⟩⟩,⟨⟨(R u80 Z598 80),Z4204,Z7778,(R u80 Z598 80)⟩,⟨(R u27 Z1402 27),Z4999,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2401,(R Z6486 u88 88),Z2401,Z2401⟩,⟨Z3258,(R (R Z7130 u71 71) u98 98),Z3258,Z3258⟩⟩,⟨⟨(R u80 (R u72 Z817 72) 80),Z4346,(R u80 (R u72 Z817 72) 80),(R u80 (R u72 Z817 72) 80)⟩,⟨Z1535,(R Z5165 u112 112),Z1535,Z1535⟩,⟨Z2655,(R Z6772 u68 68),Z2655,Z2655⟩,⟨Z3446,Z7278,Z3446,Z3446⟩⟩,⟨⟨Z1042,Z4494,Z1042,Z1042⟩,⟨(R (R Z1787 u33 33) u39 39),Z5426,(R (R Z1787 u33 33) u39 39),(R (R Z1787 u33 33) u39 39)⟩,⟨(R u57 Z2916 57),(R (R Z6897 u70 70) u71 71),(R u57 Z2916 57),(R u57 Z2916 57)⟩,⟨Z3658,Z7516,Z3658,Z3658⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u33 33),Z3776,(R (R Z7568 u88 88) u98 98),(R (R (R u1 Z18 1) u5 5) u33 33)⟩,⟨Z1101,Z4544,Z1101,Z1101⟩,⟨(R u101 Z1901 101),(R Z5548 u100 100),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u121 Z2945 121),(R Z6923 u70 70),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z455,Z4104,(R Z7687 u88 88),Z455⟩,⟨Z1331,Z4692,Z1331,Z1331⟩,⟨Z2236,(R Z6075 u70 70),Z2236,Z2236⟩,⟨Z3173,(R Z7021 u70 70),Z3173,Z3173⟩⟩,⟨⟨Z678,Z4250,Z678,Z678⟩,⟨Z1470,Z5061,Z1470,Z1470⟩,⟨(R u121 Z2519 121),(R Z6568 u98 98),(R u121 Z2519 121),(R u121 Z2519 121)⟩,⟨(R u120 Z3295 120),Z7182,(R u120 Z3295 120),(R u120 Z3295 120)⟩⟩,⟨⟨Z918,Z4390,Z918,Z918⟩,⟨(R u27 Z1558 27),Z5242,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u101 Z2732 101),(R (R Z6820 u68 68) u88 88),(R u101 Z2732 101),(R u101 Z2732 101)⟩,⟨Z3524,(R Z7339 u88 88),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3858,(R Z7594 u98 98),(R u65 Z34 65)⟩,⟨Z1128,(R Z4580 u100 100),Z1128,Z1128⟩,⟨Z2130,(R Z5636 u112 112),Z2130,Z2130⟩,⟨(R u121 Z2977 121),(R Z6957 u70 70),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z506,Z4142,Z7717,Z506⟩,⟨(R u27 Z1371 27),Z4908,(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨(R Z2272 u112 112),(R Z6187 u88 88),(R Z2272 u112 112),(R Z2272 u112 112)⟩,⟨Z3197,(R Z7046 u71 71),Z3197,Z3197⟩⟩,⟨⟨Z707,(R Z4286 u112 112),Z707,Z707⟩,⟨Z1505,Z5103,Z1505,Z1505⟩,⟨Z2580,(R (R Z6724 u68 68) u70 70),Z2580,Z2580⟩,⟨Z3351,Z7221,Z3351,Z3351⟩⟩,⟨⟨(R u27 Z945 27),(R Z4430 u100 100),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u91 Z1596 91),(R Z5292 u112 112),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u120 Z2792 120),(R (R Z6846 u68 68) u98 98),(R u120 Z2792 120),(R u120 Z2792 120)⟩,⟨Z3572,Z7377,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3882,(R Z7637 u88 88),(R u1 Z92 1)⟩,⟨Z1167,Z4616,Z1167,Z1167⟩,⟨Z2166,(R (R Z5761 u100 100) u112 112),Z2166,Z2166⟩,⟨Z3069,(R (R Z6977 u70 70) u88 88),Z3069,Z3069⟩⟩,⟨⟨(R u91 Z557 91),Z4178,(R Z7756 u98 98),(R u91 Z557 91)⟩,⟨(R u91 Z1390 91),Z4940,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2345,Z6422,Z2345,Z2345⟩,⟨Z3221,(R Z7106 u71 71),Z3221,Z3221⟩⟩,⟨⟨(R u80 Z754 80),Z4322,(R u80 Z754 80),(R u80 Z754 80)⟩,⟨Z1521,(R Z5131 u112 112),Z1521,Z1521⟩,⟨Z2630,(R Z6753 u68 68),Z2630,Z2630⟩,⟨Z3412,Z7247,Z3412,Z3412⟩⟩,⟨⟨Z1008,Z4468,Z1008,Z1008⟩,⟨(R u80 Z1648 80),(R Z5366 u112 112),(R u80 Z1648 80),(R u80 Z1648 80)⟩,⟨(R u120 Z2886 120),(R Z6879 u68 68),(R u120 Z2886 120),(R u120 Z2886 120)⟩,⟨Z3616,Z7500,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R (R Z268 u5 5) u8 8),Z4072,(R Z7658 u88 88),(R (R Z268 u5 5) u8 8)⟩,⟨(R (R Z1226 u8 8) u56 56),(R Z4652 u112 112),(R (R Z1226 u8 8) u56 56),(R (R Z1226 u8 8) u56 56)⟩,⟨Z2220,(R Z5993 u68 68),Z2220,Z2220⟩,⟨(R u57 Z3106 57),(R (R Z6995 u70 70) u98 98),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨(R Z615 u68 68),Z4212,Z7787,(R Z615 u68 68)⟩,⟨(R u91 Z1422 91),(R Z5018 u100 100),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2427,(R Z6496 u98 98),Z2427,Z2427⟩,⟨Z3263,(R (R Z7134 u71 71) u98 98),Z3263,Z3263⟩⟩,⟨⟨(R u1 Z842 1),Z4358,(R u1 Z842 1),(R u1 Z842 1)⟩,⟨Z1539,(R Z5173 u112 112),Z1539,Z1539⟩,⟨Z2662,(R Z6793 u68 68),Z2662,Z2662⟩,⟨Z3456,Z7287,Z3456,Z3456⟩⟩,⟨⟨(R (R Z1065 u5 5) u53 53),Z4508,(R (R Z1065 u5 5) u53 53),(R (R Z1065 u5 5) u53 53)⟩,⟨(R (R Z1814 u100 100) u103 103),Z5452,(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨(R u57 Z2924 57),(R Z6901 u70 70),(R u57 Z2924 57),(R u57 Z2924 57)⟩,⟨Z3716,Z7520,Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3787,(R Z7574 u88 88),(R u65 Z22 65)⟩,⟨Z1105,Z4552,Z1105,Z1105⟩,⟨(R u38 (R u37 Z1910 37) 38),(R Z5570 u112 112),(R u38 (R u37 Z1910 37) 38),(R u38 (R u37 Z1910 37) 38)⟩,⟨(R u57 Z2949 57),(R Z6929 u70 70),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z473,Z4116,(R Z7692 u98 98),Z473⟩,⟨Z1347,Z4704,Z1347,Z1347⟩,⟨Z2240,(R Z6090 u70 70),Z2240,Z2240⟩,⟨Z3180,(R Z7026 u70 70),Z3180,Z3180⟩⟩,⟨⟨Z688,Z4258,Z688,Z688⟩,⟨Z1483,(R Z5066 u112 112),Z1483,Z1483⟩,⟨Z2541,Z6651,Z2541,Z2541⟩,⟨Z3303,Z7187,Z3303,Z3303⟩⟩,⟨⟨Z924,Z4398,Z924,Z924⟩,⟨(R u27 Z1565 27),Z5249,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u101 Z2742 101),(R (R Z6826 u68 68) u88 88),(R u101 Z2742 101),(R u101 Z2742 101)⟩,⟨Z3539,(R Z7343 u98 98),Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3862,Z7601,(R u1 Z38 1)⟩,⟨(R (R Z1144 u70 70) u88 88),(R Z4588 u100 100),(R (R Z1144 u70 70) u88 88),(R (R Z1144 u70 70) u88 88)⟩,⟨Z2139,(R Z5666 u100 100),Z2139,Z2139⟩,⟨(R u121 Z2981 121),(R (R Z6961 u70 70) u98 98),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z510,(R Z4150 u100 100),(R Z7735 u98 98),Z510⟩,⟨(R u27 Z1377 27),Z4916,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u101 Z2307 101),(R Z6254 u98 98),(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨Z3201,(R (R Z7058 u71 71) u98 98),Z3201,Z3201⟩⟩,⟨⟨Z716,Z4294,Z716,Z716⟩,⟨Z1509,(R Z5108 u112 112),Z1509,Z1509⟩,⟨(R Z2590 u98 98),(R (R Z6728 u68 68) u70 70),(R Z2590 u98 98),(R Z2590 u98 98)⟩,⟨Z3357,(R Z7229 u88 88),Z3357,Z3357⟩⟩,⟨⟨(R u91 Z970 91),Z4438,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1608,Z5313,Z1608,Z1608⟩,⟨Z2806,(R Z6851 u68 68),Z2806,Z2806⟩,⟨Z3578,Z7381,Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3892,(R Z7642 u88 88),(R u65 Z129 65)⟩,⟨(R (R Z1195 u71 71) u88 88),(R Z4624 u112 112),(R (R Z1195 u71 71) u88 88),(R (R Z1195 u71 71) u88 88)⟩,⟨Z2170,(R Z5789 u112 112),Z2170,Z2170⟩,⟨Z3076,(R (R Z6981 u70 70) u88 88),Z3076,Z3076⟩⟩,⟨⟨Z580,Z4186,(R Z7761 u98 98),Z580⟩,⟨Z1394,(R Z4984 u112 112),Z1394,Z1394⟩,⟨(R (R Z2377 u102 102) u112 112),Z6438,(R (R Z2377 u102 102) u112 112),(R (R Z2377 u102 102) u112 112)⟩,⟨Z3236,(R (R Z7116 u71 71) u88 88),Z3236,Z3236⟩⟩,⟨⟨(R u80 Z804 80),(R Z4330 u100 100),(R u80 Z804 80),(R u80 Z804 80)⟩,⟨Z1527,Z5136,Z1527,Z1527⟩,⟨Z2642,(R Z6758 u68 68),Z2642,Z2642⟩,⟨Z3432,(R Z7253 u98 98),Z3432,Z3432⟩⟩,⟨⟨Z1014,(R Z4476 u100 100),Z1014,Z1014⟩,⟨(R u101 (R u65 Z1703 65) 101),(R Z5380 u100 100),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R u120 (R u104 Z2891 104) 120),(R (R Z6888 u70 70) u71 71),(R u120 (R u104 Z2891 104) 120),(R u120 (R u104 Z2891 104) 120)⟩,⟨Z3632,(R Z7506 u88 88),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R (R (R Z324 u5 5) u8 8) u39 39),Z4080,(R Z7669 u88 88),(R (R (R Z324 u5 5) u8 8) u39 39)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R Z4664 u112 112),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2224,(R Z6022 u68 68),Z2224,Z2224⟩,⟨(R u121 Z3136 121),(R (R Z6999 u70 70) u98 98),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨(R (R Z640 u5 5) u45 45),Z4220,Z7822,(R (R Z640 u5 5) u45 45)⟩,⟨(R u91 Z1426 91),Z5026,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2436,(R Z6542 u98 98),Z2436,Z2436⟩,⟨Z3268,(R Z7144 u71 71),Z3268,Z3268⟩⟩,⟨⟨(R u65 Z866 65),Z4366,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1543,Z5181,Z1543,Z1543⟩,⟨(R Z2673 u56 56),(R Z6799 u68 68),(R Z2673 u56 56),(R Z2673 u56 56)⟩,⟨Z3465,Z7313,Z3465,Z3465⟩⟩,⟨⟨Z1070,(R Z4516 u100 100),Z1070,Z1070⟩,⟨Z1821,Z5506,Z1821,Z1821⟩,⟨(R u121 Z2931 121),(R (R Z6907 u70 70) u98 98),(R u121 Z2931 121),(R u121 Z2931 121)⟩,⟨Z3722,(R Z7526 u98 98),Z3722,Z3722⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3799,Z7581,(R u65 Z26 65)⟩,⟨Z1109,(R Z4560 u100 100),Z1109,Z1109⟩,⟨(R u38 (R u37 Z1914 37) 38),(R Z5588 u100 100),(R u38 (R u37 Z1914 37) 38),(R u38 (R u37 Z1914 37) 38)⟩,⟨(R u57 Z2953 57),(R (R Z6947 u70 70) u88 88),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z481,Z4124,(R Z7696 u98 98),Z481⟩,⟨Z1353,Z4724,Z1353,Z1353⟩,⟨Z2244,(R Z6118 u71 71),Z2244,Z2244⟩,⟨Z3184,(R Z7031 u70 70),Z3184,Z3184⟩⟩,⟨⟨(R Z692 u16 16),Z4266,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨Z1496,Z5074,Z1496,Z1496⟩,⟨Z2554,(R (R Z6714 u68 68) u70 70),Z2554,Z2554⟩,⟨Z3321,Z7208,Z3321,Z3321⟩⟩,⟨⟨Z930,Z4412,Z930,Z930⟩,⟨(R u27 Z1572 27),Z5255,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R u38 Z2770 38),(R Z6832 u68 68),(R u38 Z2770 38),(R u38 Z2770 38)⟩,⟨Z3550,(R Z7355 u98 98),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3868,Z7615,(R u1 Z42 1)⟩,⟨Z1148,(R Z4596 u112 112),Z1148,Z1148⟩,⟨Z2147,(R Z5680 u112 112),Z2147,Z2147⟩,⟨(R u57 (R u27 Z3012 27) 57),(R Z6968 u70 70),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R u27 Z522 27),Z4158,(R Z7748 u98 98),(R u27 Z522 27)⟩,⟨(R u91 Z1381 91),Z4924,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u101 Z2316 101),Z6282,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨Z3205,(R Z7067 u71 71),Z3205,Z3205⟩⟩,⟨⟨Z738,Z4306,Z738,Z738⟩,⟨Z1513,(R Z5117 u100 100),Z1513,Z1513⟩,⟨Z2594,(R (R (R Z6736 u68 68) u71 71) u88 88),Z2594,Z2594⟩,⟨Z3376,(R Z7234 u88 88),Z3376,Z3376⟩⟩,⟨⟨(R u91 Z980 91),Z4448,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1628,Z5338,Z1628,Z1628⟩,⟨(R (R (R Z2830 u39 39) u53 53) u56 56),(R Z6864 u68 68),(R (R (R Z2830 u39 39) u53 53) u56 56),(R (R (R Z2830 u39 39) u53 53) u56 56)⟩,⟨Z3593,Z7387,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z4056,(R (R Z7647 u88 88) u98 98),(R Z162 u8 8)⟩,⟨(R (R Z1199 u71 71) u88 88),Z4632,(R (R Z1199 u71 71) u88 88),(R (R Z1199 u71 71) u88 88)⟩,⟨Z2197,(R Z5841 u112 112),Z2197,Z2197⟩,⟨Z3094,(R Z6986 u70 70),Z3094,Z3094⟩⟩,⟨⟨Z589,Z4196,(R Z7766 u98 98),Z589⟩,⟨(R u27 Z1398 27),Z4994,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2382,(R Z6469 u88 88),Z2382,Z2382⟩,⟨Z3241,(R Z7124 u71 71),Z3241,Z3241⟩⟩,⟨⟨(R u80 Z809 80),Z4338,(R u80 Z809 80),(R u80 Z809 80)⟩,⟨Z1531,(R (R Z5150 u100 100) u112 112),Z1531,Z1531⟩,⟨Z2647,(R Z6765 u68 68),Z2647,Z2647⟩,⟨Z3437,Z7259,Z3437,Z3437⟩⟩,⟨⟨(R Z1037 u88 88),(R Z4486 u112 112),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1726,Z5406,Z1726,Z1726⟩,⟨(R u120 (R u104 Z2899 104) 120),(R (R Z6892 u70 70) u71 71),(R u120 (R u104 Z2899 104) 120),(R u120 (R u104 Z2899 104) 120)⟩,⟨Z3645,(R Z7510 u88 88),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u1 Z411 1),Z4088,(R Z7673 u88 88),(R u1 Z411 1)⟩,⟨(R u121 (R u91 Z1295 91) 121),(R Z4672 u112 112),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2228,(R Z6052 u70 70),Z2228,Z2228⟩,⟨(R u121 Z3143 121),(R Z7005 u70 70),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨Z647,(R Z4228 u112 112),Z7830,Z647⟩,⟨(R u91 Z1430 91),Z5034,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R (R Z2457 u16 16) u40 40),(R Z6553 u98 98),(R (R Z2457 u16 16) u40 40),(R (R Z2457 u16 16) u40 40)⟩,⟨Z3276,(R Z7169 u71 71),Z3276,Z3276⟩⟩,⟨⟨Z894,Z4374,Z894,Z894⟩,⟨Z1547,Z5196,Z1547,Z1547⟩,⟨(R u120 Z2680 120),(R Z6805 u68 68),(R u120 Z2680 120),(R u120 Z2680 120)⟩,⟨Z3509,Z7325,Z3509,Z3509⟩⟩,⟨⟨Z1093,Z4524,Z1093,Z1093⟩,⟨Z1828,Z5523,Z1828,Z1828⟩,⟨(R u121 Z2935 121),(R Z6912 u70 70),(R u121 Z2935 121),(R u121 Z2935 121)⟩,⟨Z3756,Z7532,Z3756,Z3756⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3762,Z7553,(R u1 Z9 1)⟩,⟨Z1098,Z4534,Z1098,Z1098⟩,⟨(R Z1843 u40 40),(R (R Z5544 u100 100) u112 112),(R Z1843 u40 40),(R Z1843 u40 40)⟩,⟨(R u121 Z2941 121),(R (R Z6920 u70 70) u88 88),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u65 Z441 65),Z4098,(R Z7682 u88 88),(R u65 Z441 65)⟩,⟨Z1328,Z4686,Z1328,Z1328⟩,⟨Z2233,(R (R Z6062 u70 70) u98 98),Z2233,Z2233⟩,⟨Z3158,(R Z7018 u70 70),Z3158,Z3158⟩⟩,⟨⟨Z671,Z4244,Z671,Z671⟩,⟨Z1467,Z5054,Z1467,Z1467⟩,⟨Z2488,(R Z6560 u98 98),Z2488,Z2488⟩,⟨Z3291,Z7177,Z3291,Z3291⟩⟩,⟨⟨Z906,(R Z4384 u100 100),Z906,Z906⟩,⟨Z1552,(R Z5237 u100 100),Z1552,Z1552⟩,⟨(R u120 Z2691 120),(R Z6814 u68 68),(R u120 Z2691 120),(R u120 Z2691 120)⟩,⟨Z3517,(R Z7336 u88 88),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3830,(R Z7590 u98 98),(R u65 Z31 65)⟩,⟨Z1114,(R Z4570 u100 100),Z1114,Z1114⟩,⟨Z2112,Z5595,Z2112,Z2112⟩,⟨(R u121 Z2974 121),(R Z6953 u70 70),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z499,Z4136,Z7714,Z499⟩,⟨Z1358,Z4904,Z1358,Z1358⟩,⟨Z2265,(R Z6167 u71 71),Z2265,Z2265⟩,⟨Z3193,(R Z7036 u70 70),Z3193,Z3193⟩⟩,⟨⟨(R u80 Z700 80),Z4278,(R u80 Z700 80),(R u80 Z700 80)⟩,⟨Z1502,Z5088,Z1502,Z1502⟩,⟨Z2565,(R (R Z6720 u68 68) u70 70),Z2565,Z2565⟩,⟨Z3337,Z7216,Z3337,Z3337⟩⟩,⟨⟨Z935,Z4424,Z935,Z935⟩,⟨(R u91 Z1590 91),(R Z5285 u112 112),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2784,(R (R Z6843 u68 68) u98 98),Z2784,Z2784⟩,⟨Z3568,(R Z7360 u98 98),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R (R (R Z87 u68 68) u70 70) u98 98),Z3879,Z7632,(R (R (R Z87 u68 68) u70 70) u98 98)⟩,⟨Z1158,Z4610,Z1158,Z1158⟩,⟨Z2162,Z5699,Z2162,Z2162⟩,⟨(R u121 (R u91 Z3040 91) 121),(R (R Z6973 u70 70) u88 88),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R u91 Z544 91),Z4168,(R Z7753 u98 98),(R u91 Z544 91)⟩,⟨(R u91 Z1387 91),Z4932,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2341,(R Z6402 u88 88),Z2341,Z2341⟩,⟨Z3210,(R (R Z7097 u71 71) u98 98),Z3210,Z3210⟩⟩,⟨⟨(R Z749 u16 16),Z4316,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1518,Z5125,Z1518,Z1518⟩,⟨Z2621,(R Z6748 u68 68),Z2621,Z2621⟩,⟨Z3386,Z7242,Z3386,Z3386⟩⟩,⟨⟨Z1001,Z4462,Z1001,Z1001⟩,⟨(R u80 Z1635 80),Z5357,(R u80 Z1635 80),(R u80 Z1635 80)⟩,⟨(R u120 Z2841 120),(R Z6874 u68 68),(R u120 Z2841 120),(R u120 Z2841 120)⟩,⟨Z3613,Z7495,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u101 (R u65 Z238 65) 101),Z4066,(R Z7654 u88 88),(R u101 (R u65 Z238 65) 101)⟩,⟨Z1212,Z4646,Z1212,Z1212⟩,⟨Z2207,(R Z5963 u68 68),Z2207,Z2207⟩,⟨Z3102,(R Z6991 u70 70),Z3102,Z3102⟩⟩,⟨⟨(R u80 Z603 80),Z4206,Z7781,(R u80 Z603 80)⟩,⟨(R u27 Z1403 27),Z5000,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R (R Z2404 u39 39) u45 45),(R Z6489 u88 88),(R (R Z2404 u39 39) u45 45),(R (R Z2404 u39 39) u45 45)⟩,⟨Z3259,(R (R Z7131 u71 71) u98 98),Z3259,Z3259⟩⟩,⟨⟨(R u80 (R u72 Z820 72) 80),Z4348,(R u80 (R u72 Z820 72) 80),(R u80 (R u72 Z820 72) 80)⟩,⟨Z1536,Z5167,Z1536,Z1536⟩,⟨Z2656,(R Z6773 u68 68),Z2656,Z2656⟩,⟨Z3447,Z7279,Z3447,Z3447⟩⟩,⟨⟨Z1044,Z4502,Z1044,Z1044⟩,⟨(R (R Z1788 u33 33) u39 39),Z5428,(R (R Z1788 u33 33) u39 39),(R (R Z1788 u33 33) u39 39)⟩,⟨(R u57 Z2917 57),(R (R Z6898 u70 70) u71 71),(R u57 Z2917 57),(R u57 Z2917 57)⟩,⟨Z3708,Z7517,Z3708,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3780,(R Z7571 u88 88),(R u65 Z19 65)⟩,⟨Z1102,Z4546,Z1102,Z1102⟩,⟨(R u101 Z1902 101),(R Z5550 u100 100),(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨Z2946,(R Z6925 u70 70),Z2946,Z2946⟩⟩,⟨⟨Z459,Z4110,(R Z7688 u98 98),Z459⟩,⟨Z1332,Z4698,Z1332,Z1332⟩,⟨Z2237,(R Z6076 u70 70),Z2237,Z2237⟩,⟨Z3174,(R Z7023 u70 70),Z3174,Z3174⟩⟩,⟨⟨Z679,Z4252,Z679,Z679⟩,⟨Z1476,Z5062,Z1476,Z1476⟩,⟨(R u121 Z2525 121),Z6588,(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨Z3297,Z7183,Z3297,Z3297⟩⟩,⟨⟨Z920,Z4392,Z920,Z920⟩,⟨(R u27 Z1559 27),Z5244,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R u101 Z2734 101),(R (R Z6822 u68 68) u88 88),(R u101 Z2734 101),(R u101 Z2734 101)⟩,⟨Z3525,(R Z7340 u88 88),Z3525,Z3525⟩⟩⟩,⟨⟨⟨Z35,Z3859,(R Z7595 u98 98),Z35⟩,⟨Z1130,(R Z4582 u100 100),Z1130,Z1130⟩,⟨Z2132,Z5645,Z2132,Z2132⟩,⟨(R u121 Z2978 121),(R Z6958 u70 70),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z507,Z4144,Z7722,Z507⟩,⟨(R u27 Z1372 27),Z4909,(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨(R (R Z2274 u100 100) u112 112),(R Z6196 u98 98),(R (R Z2274 u100 100) u112 112),(R (R Z2274 u100 100) u112 112)⟩,⟨Z3198,(R Z7047 u71 71),Z3198,Z3198⟩⟩,⟨⟨(R u80 Z709 80),(R Z4288 u112 112),(R u80 Z709 80),(R u80 Z709 80)⟩,⟨Z1506,Z5104,Z1506,Z1506⟩,⟨Z2582,(R (R Z6725 u68 68) u70 70),Z2582,Z2582⟩,⟨Z3352,Z7226,Z3352,Z3352⟩⟩,⟨⟨(R u27 Z947 27),(R Z4432 u100 100),(R u27 Z947 27),(R u27 Z947 27)⟩,⟨(R u91 Z1597 91),(R Z5293 u112 112),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u120 Z2794 120),(R (R Z6847 u68 68) u98 98),(R u120 Z2794 120),(R u120 Z2794 120)⟩,⟨Z3574,Z7378,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3883,(R Z7638 u88 88),(R u1 Z99 1)⟩,⟨Z1170,Z4618,Z1170,Z1170⟩,⟨(R Z2167 u98 98),(R Z5765 u100 100),(R Z2167 u98 98),(R Z2167 u98 98)⟩,⟨Z3073,(R (R Z6978 u70 70) u88 88),Z3073,Z3073⟩⟩,⟨⟨(R u91 Z558 91),Z4180,(R Z7757 u98 98),(R u91 Z558 91)⟩,⟨(R u91 Z1391 91),(R Z4945 u112 112),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2348,Z6423,Z2348,Z2348⟩,⟨Z3232,(R (R (R Z7108 u71 71) u88 88) u98 98),Z3232,Z3232⟩⟩,⟨⟨(R u80 Z757 80),Z4324,(R u80 Z757 80),(R u80 Z757 80)⟩,⟨Z1522,Z5132,Z1522,Z1522⟩,⟨Z2632,(R (R Z6754 u68 68) u98 98),Z2632,Z2632⟩,⟨Z3413,(R Z7250 u98 98),Z3413,Z3413⟩⟩,⟨⟨Z1011,Z4470,Z1011,Z1011⟩,⟨(R u80 Z1651 80),Z5371,(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨(R u120 Z2887 120),(R (R Z6884 u70 70) u71 71),(R u120 Z2887 120),(R u120 Z2887 120)⟩,⟨Z3618,(R Z7501 u88 88),Z3618,Z3618⟩⟩⟩,⟨⟨⟨Z317,Z4074,(R Z7659 u88 88),Z317⟩,⟨(R (R Z1227 u8 8) u56 56),(R Z4654 u112 112),(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,⟨Z2221,(R Z6002 u68 68),Z2221,Z2221⟩,⟨(R u57 Z3112 57),(R (R Z6996 u70 70) u98 98),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z618,(R Z4214 u100 100),Z7791,Z618⟩,⟨(R u91 Z1423 91),(R Z5019 u100 100),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R (R Z2429 u103 103) u112 112),Z6507,(R (R Z2429 u103 103) u112 112),(R (R Z2429 u103 103) u112 112)⟩,⟨Z3264,(R (R Z7135 u71 71) u98 98),Z3264,Z3264⟩⟩,⟨⟨(R u1 Z849 1),Z4360,(R u1 Z849 1),(R u1 Z849 1)⟩,⟨Z1540,(R Z5175 u112 112),Z1540,Z1540⟩,⟨Z2663,(R (R Z6794 u68 68) u88 88),Z2663,Z2663⟩,⟨Z3460,(R Z7308 u88 88),Z3460,Z3460⟩⟩,⟨⟨(R (R Z1066 u5 5) u53 53),Z4510,(R (R Z1066 u5 5) u53 53),(R (R Z1066 u5 5) u53 53)⟩,⟨(R Z1815 u100 100),Z5461,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u57 Z2926 57),(R Z6903 u70 70),(R u57 Z2926 57),(R u57 Z2926 57)⟩,⟨Z3718,(R Z7522 u98 98),Z3718,Z3718⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3789,(R Z7575 u88 88),(R u65 Z23 65)⟩,⟨Z1106,(R Z4554 u100 100),Z1106,Z1106⟩,⟨(R u38 (R u37 Z1911 37) 38),Z5572,(R u38 (R u37 Z1911 37) 38),(R u38 (R u37 Z1911 37) 38)⟩,⟨(R u57 Z2950 57),(R Z6930 u70 70),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z475,Z4118,(R Z7693 u98 98),Z475⟩,⟨Z1350,Z4706,Z1350,Z1350⟩,⟨Z2241,(R Z6092 u70 70),Z2241,Z2241⟩,⟨Z3181,(R Z7027 u70 70),Z3181,Z3181⟩⟩,⟨⟨Z689,Z4260,Z689,Z689⟩,⟨Z1493,Z5068,Z1493,Z1493⟩,⟨Z2548,Z6702,Z2548,Z2548⟩,⟨(R u120 Z3305 120),(R Z7203 u88 88),(R u120 Z3305 120),(R u120 Z3305 120)⟩⟩,⟨⟨Z927,Z4400,Z927,Z927⟩,⟨(R u27 Z1566 27),(R Z5251 u112 112),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u101 Z2745 101),(R (R Z6827 u68 68) u88 88),(R u101 Z2745 101),(R u101 Z2745 101)⟩,⟨Z3545,Z7346,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3863,Z7612,(R u1 Z39 1)⟩,⟨(R (R Z1145 u70 70) u88 88),Z4590,(R (R Z1145 u70 70) u88 88),(R (R Z1145 u70 70) u88 88)⟩,⟨Z2140,(R Z5667 u100 100),Z2140,Z2140⟩,⟨(R u121 Z2982 121),(R Z6964 u70 70),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z511,(R Z4152 u100 100),(R Z7737 u98 98),Z511⟩,⟨(R u91 Z1378 91),Z4918,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u101 Z2310 101),(R Z6256 u98 98),(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨Z3202,(R Z7061 u71 71),Z3202,Z3202⟩⟩,⟨⟨(R Z722 u70 70),Z4296,(R Z722 u70 70),(R Z722 u70 70)⟩,⟨Z1510,Z5110,Z1510,Z1510⟩,⟨(R Z2591 u98 98),(R (R Z6729 u68 68) u70 70),(R Z2591 u98 98),(R Z2591 u98 98)⟩,⟨Z3372,(R Z7231 u88 88),Z3372,Z3372⟩⟩,⟨⟨(R u91 Z971 91),(R Z4442 u112 112),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1617,Z5314,Z1617,Z1617⟩,⟨Z2824,(R Z6852 u68 68),Z2824,Z2824⟩,⟨Z3579,Z7382,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4050,(R (R Z7643 u88 88) u98 98),(R u65 Z130 65)⟩,⟨(R Z1196 u88 88),Z4626,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2175,Z5793,Z2175,Z2175⟩,⟨Z3077,(R (R Z6982 u70 70) u98 98),Z3077,Z3077⟩⟩,⟨⟨(R Z586 u16 16),Z4188,(R Z7763 u98 98),(R Z586 u16 16)⟩,⟨(R u27 Z1395 27),Z4989,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R (R Z2379 u102 102) u112 112),Z6442,(R (R Z2379 u102 102) u112 112),(R (R Z2379 u102 102) u112 112)⟩,⟨Z3237,(R (R Z7117 u71 71) u88 88),Z3237,Z3237⟩⟩,⟨⟨(R u80 (R u72 Z805 72) 80),(R Z4332 u100 100),(R u80 (R u72 Z805 72) 80),(R u80 (R u72 Z805 72) 80)⟩,⟨Z1528,Z5137,Z1528,Z1528⟩,⟨Z2644,(R Z6759 u68 68),Z2644,Z2644⟩,⟨Z3433,(R Z7254 u98 98),Z3433,Z3433⟩⟩,⟨⟨Z1019,Z4478,Z1019,Z1019⟩,⟨(R u101 (R u65 Z1704 65) 101),(R Z5397 u112 112),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R u120 (R u104 Z2893 104) 120),(R (R (R Z6889 u70 70) u71 71) u88 88),(R u120 (R u104 Z2893 104) 120),(R u120 (R u104 Z2893 104) 120)⟩,⟨Z3633,(R Z7507 u88 88),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R (R Z326 u5 5) u39 39),(R Z4082 u100 100),(R Z7670 u88 88),(R (R Z326 u5 5) u39 39)⟩,⟨(R u57 (R u27 Z1269 27) 57),(R Z4666 u112 112),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨Z2225,(R (R Z6032 u70 70) u71 71),Z2225,Z2225⟩,⟨(R u121 Z3137 121),(R (R Z7000 u70 70) u98 98),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨(R (R Z642 u5 5) u45 45),Z4222,Z7824,(R (R Z642 u5 5) u45 45)⟩,⟨(R u91 Z1427 91),Z5027,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2438,(R Z6543 u98 98),Z2438,Z2438⟩,⟨Z3270,(R Z7152 u71 71),Z3270,Z3270⟩⟩,⟨⟨(R u65 Z868 65),Z4368,(R u65 Z868 65),(R u65 Z868 65)⟩,⟨Z1544,Z5185,Z1544,Z1544⟩,⟨(R u120 Z2674 120),(R Z6801 u68 68),(R u120 Z2674 120),(R u120 Z2674 120)⟩,⟨Z3489,Z7319,Z3489,Z3489⟩⟩,⟨⟨Z1089,Z4518,Z1089,Z1089⟩,⟨Z1822,Z5507,Z1822,Z1822⟩,⟨(R u121 Z2932 121),(R Z6908 u70 70),(R u121 Z2932 121),(R u121 Z2932 121)⟩,⟨Z3724,(R Z7527 u98 98),Z3724,Z3724⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3818,Z7585,(R u65 Z27 65)⟩,⟨Z1110,(R (R Z4562 u100 100) u112 112),Z1110,Z1110⟩,⟨(R u38 (R u37 Z1915 37) 38),Z5589,(R u38 (R u37 Z1915 37) 38),(R u38 (R u37 Z1915 37) 38)⟩,⟨(R u57 Z2954 57),(R Z6948 u70 70),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z488,Z4126,Z7699,Z488⟩,⟨Z1354,Z4726,Z1354,Z1354⟩,⟨Z2249,(R (R Z6122 u71 71) u88 88),Z2249,Z2249⟩,⟨Z3186,(R Z7032 u70 70),Z3186,Z3186⟩⟩,⟨⟨(R Z694 u16 16),Z4270,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1498,Z5075,Z1498,Z1498⟩,⟨Z2557,(R (R Z6715 u68 68) u70 70),Z2557,Z2557⟩,⟨Z3325,Z7209,Z3325,Z3325⟩⟩,⟨⟨Z931,Z4414,Z931,Z931⟩,⟨(R u91 Z1580 91),Z5256,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2771,(R Z6835 u68 68),Z2771,Z2771⟩,⟨Z3551,(R Z7356 u98 98),Z3551,Z3551⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3873,Z7616,(R u1 Z43 1)⟩,⟨Z1149,Z4598,Z1149,Z1149⟩,⟨Z2150,(R Z5688 u112 112),Z2150,Z2150⟩,⟨(R u57 (R u27 Z3014 27) 57),(R Z6969 u70 70),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨(R u27 Z524 27),Z4160,(R Z7749 u98 98),(R u27 Z524 27)⟩,⟨(R u91 Z1382 91),Z4925,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u101 Z2317 101),(R Z6354 u88 88),(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨Z3206,(R Z7082 u71 71),Z3206,Z3206⟩⟩,⟨⟨Z739,Z4308,Z739,Z739⟩,⟨Z1514,Z5119,Z1514,Z1514⟩,⟨Z2600,(R (R (R Z6738 u68 68) u71 71) u98 98),Z2600,Z2600⟩,⟨Z3378,(R Z7235 u88 88),Z3378,Z3378⟩⟩,⟨⟨Z985,Z4450,Z985,Z985⟩,⟨(R Z1629 u16 16),Z5339,(R Z1629 u16 16),(R Z1629 u16 16)⟩,⟨(R (R Z2831 u39 39) u56 56),(R Z6865 u68 68),(R (R Z2831 u39 39) u56 56),(R (R Z2831 u39 39) u56 56)⟩,⟨Z3595,(R Z7489 u88 88),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R Z163 u8 8),Z4058,(R (R Z7648 u88 88) u98 98),(R Z163 u8 8)⟩,⟨(R Z1200 u71 71),Z4638,(R Z1200 u71 71),(R Z1200 u71 71)⟩,⟨Z2198,(R Z5850 u112 112),Z2198,Z2198⟩,⟨Z3098,(R Z6987 u70 70),Z3098,Z3098⟩⟩,⟨⟨(R Z590 u16 16),Z4198,(R Z7767 u98 98),(R Z590 u16 16)⟩,⟨(R u27 Z1399 27),(R Z4995 u112 112),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2388,(R Z6471 u88 88),Z2388,Z2388⟩,⟨Z3245,(R Z7126 u71 71),Z3245,Z3245⟩⟩,⟨⟨(R u80 (R u72 Z811 72) 80),Z4340,(R u80 (R u72 Z811 72) 80),(R u80 (R u72 Z811 72) 80)⟩,⟨Z1532,(R Z5152 u100 100),Z1532,Z1532⟩,⟨Z2649,(R (R Z6767 u68 68) u88 88),Z2649,Z2649⟩,⟨Z3439,Z7272,Z3439,Z3439⟩⟩,⟨⟨(R (R Z1038 u68 68) u88 88),(R Z4488 u112 112),(R (R Z1038 u68 68) u88 88),(R (R Z1038 u68 68) u88 88)⟩,⟨Z1728,Z5415,Z1728,Z1728⟩,⟨(R u120 (R u104 Z2902 104) 120),(R (R Z6894 u70 70) u71 71),(R u120 (R u104 Z2902 104) 120),(R u120 (R u104 Z2902 104) 120)⟩,⟨Z3647,(R Z7512 u98 98),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u1 Z417 1),Z4090,(R Z7674 u88 88),(R u1 Z417 1)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z4674,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2229,(R (R Z6053 u70 70) u88 88),Z2229,Z2229⟩,⟨(R u121 Z3144 121),(R Z7006 u70 70),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z666,Z4230,Z7831,Z666⟩,⟨Z1447,(R Z5036 u112 112),Z1447,Z1447⟩,⟨(R Z2458 u16 16),(R Z6554 u98 98),(R Z2458 u16 16),(R Z2458 u16 16)⟩,⟨Z3277,(R Z7172 u71 71),Z3277,Z3277⟩⟩,⟨⟨Z896,Z4376,Z896,Z896⟩,⟨Z1548,(R Z5201 u112 112),Z1548,Z1548⟩,⟨Z2682,(R (R Z6806 u68 68) u88 88),Z2682,Z2682⟩,⟨Z3510,Z7326,Z3510,Z3510⟩⟩,⟨⟨Z1094,(R Z4526 u112 112),Z1094,Z1094⟩,⟨Z1832,(R Z5525 u112 112),Z1832,Z1832⟩,⟨(R u121 Z2937 121),(R Z6913 u70 70),(R u121 Z2937 121),(R u121 Z2937 121)⟩,⟨Z3757,Z7546,Z3757,Z3757⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33297 ok33297)
