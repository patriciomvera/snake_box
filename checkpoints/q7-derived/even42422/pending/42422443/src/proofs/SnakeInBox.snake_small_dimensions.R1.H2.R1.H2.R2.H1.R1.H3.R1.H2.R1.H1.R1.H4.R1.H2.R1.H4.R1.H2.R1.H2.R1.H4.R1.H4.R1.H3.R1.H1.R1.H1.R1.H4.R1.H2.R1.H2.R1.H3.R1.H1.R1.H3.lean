import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1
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
private def s29579 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3391829) (lf 57349) (lf 57349)) (node (lf 3288670217) (lf 1080958478769815576) (lf 3288670217) (lf 3288670217)) (node (lf 1728707) (lf 8117288045344570212364) (lf 1728707) (lf 1728707)) (lf 69826438324271)) (node (node (lf 96766755176584) (lf 123158389719136) (lf 96766755176584) (lf 96766755176584)) (node (lf 97318524493969) (lf 1135039062794535012) (lf 97318524493969) (lf 97318524493969)) (node (lf 64327672045637) (lf 8117414153830718210074) (lf 64327672045637) (lf 64327672045637)) (lf 2089207)) (node (node (lf 85232590957988797898440714) (lf 1026927928967725100) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 12416622761) (lf 1112492472791433248) (lf 12416622761) (lf 12416622761)) (node (lf 12839492374438441861148) (lf 999895880608383024) (lf 12839492374438441861148) (lf 12839492374438441861148)) (lf 141304358985919)) (node (node (lf 8191210140627843104918) (lf 1144037463741677664) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 7084401006900703232156) (lf 135805658841168) (lf 7084401006900703232156) (lf 7084401006900703232156)) (lf 7315693637) (lf 3326223))) (node (node (node (lf 1006706695) (lf 3490145) (lf 1006706695) (lf 1006706695)) (node (lf 33538393350157) (lf 7084324429206577840156) (lf 33538393350157) (lf 33538393350157)) (node (lf 581641) (lf 1071933684510670860) (lf 581641) (lf 581641)) (lf 141303419363565)) (node (node (lf 14295474329) (lf 131954482806808) (lf 14295474329) (lf 14295474329)) (node (lf 8855234388183685070992) (lf 135798813491208) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 1761367) (lf 1071941381092147226) (lf 1761367) (lf 1761367)) (lf 16980598971)) (node (node (lf 51131384569883) (lf 878307492533633076) (lf 51131384569883) (lf 51131384569883)) (node (lf 105016045559963) (lf 98418102501424) (lf 105016045559963) (lf 105016045559963)) (node (lf 53332690001951) (lf 990895278289190972) (lf 53332690001951) (lf 53332690001951)) (lf 70927023611969)) (node (node (lf 10625756967207516225560) (lf 1144050657881211000) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 8523341855) (lf 7231817306008113594376) (lf 8523341855) (lf 8523341855)) (lf 1108016365720846502) (lf 3326241))) (node (node (node (lf 83572548509830) (lf 3424627) (lf 83572548509830) (lf 83572548509830)) (node (lf 12685025453) (lf 1117024659453181980) (lf 12685025453) (lf 12685025453)) (node (lf 1925327) (lf 96761721257998) (lf 1925327) (lf 1925327)) (lf 2023651)) (node (node (lf 14429642899) (lf 1144021518205829148) (lf 14429642899) (lf 14429642899)) (node (lf 1515701) (lf 135799081926668) (lf 1515701) (lf 1515701)) (node (lf 16711950489) (lf 8117450185926272122912) (lf 16711950489) (lf 16711950489)) (lf 114852675792886373586534460)) (node (node (lf 10805813389) (lf 1135014320964337722) (lf 10805813389) (lf 10805813389)) (node (lf 68723570860061) (lf 135802840023108) (lf 68723570860061) (lf 68723570860061)) (node (lf 9371954918370892693662) (lf 8191345268403510935620) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 141304224751841)) (node (node (lf 106113677861009) (lf 774711504548495400) (lf 106113677861009) (lf 106113677861009)) (node (lf 35738221944865) (lf 846751502105542664) (lf 35738221944865) (lf 35738221944865)) (lf 7449960547) (lf 3506487))) (node (node (node (lf 94568470151309) (lf 3383707) (lf 94568470151309) (lf 94568470151309)) (node (lf 11879702695) (lf 9150422825756193669166) (lf 11879702695) (lf 11879702695)) (node (lf 5436465167) (lf 120952453726222) (lf 5436465167) (lf 5436465167)) (lf 16980582645)) (node (node (lf 10805780617) (lf 878296496611885096) (lf 10805780617) (lf 10805780617)) (node (lf 1564823) (lf 16576462862) (lf 1564823) (lf 1564823)) (node (lf 14832853147) (lf 9445732852826087604256) (lf 14832853147) (lf 14832853147)) (lf 139104127525053)) (node (node (lf 34636831121423) (lf 131955624009812) (lf 34636831121423) (lf 34636831121423)) (node (lf 139101174472891) (lf 135804584968262) (lf 139101174472891) (lf 139101174472891)) (node (lf 15101321437) (lf 1071986461069115462) (lf 15101321437) (lf 15101321437)) (lf 3514795)) (node (node (lf 15302295720) (lf 131954281414720) (lf 15302295720) (lf 15302295720)) (node (lf 141300197728417) (lf 1152996279988125704) (lf 141300197728417) (lf 141300197728417)) (lf 1639370194860933164) (lf 3522881)))) (node (node (node (node (lf 90119) (lf 3178845) (lf 90119) (lf 90119)) (node (lf 12416589993) (lf 9372080980121890029592) (lf 12416589993) (lf 12416589993)) (node (lf 11953940565910645915652) (lf 7231970430594467725324) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 13503584176538449985582)) (node (node (lf 1204243) (lf 16107307075) (lf 1204243) (lf 1204243)) (node (lf 132503030849681) (lf 1144050660901109880) (lf 132503030849681) (lf 132503030849681)) (node (lf 14295916741) (lf 8191237158922709663770) (lf 14295916741) (lf 14295916741)) (lf 13872528070710259515448)) (node (node (lf 120409073901723) (lf 1116999921515298860) (lf 120409073901723) (lf 120409073901723)) (node (lf 12953526425) (lf 135800424103968) (lf 12953526425) (lf 12953526425)) (node (lf 123709890928797) (lf 882808885755805756) (lf 123709890928797) (lf 123709890928797)) (lf 140203773386943)) (node (node (lf 1318945) (lf 1135032463510175844) (lf 1318945) (lf 1318945)) (node (lf 9298010295745849426076) (lf 1112511168515915868) (lf 9298010295745849426076) (lf 9298010295745849426076)) (lf 134706081079493) (lf 3490073))) (node (node (node (lf 4764852231) (lf 3178861) (lf 4764852231) (lf 4764852231)) (node (lf 1351139265060642828) (lf 1080962877084827676) (lf 1351139265060642828) (lf 1351139265060642828)) (node (lf 663561) (lf 1062926485121794060) (lf 663561) (lf 663561)) (lf 140753663541484)) (node (node (lf 116558702772370) (lf 878296495806578716) (lf 116558702772370) (lf 116558702772370)) (node (lf 417827) (lf 806229005090111500) (lf 417827) (lf 417827)) (node (lf 12618104422856248573974) (lf 8707863086577828479002) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 9372081034554964132026)) (node (node (lf 51131384569869) (lf 1035935128759353396) (lf 51131384569869) (lf 51131384569869)) (node (lf 138001394393243) (lf 103366106071100) (lf 138001394393243) (lf 138001394393243)) (node (lf 105784551419033653416149022) (lf 1153024867290447932) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 70926620958785)) (node (node (lf 88521357598865) (lf 864776900026302492) (lf 88521357598865) (lf 88521357598865)) (node (lf 17114341567) (lf 8191047997842755108872) (lf 17114341567) (lf 17114341567)) (lf 991335) (lf 3178801))) (node (node (node (lf 106507) (lf 3408249) (lf 106507) (lf 106507)) (node (lf 130304812916909) (lf 1080958479172468766) (lf 130304812916909) (lf 130304812916909)) (node (lf 1053962173398220994) (lf 103359462211598) (lf 1053962173398220994) (lf 1053962173398220994)) (lf 1859795)) (node (node (lf 7895918115861830975622) (lf 878304192522305566) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 2007221) (lf 1112511163147206668) (lf 2007221) (lf 2007221)) (node (lf 136353804877976) (lf 990879885126320160) (lf 136353804877976) (lf 136353804877976)) (lf 139105067180253)) (node (node (lf 121506840682637) (lf 1008913531800387648) (lf 121506840682637) (lf 121506840682637)) (node (lf 68723839311917) (lf 1062957276212330564) (lf 68723839311917) (lf 68723839311917)) (node (lf 70925010329693) (lf 120952453726278) (lf 70925010329693) (lf 70925010329693)) (lf 141304224555201)) (node (node (lf 7084274890716363292816) (lf 1144006673993547816) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 96716463925156082222497824) (lf 8707745983091911983112) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (lf 16846266603) (lf 3440955))) (node (node (node (lf 112161730035853) (lf 3211649) (lf 112161730035853) (lf 112161730035853)) (node (lf 16040583343) (lf 1080987068756918336) (lf 16040583343) (lf 16040583343)) (node (lf 6375989263) (lf 140746078945294) (lf 6375989263) (lf 6375989263)) (lf 16980549861)) (node (node (lf 1253513) (lf 1008913530189774888) (lf 1253513) (lf 1253513)) (node (lf 2023575) (lf 120958292295694) (lf 2023575) (lf 2023575)) (node (lf 14698569883) (lf 882802288686039088) (lf 14698569883) (lf 14698569883)) (lf 9445872513899808129212)) (node (node (lf 52228882915343) (lf 1008923977362178134) (lf 52228882915343) (lf 52228882915343)) (node (lf 103916399599773) (lf 120952453726259) (lf 103916399599773) (lf 103916399599773)) (node (lf 15101321377) (lf 1062970465587003472) (lf 15101321377) (lf 15101321377)) (lf 3227913)) (node (node (lf 3154452519) (lf 1026943870007279712) (lf 3154452519) (lf 3154452519)) (node (lf 141300197630113) (lf 5903651734897633214476) (lf 141300197630113) (lf 141300197630113)) (lf 139104396091621) (lf 3342661)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3342685) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 828759099802173576) (lf 1080950782456741916) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 1026937276964839618) (lf 882782497476739084) (lf 1026937276964839618) (lf 1026937276964839618)) (lf 132507192058031)) (node (node (lf 1269907) (lf 139651064135806) (lf 1269907) (lf 1269907)) (node (lf 106114751766673) (lf 1112473779482869768) (lf 106114751766673) (lf 106114751766673)) (node (lf 14832804037) (lf 990876586591436826) (lf 14832804037) (lf 14832804037)) (lf 2056315)) (node (node (lf 981886983818403986) (lf 878307492130979886) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 16711622809) (lf 1112518861070893088) (lf 16711622809) (lf 16711622809)) (node (lf 9298167940976811344076) (lf 8781532987974186729532) (lf 9298167940976811344076) (lf 9298167940976811344076)) (lf 9445881518900173848766)) (node (node (lf 35736342749209) (lf 1135033563021803622) (lf 35736342749209) (lf 35736342749209)) (node (lf 4362592303) (lf 630578719320277000) (lf 4362592303) (lf 4362592303)) (lf 1099008066820260036) (lf 3277083))) (node (node (node (lf 1122313) (lf 3342701) (lf 1122313) (lf 1122313)) (node (lf 11879686285) (lf 1080981568782778396) (lf 11879686285) (lf 11879686285)) (node (lf 876635) (lf 882790193923571726) (lf 876635) (lf 876635)) (lf 1007733)) (node (node (lf 2080579607) (lf 878307490923020316) (lf 2080579607) (lf 2080579607)) (node (lf 1466515) (lf 1112492471449255948) (lf 1466515) (lf 1466515)) (node (lf 15101255893) (lf 8707655924293503942688) (lf 15101255893) (lf 15101255893)) (lf 70926889492573)) (node (node (lf 103914654638235) (lf 1144021519816441908) (lf 103914654638235) (lf 103914654638235)) (node (lf 9224227824150620029082) (lf 135802303152188) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 140202833862815) (lf 1062957271447289924) (lf 140202833862815) (lf 140202833862815)) (lf 141304359002353)) (node (node (lf 123705863954577) (lf 810734804009386014) (lf 123705863954577) (lf 123705863954577)) (node (lf 12819226783) (lf 720650711867850760) (lf 12819226783) (lf 12819226783)) (lf 8120999977) (lf 3375413))) (node (node (node (lf 1206980094170578948) (lf 3539321) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 15906218125) (lf 1080989266169593896) (lf 15906218125) (lf 15906218125)) (node (lf 15906611405) (lf 999906875724562446) (lf 15906611405) (lf 15906611405)) (lf 8389599349)) (node (node (lf 1261038684137005078) (lf 1008913529518686238) (lf 1261038684137005078) (lf 1261038684137005078)) (node (lf 1515699) (lf 1153019920293822476) (lf 1515699) (lf 1515699)) (node (lf 6376104027) (lf 999887084515360800) (lf 6376104027) (lf 6376104027)) (lf 141304224719069)) (node (node (lf 14832607389) (lf 131954483134528) (lf 14832607389) (lf 14832607389)) (node (lf 68723570745373) (lf 5369282611) (lf 68723570745373) (lf 68723570745373)) (node (lf 70925010329633) (lf 140746078945350) (lf 70925010329633) (lf 70925010329633)) (lf 141303419248833)) (node (node (lf 8265006124671624741008) (lf 1035922481959714860) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 96718788228421268019740704) (lf 999873890375745544) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (lf 1958123) (lf 3277117))) (node (node (node (lf 9961593105863866925062) (lf 107213659177000) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 35737416622121) (lf 1144046259633373248) (lf 35737416622121) (lf 35737416622121)) (node (lf 6510223439) (lf 720660608143589402) (lf 6510223439) (lf 6510223439)) (lf 16443547829)) (node (node (lf 12416458905) (lf 1116999921246863400) (lf 12416458905) (lf 12416458905)) (node (lf 3825639449) (lf 846775146571595802) (lf 3825639449) (lf 3825639449)) (node (lf 68725718605909) (lf 8707746005082144538672) (lf 68725718605909) (lf 68725718605909)) (lf 70927023726687)) (node (node (lf 105014166282395) (lf 1144031966183538774) (lf 105014166282395) (lf 105014166282395)) (node (lf 139101174472885) (lf 122057803939920) (lf 139101174472885) (lf 139101174472885)) (node (lf 141302345474209) (lf 1071978764487606352) (lf 141302345474209) (lf 141302345474209)) (lf 3260685)) (node (node (lf 15503532199) (lf 1135032460087623780) (lf 15503532199) (lf 15503532199)) (node (lf 9445602264933595480224) (lf 693631313797922828) (lf 9445602264933595480224) (lf 9445602264933595480224)) (lf 139104127590573) (lf 3195211)))) (node (node (node (node (lf 13020315782) (lf 3318163) (lf 13020315782) (lf 13020315782)) (node (lf 128655344124076) (lf 8412471988117571960860) (lf 128655344124076) (lf 128655344124076)) (node (lf 581701) (lf 76971183226892) (lf 581701) (lf 581701)) (lf 9372026984762366017742)) (node (node (lf 14161240211) (lf 954870333587488792) (lf 14161240211) (lf 14161240211)) (node (lf 132504104607913) (lf 74771488727048) (lf 132504104607913) (lf 132504104607913)) (node (lf 2007253) (lf 1153006175592693786) (lf 2007253) (lf 2007253)) (lf 8523833403)) (node (node (lf 33537319477275) (lf 131954482987054) (lf 33537319477275) (lf 33537319477275)) (node (lf 11585104751533025091634) (lf 882802291974373424) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 9298154428528259072156) (lf 999902477678067772) (lf 9298154428528259072156) (lf 9298154428528259072156)) (lf 70927023841377)) (node (node (lf 53330676293661) (lf 138554572243011) (lf 53330676293661) (lf 53330676293661)) (node (lf 4228341791) (lf 74772159512584) (lf 4228341791) (lf 4228341791)) (lf 135255904018658) (lf 3490079))) (node (node (node (lf 92918464454791) (lf 3309935) (lf 92918464454791) (lf 92918464454791)) (node (lf 1941677) (lf 1080989265364287516) (lf 1941677) (lf 1941677)) (node (lf 1794253) (lf 882793492458504206) (lf 1794253) (lf 1794253)) (lf 2007267)) (node (node (lf 10671562903) (lf 131951864864796) (lf 10671562903) (lf 10671562903)) (node (lf 1387172460663054386) (lf 135799081844748) (lf 1387172460663054386) (lf 1387172460663054386)) (node (lf 16711868569) (lf 8117414157129253093408) (lf 16711868569) (lf 16711868569)) (lf 68726792364093)) (node (node (lf 14832345243) (lf 1008913531397734458) (lf 14832345243) (lf 14832345243)) (node (lf 35738222026781) (lf 107764152582212) (lf 35738222026781) (lf 35738222026781)) (node (lf 9371954918371161194702) (lf 999906875724660804) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 141304358969537)) (node (node (lf 123705863938201) (lf 1008893187614048286) (lf 123705863938201) (lf 123705863938201)) (node (lf 35738356260913) (lf 792708305905909768) (lf 35738356260913) (lf 35738356260913)) (lf 1925227) (lf 3522869))) (node (node (node (lf 95118293082253) (lf 3416479) (lf 95118293082253) (lf 95118293082253)) (node (lf 34637904994319) (lf 1080969475228434476) (lf 34637904994319) (lf 34637904994319)) (node (lf 1695823) (lf 122052099489806) (lf 1695823) (lf 1695823)) (lf 8389566549)) (node (node (lf 10805780631) (lf 131954482855966) (lf 10805780631) (lf 10805780631)) (node (lf 1564851) (lf 135802302988302) (lf 1564851) (lf 1564851)) (node (lf 6376087579) (lf 8191345248612301635616) (lf 6376087579) (lf 6376087579)) (lf 141304224522429)) (node (node (lf 18144022454287) (lf 963886881576763476) (lf 18144022454287) (lf 18144022454287)) (node (lf 95509714830349899516968988) (lf 120952453644339) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 70925010214945) (lf 1153042459476590662) (lf 70925010214945) (lf 70925010214945)) (lf 9482770504547611443392)) (node (node (lf 15369412777) (lf 131953476108340) (lf 15369412777) (lf 15369412777)) (node (lf 106115691323553) (lf 990866690986868744) (lf 106115691323553) (lf 106115691323553)) (lf 68726792478821) (lf 3375425))) (node (node (node (lf 97316510998665) (lf 107214867136570) (lf 97316510998665) (lf 97316510998665)) (node (lf 1369129474381414440) (lf 1117024664016584800) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 14430134419) (lf 792718202181648410) (lf 14430134419) (lf 14430134419)) (lf 1040503)) (node (node (lf 32437673615379) (lf 878304193461829676) (lf 32437673615379) (lf 32437673615379)) (node (lf 8120705081) (lf 135800021450778) (lf 8120705081) (lf 8120705081)) (node (lf 68725987057693) (lf 1062946276331012144) (lf 68725987057693) (lf 68725987057693)) (lf 115457138711704186634616894)) (node (node (lf 122606218076311) (lf 131956428505155) (lf 122606218076311) (lf 122606218076311)) (node (lf 103915996946589) (lf 135805524607056) (lf 103915996946589) (lf 103915996946589)) (node (lf 15772459235) (lf 1153052355081388112) (lf 15772459235) (lf 15772459235)) (lf 3211535)) (node (node (lf 1035923583082487942) (lf 139654084034686) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 581699) (lf 6936696424625011425292) (lf 581699) (lf 581699)) (lf 9298240007368015970476) (lf 3178833))))) (node (node (node (node (node (lf 90117) (lf 3490133) (lf 90117) (lf 90117)) (node (lf 11879653543) (lf 1080981568514342936) (lf 11879653543) (lf 11879653543)) (node (lf 1859779) (lf 7231916387398939181068) (lf 1859779) (lf 1859779)) (lf 69826438291503)) (node (node (lf 96767761850508) (lf 125357412974692) (lf 96767761850508) (lf 96767761850508)) (node (lf 132503030849705) (lf 1117024664419237990) (lf 132503030849705) (lf 132503030849705)) (node (lf 12544308438262509879364) (lf 882790194058133530) (lf 12544308438262509879364) (lf 12544308438262509879364)) (lf 2023655)) (node (node (lf 85232590957989897410068490) (lf 1035935128222482476) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 12416622745) (lf 882803943993278496) (lf 12416622745) (lf 12416622745)) (node (lf 12839492372788973043740) (lf 1062946276331094064) (lf 12839492372788973043740) (lf 12839492372788973043740)) (lf 141304358887647)) (node (node (lf 999903581619609754) (lf 1035953271707844708) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 9298023808194401697964) (lf 140749501890640) (lf 9298023808194401697964) (lf 9298023808194401697964)) (lf 130307497681093) (lf 3375385))) (node (node (node (lf 4764803079) (lf 3514795) (lf 4764803079) (lf 4764803079)) (node (lf 59927477755949) (lf 8264916049926136627228) (lf 59927477755949) (lf 59927477755949)) (node (lf 663621) (lf 1152998479011299340) (lf 663621) (lf 663621)) (lf 132507192107185)) (node (node (lf 14295670937) (lf 1116999920173121560) (lf 14295670937) (lf 14295670937)) (node (lf 8855301943827363070096) (lf 990890333439754248) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 52232641470535) (lf 1153006175592775706) (lf 52232641470535) (lf 52232641470535)) (lf 17114816731)) (node (node (lf 33537319477261) (lf 954870335466537012) (lf 33537319477261) (lf 33537319477261)) (node (lf 138001528627387) (lf 135801497845808) (lf 138001528627387) (lf 138001528627387)) (node (lf 69825498701855) (lf 999902477678149692) (lf 69825498701855) (lf 69825498701855)) (lf 70926889590881)) (node (node (lf 88521357631633) (lf 1144052856904466556) (lf 88521357631633) (lf 88521357631633)) (node (lf 12953575611) (lf 693629114103578632) (lf 12953575611) (lf 12953575611)) (lf 8121016421) (lf 3440941))) (node (node (node (lf 92368641532038) (lf 3539315) (lf 92368641532038) (lf 92368641532038)) (node (lf 11879686285) (lf 1135039057962696732) (lf 11879686285) (lf 11879686285)) (node (lf 1794243) (lf 96762392346638) (lf 1794243) (lf 1794243)) (lf 2056419)) (node (node (lf 10671546503) (lf 878296495940796446) (lf 10671546503) (lf 10671546503)) (node (lf 1548469) (lf 990890333708189708) (lf 1548469) (lf 1548469)) (node (lf 136354475983060) (lf 8191237162221244547104) (lf 136354475983060) (lf 136354475983060)) (lf 141304224768237)) (node (node (lf 12684894365) (lf 1144021520219095098) (lf 12684894365) (lf 12684894365)) (node (lf 35738221977645) (lf 990899682174271556) (lf 35738221977645) (lf 35738221977645)) (node (lf 9371950412022486253726) (lf 8707854102468317904964) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 141304224751809)) (node (node (lf 123705863905425) (lf 131952670801960) (lf 123705863905425) (lf 123705863905425)) (node (lf 70922862567473) (lf 882780298453483528) (lf 70922862567473) (lf 70922862567473)) (lf 8255299691) (lf 3522871))) (node (node (node (lf 112160656195725) (lf 3408255) (lf 112160656195725) (lf 112160656195725)) (node (lf 12819243183) (lf 8412580087702768582708) (lf 12819243183) (lf 12819243183)) (node (lf 6375989319) (lf 122052099571726) (lf 6375989319) (lf 6375989319)) (lf 16712114405)) (node (node (lf 12416458905) (lf 878300894658461736) (lf 12416458905) (lf 12416458905)) (node (lf 2023615) (lf 5369126926) (lf 2023615) (lf 2023615)) (node (lf 14967070931) (lf 7231970450385677025328) (lf 14967070931) (lf 14967070931)) (lf 9445872513900345131228)) (node (node (lf 52229017165839) (lf 1117009268907638868) (lf 52229017165839) (lf 52229017165839)) (node (lf 103916399665325) (lf 129754385449030) (lf 103916399665325) (lf 103916399665325)) (node (lf 141302345490653) (lf 1153051255569743942) (lf 141302345490653) (lf 141302345490653)) (lf 3547567)) (node (node (lf 15302295724) (lf 1135012668878323776) (lf 15302295724) (lf 15302295724)) (node (lf 106115288670369) (lf 8707854069482969071624) (lf 106115288670369) (lf 106115288670369)) (lf 1639378441399517228) (lf 3547567)))) (node (node (node (node (lf 155655) (lf 3195229) (lf 155655) (lf 155655)) (node (lf 11879653513) (lf 6346391615862070296604) (lf 11879653513) (lf 11879653513)) (node (lf 116561924366530) (lf 846753700457709580) (lf 116561924366530) (lf 116561924366530)) (lf 13503584176538181550126)) (node (node (lf 1812127763) (lf 16107724944) (lf 1812127763) (lf 1812127763)) (node (lf 106114751766697) (lf 1144052859924365436) (lf 106114751766697) (lf 106114751766697)) (node (lf 1745107) (lf 8707745992987516633114) (lf 1745107) (lf 1745107)) (lf 17249018101)) (node (node (lf 837756402579759250) (lf 1135014320024813612) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 16711688377) (lf 1112510064977739808) (lf 16711688377) (lf 16711688377)) (node (lf 139103322218653) (lf 882808886426894396) (lf 139103322218653) (lf 139103322218653)) (lf 9445881521099734106334)) (node (node (lf 18144022470681) (lf 1144039662764933220) (lf 18144022470681) (lf 18144022470681)) (node (lf 9298023808193998979228) (lf 1071977669606621276) (lf 9298023808193998979228) (lf 9298023808193998979228)) (lf 16443613413) (lf 3522841))) (node (node (node (lf 10134560903) (lf 3195245) (lf 10134560903) (lf 10134560903)) (node (lf 11068532865974057410572) (lf 1080966175619760156) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 745551) (lf 1071933684510752780) (lf 745551) (lf 745551)) (lf 132507124990128)) (node (node (lf 116560313385106) (lf 878297595318222876) (lf 116560313385106) (lf 116560313385106)) (node (lf 417811) (lf 806232303625043980) (lf 417811) (lf 417811)) (node (lf 14967038163) (lf 7231916398394055458848) (lf 14967038163) (lf 14967038163)) (lf 2072701)) (node (node (lf 10478164998020239958042) (lf 131954483036212) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 12819325083) (lf 103359462211635) (lf 12819325083) (lf 12819325083)) (node (lf 105785658228184424664121374) (lf 107757508804676) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 14167680482238421270592)) (node (node (lf 106113677910169) (lf 131951865495580) (lf 106113677910169) (lf 106113677910169)) (node (lf 12819325103) (lf 8707556831907562078216) (lf 12819325103) (lf 12819325103)) (lf 8121016361) (lf 3211569))) (node (node (node (lf 122891) (lf 3424633) (lf 122891) (lf 122891)) (node (lf 130304007577741) (lf 9297933719155262193694) (lf 130304007577741) (lf 130304007577741)) (node (lf 14832738501) (lf 107756837699598) (lf 14832738501) (lf 14832738501)) (lf 1859763)) (node (node (lf 1253401) (lf 878307491057238046) (lf 1253401) (lf 1253401)) (node (lf 516153) (lf 1062947927746248716) (lf 516153) (lf 516153)) (node (lf 136354475983000) (lf 1062937480237989920) (lf 136354475983000) (lf 136354475983000)) (lf 139105067180221)) (node (node (lf 121508719763613) (lf 1026927930309902400) (lf 121508719763613) (lf 121508719763613)) (node (lf 68723839311901) (lf 1071964475467087940) (lf 68723839311901) (lf 68723839311901)) (node (lf 53332690051105) (lf 122052099571782) (lf 53332690051105) (lf 53332690051105)) (lf 141303956250849)) (node (node (lf 8264866511433774596240) (lf 783720902826508332) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 96718788228421268288241712) (lf 9445615746041636225032) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (lf 1941739) (lf 3473723))) (node (node (node (lf 43433863667727) (lf 107212585435160) (lf 43433863667727) (lf 43433863667727)) (node (lf 1071961176731410598) (lf 9298167925027583557696) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 7449731087) (lf 6936696432321592819738) (lf 7449731087) (lf 7449731087)) (lf 16980549845)) (node (node (lf 1515673) (lf 1026927928699289640) (lf 1515673) (lf 1515673)) (node (lf 9076653869361316282518) (lf 135804450734094) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 16846119067) (lf 882802289357127728) (lf 16846119067) (lf 16846119067)) (lf 9335178535360133824700)) (node (node (lf 86441664369572614550798358) (lf 1026938375871692886) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 139100906021021) (lf 120958292295760) (lf 139100906021021) (lf 139100906021021)) (node (lf 141302345490593) (lf 1071977664975962192) (lf 141302345490593) (lf 141302345490593)) (lf 3178765)) (node (node (lf 6912548903) (lf 131956428898400) (lf 6912548903) (lf 6912548903)) (node (lf 7121298999747529801888) (lf 6936669403027247153164) (lf 7121298999747529801888) (lf 7121298999747529801888)) (lf 132507057823917) (lf 3162439)))) (node (node (node (node (lf 1204359) (lf 3162463) (lf 1204359) (lf 1204359)) (node (lf 12550791341) (lf 9150296715071022415900) (lf 12550791341) (lf 12550791341)) (node (lf 6912925767) (lf 882782498147827724) (lf 6912925767) (lf 6912925767)) (lf 140203907735759)) (node (node (lf 1728659) (lf 878287699444989976) (lf 1728659) (lf 1728659)) (node (lf 132504104607917) (lf 806232303356608520) (lf 132504104607917) (lf 132504104607917)) (node (lf 1810645) (lf 999883785980395546) (lf 1810645) (lf 1810645)) (lf 8523849851)) (node (node (lf 981886983952621714) (lf 954870335063883822) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 9150449853405299277976) (lf 1071955128343183392) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 8265136760400524181660) (lf 9445615774628938547260) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 9408965512754617893054)) (node (node (lf 53328528793625) (lf 1144040762276560998) (lf 53328528793625) (lf 53328528793625)) (node (lf 4362592287) (lf 630578719991365640) (lf 4362592287) (lf 4362592287)) (lf 1892455) (lf 3326235))) (node (node (node (lf 2751668233) (lf 3162479) (lf 2751668233) (lf 2751668233)) (node (lf 15906250925) (lf 9371909845535072895004) (lf 15906250925) (lf 15906250925)) (node (lf 12175328519692063621130) (lf 84667093172238) (lf 12175328519692063621130) (lf 12175328519692063621130)) (lf 111830139851395718072385586)) (node (node (lf 5838675991) (lf 954870333855924252) (lf 5838675991) (lf 5838675991)) (node (lf 1482805) (lf 882803942651101196) (lf 1482805) (lf 1482805)) (node (lf 16711868629) (lf 7231970441589584003104) (lf 16711868629) (lf 16711868629)) (lf 70926889492541)) (node (node (lf 121506840682651) (lf 878307492936286266) (lf 121506840682651) (lf 121506840682651)) (node (lf 1548349) (lf 990895284127760444) (lf 1548349) (lf 1548349)) (node (lf 140202699612375) (lf 1071964470836248644) (lf 140202699612375) (lf 140202699612375)) (lf 141304359002337)) (node (node (lf 123708011454623) (lf 837756401773658142) (lf 123708011454623) (lf 123708011454623)) (node (lf 17114325167) (lf 720650712538939400) (lf 17114325167) (lf 17114325167)) (lf 827433) (lf 3391797))) (node (node (node (lf 1206988890263601156) (lf 3187075) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 130304812884109) (lf 1080990365681238056) (lf 130304812884109) (lf 130304812884109)) (node (lf 14832738445) (lf 1062957271447273486) (lf 14832738445) (lf 14832738445)) (lf 8121131093)) (node (node (lf 1261038683667218440) (lf 1026927928028200990) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 1564857) (lf 98416625664014) (lf 1564857) (lf 1564857)) (node (lf 6241869907) (lf 1062937480238071840) (lf 6241869907) (lf 6241869907)) (lf 141304224719037)) (node (node (lf 121508719730829) (lf 1116999922857476160) (lf 121508719730829) (lf 121508719730829)) (node (lf 95509714830349899919687724) (lf 12013142086) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (node (lf 70925010313297) (lf 999920069864292422) (lf 70925010313297) (lf 70925010313297)) (lf 9482770506747171700960)) (node (node (lf 8265006124671490523280) (lf 131952939237420) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 96718788228420168508112928) (lf 1062924286098456584) (lf 96718788228420168508112928) (lf 96718788228420168508112928)) (lf 1925347) (lf 3309885))) (node (node (node (lf 9961593105864873598986) (lf 107213927612460) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 35737416605737) (lf 8486511196778003169364) (lf 35737416605737) (lf 35737416605737)) (node (lf 184724396580942) (lf 8117288053041151606810) (lf 184724396580942) (lf 184724396580942)) (lf 16443416757)) (node (node (lf 12416393353) (lf 1135014319756378152) (lf 12416393353) (lf 12416393353)) (node (lf 8120639541) (lf 882803943590625306) (lf 8120639541) (lf 8120639541)) (node (lf 68725718605853) (lf 96762392526896) (lf 68725718605853) (lf 68725718605853)) (lf 69827243663455)) (node (node (lf 122606352326811) (lf 1026943873429831776) (lf 122606352326811) (lf 122606352326811)) (node (lf 106115557073053) (lf 122053777408080) (lf 106115557073053) (lf 106115557073053)) (node (lf 17248821409) (lf 1153043558988234832) (lf 17248821409) (lf 17248821409)) (lf 3293453)) (node (node (lf 11745419399) (lf 131956831551590) (lf 11745419399) (lf 11745419399)) (node (lf 9445602264933327044768) (lf 8117261023746805940236) (lf 9445602264933327044768) (lf 9445602264933327044768)) (lf 9298240007368016167116) (lf 3260747)))) (node (node (node (node (lf 872488965) (lf 3342687) (lf 872488965) (lf 872488965)) (node (lf 15704998060) (lf 8486258964412544385052) (lf 15704998060) (lf 15704998060)) (node (lf 4765294601) (lf 990868890010042380) (lf 4765294601) (lf 4765294601)) (lf 8855513644349823500462)) (node (node (lf 12147957907) (lf 1008913529116033048) (lf 12147957907) (lf 12147957907)) (node (lf 132503030800529) (lf 98415418064904) (lf 132503030800529) (lf 132503030800529)) (node (lf 134705007206597) (lf 990876586591518746) (lf 134705007206597) (lf 134705007206597)) (lf 17114833147)) (node (node (lf 51129505521691) (lf 1116999921649516590) (lf 51129505521691) (lf 51129505521691)) (node (lf 94905178124558541550665754) (lf 96761721282608) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 9298167940976408625308) (lf 1062952873400778812) (lf 9298167940976408625308) (lf 9298167940976408625308)) (lf 70927023841345)) (node (node (lf 53330676293657) (lf 138554572824700) (lf 53330676293657) (lf 53330676293657)) (node (lf 8523341883) (lf 5903651732698609958920) (lf 8523341883) (lf 8523341883)) (lf 1108016365720846502) (lf 3178785))) (node (node (node (lf 92919001325703) (lf 3342703) (lf 92919001325703) (lf 92919001325703)) (node (lf 12684992653) (lf 9150611967044938924060) (lf 12684992653) (lf 12684992653)) (node (lf 1925325) (lf 87965628104718) (lf 1925325) (lf 1925325)) (lf 2007251)) (node (node (lf 10268893319) (lf 131954482839580) (lf 10268893319) (lf 10268893319)) (node (lf 1387172460931489842) (lf 76971183071244) (lf 1387172460931489842) (lf 1387172460931489842)) (node (lf 16711950549) (lf 8191201133424225517600) (lf 16711950549) (lf 16711950549)) (lf 114852675792889672658419772)) (node (node (lf 103914386186381) (lf 1026927929907249210) (lf 103914386186381) (lf 103914386186381)) (node (lf 68723839311931) (lf 107760126050372) (lf 68723839311931) (lf 68723839311931)) (node (lf 8265145767599913156766) (lf 1062957271447371844) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 141304358904033)) (node (node (lf 106113677893777) (lf 1026907586123563038) (lf 106113677893777) (lf 106113677893777)) (node (lf 35738356162593) (lf 792708306576998408) (lf 35738356162593) (lf 35738356162593)) (lf 7449976939) (lf 3359031))) (node (node (node (lf 112710479126669) (lf 3441021) (lf 112710479126669) (lf 112710479126669)) (node (lf 61026184060943) (lf 1080987067414741036) (lf 61026184060943) (lf 61026184060943)) (node (lf 5436465223) (lf 129749620408334) (lf 5436465223) (lf 5436465223)) (lf 8389566517)) (node (node (lf 10268893321) (lf 1116999920575774750) (lf 10268893321) (lf 10268893321)) (node (lf 1466535) (lf 107764152565774) (lf 1466535) (lf 1466535)) (node (lf 14967087323) (lf 8707854082677108604960) (lf 14967087323) (lf 14967087323)) (lf 139104664527069)) (node (node (lf 34636831121435) (lf 1008922877850550356) (lf 34636831121435) (lf 34636831121435)) (node (lf 106115557187765) (lf 120958292295750) (lf 106115557187765) (lf 106115557187765)) (node (lf 12987084341976450695200) (lf 1062971565098647622) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 9482761497348356702400)) (node (node (lf 15369412781) (lf 1026922979286351930) (lf 15369412781) (lf 15369412781)) (node (lf 141300197744817) (lf 999873890375827464) (lf 141300197744817) (lf 141300197744817)) (lf 68726792478765) (lf 3408193))) (node (node (node (lf 97317584773261) (lf 107215269789760) (lf 97317584773261) (lf 97317584773261)) (node (lf 106114751783085) (lf 1135039062526099552) (lf 106114751783085) (lf 106114751783085)) (node (lf 8043744303020015894674) (lf 7231970438291049119770) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 974951)) (node (node (lf 85231410240267290920763402) (lf 878307491996762156) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 3825541145) (lf 990890334647713818) (lf 3825541145) (lf 3825541145)) (node (lf 68725718556701) (lf 1071953475719970864) (lf 68725718556701) (lf 68725718556701)) (lf 115457138711701987074490430)) (node (node (lf 122608365592731) (lf 131956429316192) (lf 122608365592731) (lf 122608365592731)) (node (lf 139100905971885) (lf 130849266335795) (lf 139100905971885) (lf 139100905971885)) (node (lf 1053968771944571074) (lf 8707863122861712195676) (lf 1053968771944571074) (lf 1053968771944571074)) (lf 3244303)) (node (node (lf 1384489) (lf 6346382606463792283672) (lf 1384489) (lf 1384489)) (node (lf 680003) (lf 7231844329804901122060) (lf 680003) (lf 680003)) (lf 9298226494919463764140) (lf 3211601))))) (node (node (node (node (node (lf 155653) (lf 3359063) (lf 155653) (lf 155653)) (node (lf 11342766217) (lf 1135039057694261272) (lf 11342766217) (lf 11342766217)) (node (lf 1613893) (lf 792710504929165324) (lf 1613893) (lf 1613893)) (lf 13503584176538450182222)) (node (node (lf 96767761850504) (lf 126456924602470) (lf 96767761850504) (lf 96767761850504)) (node (lf 106114751783057) (lf 1135039062928752742) (lf 106114751783057) (lf 106114751783057)) (node (lf 1531287651155091538) (lf 882790194729222170) (lf 1531287651155091538) (lf 1531287651155091538)) (lf 2023639)) (node (node (lf 102815008792731) (lf 131952938606636) (lf 102815008792731) (lf 102815008792731)) (node (lf 16711622837) (lf 98417028677664) (lf 16711622837) (lf 16711622837)) (node (lf 12839492374438441811996) (lf 1071953475720052784) (lf 12839492374438441811996) (lf 12839492374438441811996)) (lf 141304358756543)) (node (node (lf 999903581619609750) (lf 131956697751652) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 9298023808194401697948) (lf 140754065293392) (lf 9298023808194401697948) (lf 9298023808194401697948)) (lf 15906676963) (lf 3408153))) (node (node (node (lf 1543626759) (lf 3539297) (lf 1543626759) (lf 1543626759)) (node (lf 59926672416781) (lf 1080958479038251036) (lf 59926672416781) (lf 59926672416781)) (node (lf 5436383241) (lf 990868890010124300) (lf 5436383241) (lf 5436383241)) (lf 141303419363505)) (node (node (lf 14295670941) (lf 1135014318682636312) (lf 14295670941) (lf 14295670941)) (node (lf 434227) (lf 98415686041612) (lf 434227) (lf 434227)) (node (lf 12618104422856248672278) (lf 8707854079378573721626) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 17114816699)) (node (node (lf 51129505521677) (lf 1008913530995081268) (lf 51129505521677) (lf 51129505521677)) (node (lf 12685107355) (lf 882808893070671932) (lf 12685107355) (lf 12685107355)) (node (lf 69825364451359) (lf 1062952873400860732) (lf 69825364451359) (lf 69825364451359)) (lf 70926889590849)) (node (node (lf 106113677910173) (lf 131951597060120) (lf 106113677910173) (lf 106113677910173)) (node (lf 12953575599) (lf 693629114774667272) (lf 12953575599) (lf 12953575599)) (lf 843877) (lf 3408175))) (node (node (node (lf 92369178402950) (lf 3252619) (lf 92369178402950) (lf 92369178402950)) (node (lf 15906250925) (lf 1144046257217454108) (lf 15906250925) (lf 15906250925)) (node (lf 1925315) (lf 882808885621522446) (lf 1925315) (lf 1925315)) (lf 2056403)) (node (node (lf 14429708439) (lf 878297595452440606) (lf 14429708439) (lf 14429708439)) (node (lf 16443220149) (lf 1112510063635562508) (lf 16443220149) (lf 16443220149)) (node (lf 123159665344664) (lf 8707745996286051516448) (lf 123159665344664) (lf 123159665344664)) (lf 141304224768221)) (node (node (lf 14832378013) (lf 954870336271843392) (lf 14832378013) (lf 14832378013)) (node (lf 35738221977629) (lf 999906881429028932) (lf 35738221977629) (lf 35738221977629)) (node (lf 1843297) (lf 8781641078763290329156) (lf 1843297) (lf 1843297)) (lf 141304224686305)) (node (node (lf 123708011454617) (lf 1116985076229275688) (lf 123708011454617) (lf 123708011454617)) (node (lf 70922862567457) (lf 882780299124572168) (lf 70922862567457) (lf 70922862567457)) (lf 16040960235) (lf 3359035))) (node (node (node (lf 112161729937549) (lf 3441023) (lf 112161729937549) (lf 112161729937549)) (node (lf 16040468655) (lf 1135039059573309492) (lf 16040468655) (lf 16040468655)) (node (lf 7449731143) (lf 129749620490254) (lf 7449731143) (lf 7449731143)) (lf 16712114389)) (node (node (lf 1319065) (lf 878307491728326696) (lf 1319065) (lf 1319065)) (node (lf 1368215) (lf 12013142030) (lf 1368215) (lf 1368215)) (node (lf 16846151899) (lf 846773491667009584) (lf 16846151899) (lf 16846151899)) (lf 9445872513900345131196)) (node (node (lf 17044242358287) (lf 1135023667417153620) (lf 17044242358287) (lf 17044242358287)) (node (lf 103916399665309) (lf 135805524607046) (lf 103916399665309) (lf 103916399665309)) (node (lf 123710025212065) (lf 1153052355081388102) (lf 123710025212065) (lf 123710025212065)) (lf 3383707)) (node (node (lf 125356406571176) (lf 1008922874427998292) (lf 125356406571176) (lf 125356406571176)) (node (lf 141300197695665) (lf 76970511679500) (lf 141300197695665) (lf 141300197695665)) (lf 13429788191944845590572) (lf 3195205)))) (node (node (node (node (lf 548871) (lf 3277149) (lf 548871) (lf 548871)) (node (lf 12416524425) (lf 7895918118056491204636) (lf 12416524425) (lf 12416524425)) (node (lf 125358017388738) (lf 846753701128798220) (lf 125358017388738) (lf 125358017388738)) (lf 140203907735787)) (node (node (lf 5570256915) (lf 136352529252472) (lf 5570256915) (lf 5570256915)) (node (lf 97318390276241) (lf 98415417606152) (lf 97318390276241) (lf 97318390276241)) (node (lf 14832804051) (lf 9445615755937240875034) (lf 14832804051) (lf 14832804051)) (lf 17249018041)) (node (node (lf 981871590655615122) (lf 878300895061114926) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 12416524441) (lf 1112511164489383968) (lf 12416524441) (lf 12416524441)) (node (lf 139103053717661) (lf 8117450201319434911804) (lf 139103053717661) (lf 139103053717661)) (lf 9445881521099734106302)) (node (node (lf 35736342749213) (lf 131956831969382) (lf 35736342749213) (lf 35736342749213)) (node (lf 1564735) (lf 1112518865231642718) (lf 1564735) (lf 1564735)) (lf 15906676933) (lf 3162395))) (node (node (node (lf 11208302727) (lf 3260781) (lf 11208302727) (lf 11208302727)) (node (lf 1450157) (lf 9298023790048298139676) (lf 1450157) (lf 1450157)) (node (lf 876623) (lf 1152998479011381260) (lf 876623) (lf 876623)) (lf 140753663541424)) (node (node (lf 116560313417874) (lf 878300893853155356) (lf 116560313417874) (lf 116560313417874)) (node (lf 1482931) (lf 1112477078286237708) (lf 1482931) (lf 1482931)) (node (lf 14967038103) (lf 792721500045443104) (lf 14967038103) (lf 14967038103)) (lf 70926889607277)) (node (node (lf 10805813403) (lf 1116999922052169780) (lf 10805813403) (lf 10805813403)) (node (lf 16845889723) (lf 103366106153020) (lf 16845889723) (lf 16845889723)) (node (lf 140202833862871) (lf 990899676335620164) (lf 140202833862871) (lf 140202833862871)) (lf 14167680481138641207360)) (node (node (lf 123705863954585) (lf 1134992877669023772) (lf 123705863954585) (lf 123705863954585)) (node (lf 12819325087) (lf 9445426594857286320136) (lf 12819325087) (lf 12819325087)) (lf 843817) (lf 3309873))) (node (node (node (lf 221195) (lf 3449251) (lf 221195) (lf 221195)) (node (lf 12684992653) (lf 1135039058096914462) (lf 12684992653) (lf 12684992653)) (node (lf 15906480325) (lf 107757508788238) (lf 15906480325) (lf 15906480325)) (lf 9224480056518695862450)) (node (node (lf 10330428900450345598984) (lf 954870333990141982) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 466967) (lf 1112518859728715788) (lf 466967) (lf 466967)) (node (lf 136354475966616) (lf 1071944679626948640) (lf 136354475966616) (lf 136354475966616)) (lf 139105067049149)) (node (node (lf 12684861581) (lf 1035935129564659776) (lf 12684861581) (lf 12684861581)) (node (lf 68723570810925) (lf 1112519962998456388) (lf 68723570810925) (lf 68723570810925)) (node (lf 70925010329681) (lf 129749620490310) (lf 70925010329681) (lf 70925010329681)) (lf 141303956250817)) (node (node (lf 8265006124671624773784) (lf 864785696119324716) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 96718788228421268288241696) (lf 74772159971336) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (lf 16040943843) (lf 3506491))) (node (node (node (lf 9961448981879698046982) (lf 107212853870620) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 1450033) (lf 1117024661869101120) (lf 1450033) (lf 1450033)) (node (lf 16040845519) (lf 7231844337501482516506) (lf 16040845519) (lf 16040845519)) (lf 16980549813)) (node (node (lf 101715631349897) (lf 1035935127954047016) (lf 101715631349897) (lf 101715631349897)) (node (lf 4362543157) (lf 129754385448974) (lf 4362543157) (lf 4362543157)) (node (lf 1810525) (lf 8117450194722365145136) (lf 1810525) (lf 1810525)) (lf 9445872510601273245884)) (node (node (lf 86441664369572614550765582) (lf 131955758227542) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 106115557138605) (lf 120954265763920) (lf 106115557138605) (lf 106115557138605)) (node (lf 17248821469) (lf 1153042459476590672) (lf 17248821469) (lf 17248821469)) (lf 3195149)) (node (node (lf 6912598055) (lf 1135030261064368224) (lf 6912598055) (lf 6912598055)) (node (lf 9445602264933595545776) (lf 7231817308207136849932) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 139104396091565) (lf 3211591)))) (node (node (node (node (lf 1597575) (lf 3211615) (lf 1597575) (lf 1597575)) (node (lf 12483674284) (lf 9297870667660967264284) (lf 12483674284) (lf 12483674284)) (node (lf 98531217821735768159698950) (lf 8117450174931155845132) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 140203907735727)) (node (node (lf 10403111059) (lf 878300893584719896) (lf 10403111059) (lf 10403111059)) (node (lf 132503030833297) (lf 806241099449761800) (lf 132503030833297) (lf 132503030833297)) (node (lf 16443416773) (lf 1062934181703106586) (lf 16443416773) (lf 16443416773)) (lf 8389615675)) (node (node (lf 1286173) (lf 1008913530592428078) (lf 1286173) (lf 1286173)) (node (lf 1531963) (lf 882802288551682096) (lf 1531963) (lf 1531963)) (node (lf 9298167940976811344028) (lf 103359462293564) (lf 9298167940976811344028) (lf 9298167940976811344028)) (lf 2105473)) (node (node (lf 53330676293663) (lf 136355549569144) (lf 53330676293663) (lf 53330676293663)) (node (lf 8523358271) (lf 882780298318823432) (lf 8523358271) (lf 8523358271)) (lf 7449927779) (lf 3490077))) (node (node (node (lf 9740061028098481635332) (lf 3211631) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 1548461) (lf 1080987066340999196) (lf 1548461) (lf 1548461)) (node (lf 1695949) (lf 84667764260878) (lf 1695949) (lf 1695949)) (lf 2023669)) (node (node (lf 5838725143) (lf 1008913529384468508) (lf 5838725143) (lf 5838725143)) (node (lf 1387141674337476658) (lf 76970511982604) (lf 1387141674337476658) (lf 1387141674337476658)) (node (lf 16711950551) (lf 846764695573987360) (lf 16711950551) (lf 16711950551)) (lf 70926889361469)) (node (node (lf 10537361549) (lf 954870335869190202) (lf 10537361549) (lf 10537361549)) (node (lf 35738222026805) (lf 1112510066856788028) (lf 35738222026805) (lf 35738222026805)) (node (lf 140202699579599) (lf 1153029265336877124) (lf 140202699579599) (lf 140202699579599)) (lf 141304358969585)) (node (node (lf 88521223381137) (lf 954849992085504030) (lf 88521223381137) (lf 88521223381137)) (node (lf 17114325151) (lf 8117288043145546956808) (lf 17114325151) (lf 17114325151)) (lf 991273) (lf 3424565))) (node (node (node (lf 1206988891270258698) (lf 3219847) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 1433647) (lf 1117024660258488360) (lf 1433647) (lf 1433647)) (node (lf 15906480269) (lf 5369282574) (lf 15906480269) (lf 15906480269)) (lf 8121131061)) (node (node (lf 10330428900450345598984) (lf 1035935127282958366) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 1515687) (lf 98417028366350) (lf 1515687) (lf 1515687)) (node (lf 8255152219) (lf 1071944679627030560) (lf 8255152219) (lf 8255152219)) (lf 141304224653533)) (node (node (lf 8117414157133615939724) (lf 1135014321366990912) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 95509714830349899919622172) (lf 7986610246) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 53332555735073) (lf 1062970465587003462) (lf 53332555735073) (lf 53332555735073)) (lf 9482770506747171569856)) (node (node (lf 12148121769) (lf 1135001673762045996) (lf 12148121769) (lf 12148121769)) (node (lf 106115691421873) (lf 1071931485487415304) (lf 106115691421873) (lf 106115691421873)) (lf 2056427) (lf 3326269))) (node (node (node (lf 81605370723245044522893318) (lf 107214061830190) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 1369121227842879528) (lf 9150621006130030886998) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 5839167571) (lf 7231916395095520575514) (lf 5839167571) (lf 5839167571)) (lf 9298276040562678857908)) (node (node (lf 1269787) (lf 1144021519011135528) (lf 1269787) (lf 1269787)) (node (lf 4362543145) (lf 84667093377050) (lf 4362543145) (lf 4362543145)) (node (lf 68725987057749) (lf 990888681219342384) (lf 68725987057749) (lf 68725987057749)) (lf 115457138711704186634747998)) (node (node (lf 122606352326807) (lf 1035951072684589152) (lf 122606352326807) (lf 122606352326807)) (node (lf 139101174472877) (lf 135804584968272) (lf 139101174472877) (lf 139101174472877)) (node (lf 1153045214564941984) (lf 1071986461069115472) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3326221)) (node (node (lf 15503581351) (lf 136355549151352) (lf 15503581351) (lf 15503581351)) (node (lf 9445602263833815416992) (lf 9445426597056309575692) (lf 9445602263833815416992) (lf 9445602263833815416992)) (lf 9298240007368016167084) (lf 3293515)))) (node (node (node (node (lf 4630618117) (lf 3375457) (lf 4630618117) (lf 4630618117)) (node (lf 15704998062) (lf 1080956280014962716) (lf 15704998062) (lf 15704998062)) (node (lf 663623) (lf 999876089399001100) (lf 663623) (lf 663623)) (lf 9372026984762365821102)) (node (node (lf 12147990675) (lf 1026927927625547800) (lf 12147990675) (lf 12147990675)) (node (lf 132504104607889) (lf 74774777217032) (lf 132504104607889) (lf 132504104607889)) (node (lf 14832804037) (lf 999883785980477466) (lf 14832804037) (lf 14832804037)) (lf 16980599019)) (node (node (lf 33537051025421) (lf 1135014320159031342) (lf 33537051025421) (lf 33537051025421)) (node (lf 11585104751532957909018) (lf 98418102419504) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1826911) (lf 1071960072789737532) (lf 1826911) (lf 1826911)) (lf 70927023808609)) (node (node (lf 10625756950164884652056) (lf 139654084452478) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 4228243487) (lf 6493947543058389352456) (lf 4228243487) (lf 4228243487)) (lf 135255434215590) (lf 3211553))) (node (node (node (lf 92919001391241) (lf 3482023) (lf 92919001391241) (lf 92919001391241)) (node (lf 15906349229) (lf 1080990364875931676) (lf 15906349229) (lf 15906349229)) (node (lf 1695939) (lf 87966299193358) (lf 1695939) (lf 1695939)) (lf 2007219)) (node (node (lf 14429659287) (lf 1116999920441557020) (lf 14429659287) (lf 14429659287)) (node (lf 12685090997) (lf 98415686582284) (lf 12685090997) (lf 12685090997)) (node (lf 15101239449) (lf 882793492593016864) (lf 15101239449) (lf 15101239449)) (lf 114852675792889672658288700)) (node (node (lf 121506572230797) (lf 131954483085370) (lf 121506572230797) (lf 121506572230797)) (node (lf 68723570860085) (lf 135802839941188) (lf 68723570860085) (lf 68723570860085)) (node (lf 9371954918371161194654) (lf 1071964470836330564) (lf 9371954918371161194654) (lf 9371954918371161194654)) (lf 141304358904001)) (node (node (lf 123705863938193) (lf 131951999713310) (lf 123705863938193) (lf 123705863938193)) (node (lf 35738222010417) (lf 7231970428395444469768) (lf 35738222010417) (lf 35738222010417)) (lf 7315742819) (lf 3408183))) (node (node (node (lf 112711552868493) (lf 3539325) (lf 112711552868493) (lf 112711552868493)) (node (lf 11142112670088899641358) (lf 1080990365949673516) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 6376005711) (lf 130849266253838) (lf 6376005711) (lf 6376005711)) (lf 7852564533)) (node (node (lf 1253527) (lf 1135014319085289502) (lf 1253527) (lf 1253527)) (node (lf 1466519) (lf 12013060110) (lf 1466519) (lf 1466519)) (node (lf 14832853203) (lf 9445723845626832846880) (lf 14832853203) (lf 14832853203)) (lf 139104664527037)) (node (node (lf 52229017165851) (lf 1026937276360065108) (lf 52229017165851) (lf 52229017165851)) (node (lf 106115557187757) (lf 135804450734150) (lf 106115557187757) (lf 106115557187757)) (node (lf 12987084341976450596896) (lf 1071978764487606342) (lf 12987084341976450596896) (lf 12987084341976450596896)) (lf 3227907)) (node (node (lf 12081004712) (lf 131953878761530) (lf 12081004712) (lf 12081004712)) (node (lf 141300197744801) (lf 1062924286098538504) (lf 141300197744801) (lf 141300197744801)) (lf 68726792429613) (lf 3440961))) (node (node (node (lf 97317584773257) (lf 116561319952468) (lf 97317584773257) (lf 97317584773257)) (node (lf 97318524526737) (lf 1144046261780856928) (lf 97318524526737) (lf 97318524526737)) (node (lf 1744981) (lf 846761397039104026) (lf 1744981) (lf 1744981)) (lf 974935)) (node (node (lf 85232590831888008332066826) (lf 954870334929666092) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 8120639513) (lf 1071955127940530202) (lf 8120639513) (lf 8120639513)) (node (lf 12839492374438441861204) (lf 1153018270220599344) (lf 12839492374438441861204) (lf 12839492374438441861204)) (lf 141304358985967)) (node (node (lf 855771900802187414) (lf 1117015865977405536) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 139100905971869) (lf 130853897093200) (lf 139100905971869) (lf 139100905971869)) (node (lf 1876069) (lf 9445732885811436437596) (lf 1876069) (lf 1876069)) (lf 3260687)) (node (node (lf 2751782921) (lf 1080949682676662296) (lf 2751782921) (lf 2751782921)) (node (lf 811075) (lf 720652910891106316) (lf 811075) (lf 811075)) (lf 9298240007367613317292) (lf 3293521))))) (node (node (node (node (node (lf 548869) (lf 3490135) (lf 548869) (lf 548869)) (node (lf 97318121824393) (lf 1144046256949018648) (lf 97318121824393) (lf 97318121824393)) (node (lf 6778691653) (lf 792710505600253964) (lf 6778691653) (lf 6778691653)) (lf 13503516619794991923246)) (node (node (lf 792721505079361672) (lf 16107307019) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 132504104607919) (lf 1135043461646352504) (lf 132504104607919) (lf 132504104607919)) (node (lf 1531287650685304900) (lf 8117450182627737239578) (lf 1531287650685304900) (lf 1531287650685304900)) (lf 2039929)) (node (node (lf 102814874558611) (lf 131954482970668) (lf 102814874558611) (lf 102814874558611)) (node (lf 12953526441) (lf 98417028759584) (lf 12953526441) (lf 12953526441)) (node (lf 139103322218709) (lf 1153018270220681264) (lf 139103322218709) (lf 139103322218709)) (lf 140204578824415)) (node (node (lf 999903581552459926) (lf 1117018065000661092) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 9298023808194401632412) (lf 999920075568562268) (lf 9298023808194401632412) (lf 9298023808194401632412)) (lf 15369789637) (lf 3424537))) (node (node (node (lf 2617368583) (lf 3309929) (lf 2617368583) (lf 2617368583)) (node (lf 59927477723149) (lf 9297933718055750565916) (lf 59927477723149) (lf 59927477723149)) (node (lf 565257) (lf 999876089399083020) (lf 565257) (lf 565257)) (lf 141303419347121)) (node (node (lf 98966516727954) (lf 878288799225069596) (lf 98966516727954) (lf 98966516727954)) (node (lf 483379) (lf 135799081385996) (lf 483379) (lf 483379)) (node (lf 12618104419007622332438) (lf 9445723842328297963546) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 16846119099)) (node (node (lf 51131384602653) (lf 1026927929504596020) (lf 51131384602653) (lf 51131384602653)) (node (lf 16845873339) (lf 103358791122995) (lf 16845873339) (lf 16845873339)) (node (lf 69825364418591) (lf 1071960072789819452) (lf 69825364418591) (lf 69825364418591)) (lf 70926889394241)) (node (node (lf 123705863954589) (lf 711654512695427100) (lf 123705863954589) (lf 123705863954589)) (node (lf 12953575583) (lf 8117261021547782684680) (lf 12953575583) (lf 12953575583)) (lf 6913040425) (lf 3457327))) (node (node (node (lf 92369178460297) (lf 3375481) (lf 92369178460297) (lf 92369178460297)) (node (lf 103915728511117) (lf 8264916051025648255006) (lf 103915728511117) (lf 103915728511117)) (node (lf 1925339) (lf 103358791122958) (lf 1925339) (lf 1925339)) (lf 2056371)) (node (node (lf 14429642887) (lf 878300893987373086) (lf 14429642887) (lf 14429642887)) (node (lf 16443220149) (lf 999897532962947084) (lf 16443220149) (lf 16443220149)) (node (lf 1117015867253227672) (lf 87966299504672) (lf 1117015867253227672) (lf 1117015867253227672)) (lf 141304224768189)) (node (node (lf 103914654638221) (lf 963877535526600768) (lf 103914654638221) (lf 103914654638221)) (node (lf 68723839311925) (lf 1112511166905303108) (lf 68723839311925) (lf 68723839311925)) (node (lf 53332690051153) (lf 9445795923012080205892) (lf 53332690051153) (lf 53332690051153)) (lf 141304224686273)) (node (node (lf 123708011454609) (lf 1134999474738790440) (lf 123708011454609) (lf 123708011454609)) (node (lf 70922862469153) (lf 8117450172732132589576) (lf 70922862469153) (lf 70922862469153)) (lf 15906726115) (lf 3391803))) (node (node (node (lf 918828892453732493) (lf 3539327) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 16040452263) (lf 1080987068354265146) (lf 16040452263) (lf 16040452263)) (node (lf 5302181903) (lf 130849266335758) (lf 5302181903) (lf 5302181903)) (lf 16712114357)) (node (node (lf 12416393353) (lf 954870334661230632) (lf 12416393353) (lf 12416393353)) (node (lf 2023591) (lf 16576544782) (lf 2023591) (lf 2023591)) (node (lf 14967070875) (lf 846773492338098224) (lf 14967070875) (lf 14967070875)) (lf 9445872513900345000124)) (node (node (lf 34636696870927) (lf 1144030866671910996) (lf 34636696870927) (lf 34636696870927)) (node (lf 139100906021045) (lf 130853897093190) (lf 139100906021045) (lf 139100906021045)) (node (lf 17248821471) (lf 999920069864292432) (lf 17248821471) (lf 17248821471)) (lf 3211529)) (node (node (lf 1368103) (lf 1135023663994601556) (lf 1368103) (lf 1368103)) (node (lf 141300197695649) (lf 76971182768140) (lf 141300197695649) (lf 141300197695649)) (lf 1639378441399468076) (lf 3227973)))) (node (node (node (node (lf 548883) (lf 3293533) (lf 548883) (lf 548883)) (node (lf 101716705222793) (lf 8264852999531353325596) (lf 101716705222793) (lf 101716705222793)) (node (lf 125358554259650) (lf 8117414146134136815628) (lf 125358554259650) (lf 125358554259650)) (lf 140203907735783)) (node (node (lf 1237139) (lf 138551552508028) (lf 1237139) (lf 1237139)) (node (lf 132503030833321) (lf 806229004821676040) (lf 132503030833321) (lf 132503030833321)) (node (lf 14295916741) (lf 84667764621338) (lf 14295916741) (lf 14295916741)) (lf 1153058410315284664)) (node (node (lf 981886983952629915) (lf 878304193596047406) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 16711622825) (lf 1062947929088426016) (lf 16711622825) (lf 16711622825)) (node (lf 139103053652125) (lf 8707746011679214305340) (lf 139103053652125) (lf 139103053652125)) (lf 9445881521099733975230)) (node (node (lf 53328528793629) (lf 1117019164512288870) (lf 53328528793629) (lf 53328528793629)) (node (lf 4362592315) (lf 1071986465699643500) (lf 4362592315) (lf 4362592315)) (lf 16443547845) (lf 3195163))) (node (node (node (lf 91269532549255) (lf 3309933) (lf 91269532549255) (lf 91269532549255)) (node (lf 12685025453) (lf 8265105201110486532124) (lf 12685025453) (lf 12685025453)) (node (lf 647179) (lf 9445723834631716569100) (lf 647179) (lf 647179)) (lf 140753663525040)) (node (node (lf 116560313417880) (lf 878304192388087836) (lf 116560313417880) (lf 116560313417880)) (node (lf 1532083) (lf 846775145632071692) (lf 1532083) (lf 1532083)) (node (lf 1108007568553951382) (lf 792721500716531744) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 68727732019293)) (node (node (lf 88521223397517) (lf 1135014320561684532) (lf 88521223397517) (lf 88521223397517)) (node (lf 16845856923) (lf 103362079621180) (lf 16845856923) (lf 16845856923)) (node (lf 123710025162911) (lf 999906875724578884) (lf 123710025162911) (lf 123710025162911)) (lf 141304359002361)) (node (node (lf 106113677910161) (lf 774706006990356510) (lf 106113677910161) (lf 106113677910161)) (node (lf 17114325179) (lf 6936696422425988169736) (lf 17114325179) (lf 17114325179)) (lf 991333) (lf 3326257))) (node (node (node (lf 1155085) (lf 3506553) (lf 1155085) (lf 1155085)) (node (lf 15906349229) (lf 1080958479843557416) (lf 15906349229) (lf 15906349229)) (node (lf 13758931085) (lf 990899676335603726) (lf 13758931085) (lf 13758931085)) (lf 2007157)) (node (node (lf 1261025489527685128) (lf 963877533244899358) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 93696104730989123072213014) (lf 1071955127001006092) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 1794139) (lf 990879885126402080) (lf 1794139) (lf 1794139)) (lf 141304224719085)) (node (node (lf 14832345229) (lf 131954280783936) (lf 14832345229) (lf 14832345229)) (node (lf 68723570810909) (lf 1153029268759904324) (lf 68723570810909) (lf 68723570810909)) (node (lf 53332689952801) (lf 130849266335814) (lf 53332689952801) (lf 53332689952801)) (lf 141303956119745)) (node (node (lf 8265006124671624773776) (lf 1008900884195442732) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 96718788228421268288176160) (lf 990866690986786824) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (lf 16846282987) (lf 3522875))) (node (node (node (lf 9961593097067773902854) (lf 107212988088350) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 35737416622125) (lf 1135039060378615872) (lf 35737416622125) (lf 35737416622125)) (node (lf 15973728463) (lf 720660607472500762) (lf 15973728463) (lf 15973728463)) (lf 16443547861)) (node (node (lf 10805780617) (lf 131954482937896) (lf 10805780617) (lf 10805780617)) (node (lf 3825639465) (lf 135805524606990) (lf 3825639465) (lf 3825639465)) (node (lf 68725987057755) (lf 8191237171017337569328) (lf 68725987057755) (lf 68725987057755)) (lf 2089087)) (node (node (lf 88521357615255) (lf 1117010368419266646) (lf 88521357615255) (lf 88521357615255)) (node (lf 106115557138589) (lf 135804450734160) (lf 106115557138589) (lf 106115557138589)) (node (lf 15101304993) (lf 1062971565098647632) (lf 15101304993) (lf 15101304993)) (lf 3244301)) (node (node (lf 11745435815) (lf 131956697333860) (lf 11745435815) (lf 11745435815)) (node (lf 9445602264933595545760) (lf 693631313126834188) (lf 9445602264933595545760) (lf 9445602264933595545760)) (lf 132507057627309) (lf 3162443)))) (node (node (node (node (lf 1597587) (lf 3277151) (lf 1597587) (lf 1597587)) (node (lf 15704899756) (lf 9371657643955939688476) (lf 15704899756) (lf 15704899756)) (node (lf 5436399685) (lf 8707745985290935238668) (lf 5436399685) (lf 5436399685)) (lf 132507191861423)) (node (node (lf 14161207443) (lf 878307490654584856) (lf 14161207443) (lf 14161207443)) (node (lf 106114751733905) (lf 882803942382665736) (lf 106114751733905) (lf 106114751733905)) (node (lf 1745093) (lf 1071941381092065306) (lf 1745093) (lf 1745093)) (lf 8523833435)) (node (node (lf 18143888236557) (lf 1026927929101942830) (lf 18143888236557) (lf 18143888236557)) (node (lf 11584834534455804051482) (lf 882803945067020336) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 9298167940976811278492) (lf 990895278289109052) (lf 9298167940976811278492) (lf 9298167940976811278492)) (lf 70927023841401)) (node (node (lf 35736342732825) (lf 138554572242955) (lf 35736342732825) (lf 35736342732825)) (node (lf 4228341807) (lf 74771488423944) (lf 4228341807) (lf 4228341807)) (lf 7449927751) (lf 3359007))) (node (node (node (lf 84122371432583) (lf 3285391) (lf 84122371432583) (lf 84122371432583)) (node (lf 1417357) (lf 9371954881531346681884) (lf 1417357) (lf 1417357)) (node (lf 1679555) (lf 846764694902669326) (lf 1679555) (lf 1679555)) (lf 2056437)) (node (node (lf 10268893331) (lf 1026927927893983260) (lf 10268893331) (lf 10268893331)) (node (lf 11363716799950966136882) (lf 98415686500364) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 15101255833) (lf 846764696245076000) (lf 15101255833) (lf 15101255833)) (lf 68727329366109)) (node (node (lf 12684861595) (lf 963877535123947578) (lf 12684861595) (lf 12684861595)) (node (lf 35738222026797) (lf 107756837699635) (lf 35738222026797) (lf 35738222026797)) (node (lf 140202699579551) (lf 990899676335702084) (lf 140202699579551) (lf 140202699579551)) (lf 141304358969569)) (node (node (lf 106113677893785) (lf 963857191340261406) (lf 106113677893785) (lf 106113677893785)) (node (lf 1581121) (lf 7231916385199915925512) (lf 1581121) (lf 1581121)) (lf 1621361843396968488) (lf 3506485))) (node (node (node (lf 9887652997285959254020) (lf 3391869) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 26941189316623) (lf 1135039058768003112) (lf 26941189316623) (lf 26941189316623)) (node (lf 1062970472097415308) (lf 120952453644302) (lf 1062970472097415308) (lf 1062970472097415308)) (lf 8389566565)) (node (node (lf 1261038684137005064) (lf 131951999082526) (lf 1261038684137005064) (lf 1261038684137005064)) (node (lf 1515671) (lf 103366105989134) (lf 1515671) (lf 1515671)) (node (lf 6241869851) (lf 1153009474127659040) (lf 6241869851) (lf 6241869851)) (lf 141304224653501)) (node (node (lf 1302559) (lf 1144021520621748288) (lf 1302559) (lf 1302559)) (node (lf 95509714816837451367415836) (lf 16576544838) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 70925010313249) (lf 1071977664975962182) (lf 70925010313249) (lf 70925010313249)) (lf 9482770506746634698944)) (node (node (lf 15369347241) (lf 131953073455150) (lf 15369347241) (lf 15369347241)) (node (lf 106115691421857) (lf 1152996279988043784) (lf 106115691421857) (lf 106115691421857)) (lf 1941613) (lf 3350935))) (node (node (node (lf 88520417976457) (lf 107214464483380) (lf 88520417976457) (lf 88520417976457)) (node (lf 1369129474381430828) (lf 1135039061855010902) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 14430150867) (lf 792718201510559770) (lf 14430150867) (lf 14430150867)) (lf 991351)) (node (node (lf 32437673631771) (lf 878300894926897196) (lf 32437673631771) (lf 32437673631771)) (node (lf 4362543129) (lf 98416626024474) (lf 4362543129) (lf 4362543129)) (node (lf 53332555767837) (lf 999895880608301104) (lf 53332555767837) (lf 53332555767837)) (lf 115457138711704186634747966)) (node (node (lf 122608365609119) (lf 131956428505099) (lf 122608365609119) (lf 122608365609119)) (node (lf 139101174472861) (lf 129754385449040) (lf 139101174472861) (lf 139101174472861)) (node (lf 15504023779) (lf 1153051255569743952) (lf 15504023779) (lf 15504023779)) (lf 3162383)) (node (node (lf 15503515783) (lf 138554572406908) (lf 15503515783) (lf 15503515783)) (node (lf 565315) (lf 6493974566855176880140) (lf 565315) (lf 565315)) (lf 8855504637150434525356) (lf 3342667)))) (node (node (node (node (lf 1105927) (lf 3440993) (lf 1105927) (lf 1105927)) (node (lf 1417261) (lf 9150341751067296202780) (lf 1417261) (lf 1417261)) (node (lf 5436399625) (lf 1062926485121712140) (lf 5436399625) (lf 5436399625)) (lf 9372022478413690945710)) (node (node (lf 12147990681) (lf 1035935126880305176) (lf 12147990681) (lf 12147990681)) (node (lf 7084346957107568115856) (lf 98415418146824) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 16443416773) (lf 1062934181703188506) (lf 16443416773) (lf 16443416773)) (lf 16980599003)) (node (node (lf 51129237069837) (lf 878304193998700596) (lf 51129237069837) (lf 51129237069837)) (node (lf 12819341499) (lf 96765009772592) (lf 12819341499) (lf 12819341499)) (node (lf 69825498701911) (lf 1153024867290366012) (lf 69825498701911) (lf 69825498701911)) (lf 70927023808577)) (node (node (lf 10625756967207516225564) (lf 1135043458626453624) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 8523341871) (lf 6936669400828223897608) (lf 8523341871) (lf 8523341871)) (lf 135255904018598) (lf 3277089))) (node (node (node (lf 756688309946753158) (lf 3391859) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 15906218125) (lf 9150620974244193681436) (lf 15906218125) (lf 15906218125)) (node (lf 1794255) (lf 882802288551657486) (lf 1794255) (lf 1794255)) (lf 2056439)) (node (node (lf 10671546515) (lf 1135014318951071772) (lf 10671546515) (lf 10671546515)) (node (lf 12685090997) (lf 76973800554508) (lf 12685090997) (lf 12685090997)) (node (lf 16711852185) (lf 882793493264105504) (lf 16711852185) (lf 16711852185)) (lf 114852675792889672121417788)) (node (node (lf 121508719730843) (lf 1116999922454822970) (lf 121508719730843) (lf 121508719730843)) (node (lf 68723570860077) (lf 107764152664132) (lf 68723570860077) (lf 68723570860077)) (node (lf 9371954918371161129118) (lf 1153029265336959044) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 141304224751857)) (node (node (lf 123708011454621) (lf 1134993977180651550) (lf 123708011454621) (lf 123708011454621)) (node (lf 35738222010401) (lf 846751501434454024) (lf 35738222010401) (lf 35738222010401)) (lf 8255283307) (lf 3424567))) (node (node (node (lf 112711552966797) (lf 3359103) (lf 112711552966797) (lf 112711552966797)) (node (lf 11142328850567662002214) (lf 1135039059036438572) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 7449747535) (lf 140746078863374) (lf 7449747535) (lf 7449747535)) (lf 7852433461)) (node (node (lf 88520954929289) (lf 1144021518340046878) (lf 88520954929289) (lf 88520954929289)) (node (lf 1564839) (lf 7986528270) (lf 1564839) (lf 1564839)) (node (lf 16846135515) (lf 8707863089876363362336) (lf 16846135515) (lf 16846135515)) (lf 139104664395965)) (node (node (lf 18144022421519) (lf 1035944475614822484) (lf 18144022421519) (lf 18144022421519)) (node (lf 106115557187741) (lf 122057803939910) (lf 106115557187741) (lf 106115557187741)) (node (lf 12987084341976316379168) (lf 1153043558988234822) (lf 12987084341976316379168) (lf 12987084341976316379168)) (lf 3318163)) (node (node (lf 15302230184) (lf 1008911879311720512) (lf 15302230184) (lf 15302230184)) (node (lf 106115557105825) (lf 1071931485487497224) (lf 106115557105825) (lf 106115557105825)) (lf 1639378441399517284) (lf 3506497))) (node (node (node (lf 87970662154376) (lf 117660831580246) (lf 87970662154376) (lf 87970662154376)) (node (lf 106114751783081) (lf 1117024664285020260) (lf 106114751783081) (lf 106114751783081)) (node (lf 51132995625029) (lf 846761397710192666) (lf 51132995625029) (lf 51132995625029)) (lf 2040055)) (node (node (lf 85232590957989897477251082) (lf 1008913530458210348) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 12953526453) (lf 1112485875721568288) (lf 12953526453) (lf 12953526453)) (node (lf 12839366271999406669852) (lf 990888681219424304) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 141304358985951)) (node (node (lf 999887088878043286) (lf 1135030264486920288) (lf 999887088878043286) (lf 999887088878043286)) (node (lf 139100905906333) (lf 130849870561360) (lf 139100905906333) (lf 139100905906333)) (lf 7852630117) (lf 3293455)) (node (node (lf 3825606697) (lf 9297861658262689251352) (lf 3825606697) (lf 3825606697)) (node (lf 1614019) (lf 720652911562194956) (lf 1614019) (lf 1614019)) (lf 1957999) (lf 3342673))))))
set_option maxRecDepth 524288 in
private def p29579 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x331a74ec1a1183221a40d0842f085a01543b98819105e3a362f18d4c9d1320dc3e848698446088460f472b8fae1dd20d0c42d08c221a43958c5b188e178c41788190ee620b441b880d08c2117462c81a1187605cc6198e8917ca3a340908c570aca136c2298db51b8a01dc6258425172d3a36230845d18b2117c62e84590ba23a747468c569d3b050426d84531b6a3a6c22481af18be0f0c4584e8d88563a32744c42f023a01520d0c82f10321dcc4168837101a1f4441588550f3a118422e8c5902ae0f047448c5709b639f45f28e9d022a046461980911d36044462f83150ab20d4c0d082b30196029a74ec461105a20dc4068e8918ae20bc40c87731cfa2f9422e8c59078220ac42a879d02ae067c2ac8e9b18bd39f62178e7c9d37136c229814f0ac63a3a74cc1151d2f08dc0344e95892602ba3cfc8370f3d3a4e091811917dd3a4642a880a9d1f124c289472b88c2117c434845d08b210b4215872b18ba316c62c8c5f188e277c38185e318ae20b441b880d1d1230ec2b5853f09ce30cc0908e8d88e21402744c42b0aaa3a2a743c5d108913a0e11b81dc9ceb159c29f4a6b89b614fa4efc4db0e06158c29f486998b6088c623472d8ba2085a395c42d1d06178c38a845d08be118413684591d0e317462c8c4707861cb45cb872b187601dc3838c570dd23a22383c5650e0d1cae230845d18b220b441b880d1056215443484590856156439586ef13be3a2c62b49df89b639d2396c46108ba316422f8c5d105a20dc406882b10aa21a438a8459085600c44ef85690e0e315c374855309fa1cb44f68a6b08fa1a1c0e084cc8e0f114c0a484db0a7e144c28b87070cd61b924efc71518760fc4042855913c6277c2b086e89d17049c2804e898ad2154c4f64e87885a3a0c2f1882f10321dcc230842f17ca311c02a8e51023a045462b8c331d0b02443764e8388c2316a740c3151cff174410e4e7d8246015273dc0911cf3139c0864e778036014a73ac5610a7d39ce2168e5c9ce31a1434085429cdf10e421a8e6d8d0a1a0429c4e6b892e1312734c325021d399e2308c468f2320dc3c84e658e0614fa731c6c70da61932730c23503bd397e13282169c4f20a4417885310321e343b98e269cbb392c0294e5b88b6396622e846118b1395e24b80a89ca31ae47284e55812202a2729c0e5092e050c0544e51844e04a4727c5e31b120152726c3dd07ce0baa725cd890bc5392615880189c8f1d6c30a87549c8b116c2308c4a9c8720643d64e4188aa01a2712c44b1c4936962288da49c7f20644174541889e01a229ec541087e14f2309c441088e14ea306c6130c1a11223ddc681075e1eea387c6810e1d38f62b285169c771fdc2194e078eea1f5c3ff4769908a1da242fce0710bd38e63bc8e3790aa20aa71ac3a90e7a0fca18dc2a701ee0c6a719c2a7063538c616b82d302f938be430885e8d1f19fc187868e9c5b13640b480fc9c570b841f94e2983760fc2710ce2100a5389e028800501f91f9642a87e49c4b12442054e239b1a1daa710c7750fae1fa270fc81310a61fe23f0c7e10fc6217270ec0e900811ed642687b48f8b21843e24e1b8536020a5cdc11f173538660f8859c9c2f03940544ded9bda0ada70ac67f0d1d377e33f8dde9c2703bc0e64e118cd217a43714e0f81ca029a706c67f061e377a705c3b30c35382618383a905320fb2402c0a30a251ee670388048ec71d8c3dc42b7854a0ada385c6810d361c2a6f1c6831bc5381e43088469c0b0bfc1f64e038bda1ba2700c7dd109721344254dff8cd21b9a6fec69b0dc937ee2f581e09bf31ecc4244183892602b20bfc17f05c2060a6fbc2950c5d37d642a879c9be71d8c3f04de19bc203523c3c84d0f0d37c633f86631bc60b543474def8cfe199c182868e9bdb37940684deb90b21e126f4c78301a1379e6e787829bcb1ecc3c24de38aee16723d9c8590f651eee352870e83fb0bbc15281fd1b2e0ae23b2c7650f760b3a6f0c787109a1f726efc6610d1d377632382ea9bb71f641e44dd9882e2a6a3c4c0c905d51d863b087889baf0abc34086a50c99375607480449ba70e5c6e8c69506330a9c18c4dcf90c220126e6c69b0e19372e2e582169b9315bc072814503a51bb6270810c8dd31bb431b86e89b2b19ac37543f5859e36543ec43f187ea0b4c1f84dc794da2a1c38d8a889b8b051424e85129b8705cc6e0c091021936fe0a480629b7b19bc2c84dbb861a0842413c14100c50f961f283db05d51d7e3af88269b73094422a80648fcf21143f34db785be0fb2254c67d095136d6229814f00c536ce2278064907b090c03247a7907a1e9a2cfc1f10b3d36c613a8daf8eda21543d54dad84ca186a6d5c5810bc136a63b88da7906e20326d2c5cb0891368e07080a686430c840b8810a9b430b243734d9f84b601c26cec4e70891366e35c85e480a701240294071809601c26ccc30907e51fae42987ea9b2f0b3c3d88d9590c21eea6c9c02900e11cce1da869b0e6536463b58d8f90a61dda06fc0df05d53636429878c9b171e3c42a87789b1320bc40c87729b0f13d432c86bc9043208c41044a588ea1292399c6810a621ccc3874d85875e1a941984d83889e10326c0c393032a0f422d0c1f50b41298e17982f914c535fe25780bd099929d633d867d14e929861c7839114c10f2e17683350795) (q (ReplayFast.packedGroup 6 0x10bc2168e4f1ca23182727c459085e10b44ef8e4f18d139f62e882188f5f1f5c3d74e75839e072c18483ec9ccf0b040ee4e4f8d66393a41fc5611d1d20ae02c89bc88e301ac22d846708e231223e8c83f0c6511c6035846708c6116c631806b08b611c42338c6488e339d4238806b08ce116c216842b044639f41e0882b18c21ae409385e3105220b442988370f1a1f44406835906aa140c159847d1cce04d404880ac9ccf0c54232846708b6319c0ab842f085630d407e80890ba202ac10e80b9076205f2415c3c104461194233845b08b210b42158ec118c2319c35c85e3105620b442a88370f561f4440683550a020c542a2855718d21c0c29f84471cce0872760c1150232049c73d8c9a9cfb01ac233845b187939d6238806b08ce116c217842d17ce31847288c648f33208c3cc447180d6119c231845b18c6158423845cf82322fc2238c06b08ce118c22d826d08e20fc42e7845318c630f426d83c1105e045408c85170a2630d433580910dca1a84088482f88c6116c2338c6309b61194633845308b217440a788b10891173e233845b085a2f9c6328c3d18d208943598e4b1cf911c6035846708b63194035846708c6116c2388e9b18c511c6216822308e2178c41788190ee601ac233845b17ce39f461e447180d61194233846308b61164355847108a6318c63384db0b9d11c60358e750d56088c231845b085a3b046138cd1024639f43b98819105e17842be84711a723b0e1ff849d08213b0626d8dea9ceb088c233845b08962f9c61e8e7518993af674887fa9ccf095413b440f87fe103a035c06b1cce345275dc4f513d53a3606581d09ceb048c2384e738806174c2244c5f8baa174c3264471885e01543b98819105e10b46d5406b80d611c462f8e8d1c4f114c0a78e9698bf01ac2308c5f1c4d39663818e7498bf1174230847100d61aac2298c5f0292316471ec4db1c79317e238845d00d6317c6ad845d0d66357c22986ab029e15b473947a18fae1e8262fc47108a6117c230806b0d56116426d8c5b18ba1acc62f85630b9f277c38185170a2214e409e80c502fa0e9c61d45cd8b9e1734326447180d611c472c8e8c9d4b1ad46aa4e8d9a9a1ae46a44e5980d611c42308e2798b61ae462b48018782067a238c86900d611c44008e271d1a353460c86b31aa215c43558e591a56051424e851a9d1b1aac22e8d5b0d66357c2b881451ce7124c28d4e278d56136c2b281450a2d2006434844b1c4e20046a68e7318312006434842d08ba30746ad88011a5d389e225847110d210b47138d4d183234ac400c01d100139ce6958e59803a10b4400c80100a5389e2308c5b08be1184225843910d201ac22c842f085a10ac3598be518ba317c6258e6502ae05cc619811d1c4e36aa6dfc0e5039530ee259875488e311c472c8d4b08d23152413c201179911c6413806b0d56136c2388d4d0d6639cc6a8447188c2316c2308dbf08be21a403584590d6630ec5f28c5d18be0f0473e89df0eda055c42a879d08e2067a739c5631bd7124c288482790d210b4225882708c2353460c8cc71a56200473e48279b7e209c62d4dbf9876048c5f24827889621a4217842d17ca312c02a88018ee620644178daa834337ac400406b834234540d08ea500d51d9e0a2851280d739cc74681a104da10b46a68c550bc611a44168d4b106e20340358357104e352421584390ece323c09085010a06151423e80e5028202bc0e581d3135a26ac17f81770e8e0fb23b3c173025e37021abc4531b7d01ae21681a11a9a178c4168837101a1f4441588550f561d9c41488530f1a31542348d4b08d6353c7398e8d08b201dc5e68ebb1d7a35242e8806b191e05cc09784e7021a005c224406b88d6353c2e88021085e10ac090850308fa0d5c13a806b01fa022400280350282032c054435783f63a0c159823706ae0c5410d4ebf89ce043a75ecebb034231547468e7300ee2f34010842d1a9a178c41588550f5620a4429877708d2352c2358d4f0292159426d85170a2619ac75e8d510dca0f0c2e7827704aa3ada75ec66b18aa11a46a584db0aca11ac6a78b5316ae116421786c50e06277c29c815702ee05cc23b806d0662193412a85cd04393aee0d08c551d1a39cc03b8bcd004210b46a685e3105621543d5882910a61e343bb84691a9611ac6a78459087210ec229805d1a923aec7328d510dd20f0c525806b04ed39962b58e649d7731542348d4b085e10ac0ab817300da323c12a812101fe0c5410c4e739d1a068473947098e1214fa75cc6390c861baa75bc4db0a2e144c33586e50d42087275ac7030c393aae33086ea9ce710bc2168d4d18323aac62a8e731ca20474234801d1a92323c6a58d2b09c215946e2c44b1b893ace201864c9d631744757c237042d3ab641585e29d5315242804e9f860e0fb274ec42f085620a4417885310321e343b980fd000a015a749c2c101553a360d08ea51d1a331c1e08127022a10b46a68ea91d5a3522746ce9f078206847498ea51d193a4e0d08d15034210b44348e9d022a331c1e08e930246049c60f8c1b1d5b178c04884e1105a044441b83150fa20d4c15981829d5710bc2168d4d1c9e3062754ccc70232323a753c2b31d053a961118d4c9d47139c0894e8d885a3a34415882d10aa20dc3d587d104ee0d5412a83151d4308dc10a4e9f8342) (ReplayFast.packedGroup 6 0x104400981d90b0e00fc6fa81b11b8921160e7883b82ae1dac6c7806f106b00a468a478d8bc21bb62c08d0a839f15bc4198b2d1662073c3bc876d00a6007468584dd893a112c6e2849b0822137426f85870c99073e6928833177a1bb4691883b1a4e073c2708c7f02d201bc039800104aa014c3b58e7f1b1a21120e7c833106a073c4198bbd028a1dcc721878d0ed636346928833177a1bb4691883b1a4e051412a8e7f1afe211618a884509b201bc0058102839f20cc5de826d028a013c5e08081039e0edc600483b809216ec12d89df00a60004003801d00e2342c3bc8dc5099e1fba376c8330aca136c37687790eda20d6029801d1b8a342a376c14510662ef42b284db1b9a1bb4038800100a61dcc721878d84ee0edc70946ed8aca136c692814510662ef43c68d2708da14fc29d87e31b9a09542e88e7f1d6e361422586ed1a16004c00e80530ed61fac430478d89b615942dd825b0f1a14fc377884d106a20ec3b687811c33014c704c00100e11e3621a88591c7a1e343bc4dcd84da013c5e080811cee073c3b9876b076e390c6c7827710b2096c29f8d2707521c0c73a4d7f9d0a31fa4efc76b1b1e1dcc41c80490b76096c426807100e6149400687be90c3345425080291b26105412a85931c2603bc02288370c3521662368d271a2a215e12d8d9290ab05a43f88853801601ba426c5bb04b61822422c15701ea05a46c28d230aca136c236853e9087081c10782ea908300843b58d8f00e120ce69282251779208e3428d7e903311b4732470988da1c223f8c04d1c5910261fb8408863b0a9c18e4317854e0c5a252c67d09491a2633b8688894f19f425346f98cf21be237dc6790df51bd633c86f48def19e437b441587f21052081c04d020503ee02680fa8203013408040ff809a03fa07ec04d01f901ce025807285770a9415d42b5854a0ad215cc2a5057101b6025806c80eb012c03a406f809601ba1e5c38f07950146024805080ab012402a40578092015a3f1c46d13bd1f3e3f187ce8f171f8c3c547d7909a1fc23dec84d0f791f563eb87d48f271f5c3c947818fae1e023f7c8550fdd201e41188069007208c401479590461e523e8c8590fa1204e42c88568f8f21643e3479790c21e5a3e9c8190fa5004642280108f7f214c3df47f590a620ca3f9c853102518ce42186328fe3210431944338fe610ca3f7c7f108651f063fa84328f7f1fbc21942cf8f820b3a3dec7bf059d1d763de82ce80231d740084d9388ce012c6c94d838d06386253ac6811b9920de39e8e088b3f1a0c2cf47138d021c4a386c6810e1911ee200847a88170ffc20547118d021c422cec6830b39168634185a08b331a0c2cc459b8d06166a2bdc4030af510461ff8410895f1a14257449b87fe126a3fbc73f1c191dde11c8dca8eeb19dc53a461387fe360a011cbc100460fe400d804916622cb402887750ed61f5c42987f70eee10cc6c9806f09a209540ab8d23042e15a430984ab088a10ec2e985d50c9a106c68584950815205e41b8816977b2ef468a4eeb845a085a071c2eb01c63ba616080a69dcf08b40ef449b8896126c2c784109beb137c6fa4ee5886a10fc2894839903220e2761c44b1d853b8e2108bc09da7038476943e387c63b72770c6a104353b760158edc9dbf082c0ef4ed180fa3b421abc07706ad3b7601682ea9da73b4c0544edb80f60d5a76cc57d0bcd3b5e23684db0aca14ea769c013007d2ef65de8ce71c4a105c6714bbd9c4a3b4c03e8bbd1a16106c5e04bbd883e105c5de4ed39da63b5620c8d0a9da7107c20b8bbd1da303bc767c20b008d3b3609986ec9d8b095410b4e2587fe389272fc5d11cbd3ab635c85009d570fac17f8e9d8612029a6fac4dd0c99173e6fa81230b9d37d65ff811d18e11f0e16787e30f8532e63ab8eab0eb11e3e42a878e99033204090812718e1320666781191935303e2e9821c901737d44054beb99022fe45f5811b181d320665c8117024a320265cccb9023e31aa3b6c8550ed93a6e2008448881b0ffc2064d139a1a1ac46894e8f843a36161578d849cf725244ab871d12a51a8e351870e98e71ae42f14c01803608040298daf04f12fce6d782768f5b0e9c3d6818486630abc1d6833097d32fa40918119024e2fca5f4cc01025204845f44c01980204746394e4f8d72278a6dfc5570a01203615783308f5b0b5c1f5478d90aa1aac7564471878209da217c5d50c9901ae035846708b610bc6244459823e39ec63f442f88e201ac233846308b6318c632845902e630d42178115023a04845f38c6108a6159426d8e8e885f116c233846318c605cc61a815704461194633842f085a10ac3d6880d18c21ae42f1882910a61e3407f882f862a1744760480d88b6119c2318c6308ca319c3d68e9b1b6a31a40d783c3105d1eb60b98c3502ae088c2168be71d3a178c217842b00aa1dcc3b5881910a61eb43c680ff062a0cec13b870784aa39fa22cc06b08ca119c22d8c6708c6318c2388459101a04546df8be70e0e31840908e7b186936fe08a811d025230d47428c60901b01ac233845b18ca088c2328c6708c6318c2388459085a10ac7278be70e0e318435c85e3105a20dc40685011d8a36fa765c0e1039536fe2a281411b7d3b2611b8db29d8f09547584ec588b6119c03b842117313b0611b821a8e0f277c3834e4f8446))) (q (q (ReplayFast.packedGroup 6 0x1db402a4f2580f6092c6d94f23876e0742790c76b00ad3c7e2c684108e271d6c3ac869b0e253c7678888449e370ebc352871290b311ac42c4f198f2210ca78bc489092a193278acf1500a1040626b81009e2b1dac6c7877704aa364c68a40ed89a213fa06fc0ed01bd1fa63f48f138e560142788c2550eed3c3e1d5880c80473c2c0114f0d8eda0142373c66b0dcd3c2e226858d08193c2638185389e0f1a9c1984f0585d63bee05f80c3003121866c7806e8f1b1e443be806e8047008c606823710c2008c6068efb00c201dc3c64f0383f609d2780c01300813bfe3588d289dfb08c472f4efb80463034685844f10c23a5a6cec46d1b393be624b840a9def09540384ef58d62178a779c1491d8b114c74b4e8d81de011a73ac80909fd385e03d8b2a9b9b3b7401f4dc5846e0182673c23100c12cbe2278062965708c46d9486782820182430c0230282303242cc0211b3d20ee1f4807d03a11f0e13182ea8047008c624475f8c3e14f40e7c59309421052071c4d11c75008e011808b88ce3452011c1cf1a4234945968b3100460234045883b1cee2f040298055003a045408f8d0b18fe0ffc0b8816f0122038c016801888b3135c07f43f581220062045cd25004602340e78d21165a2cc40458e77178203840298055003a045408f8d0b18fe02446e0810b015210e435384e9093e19342c3840c84b31f3c433408d844a2ef4673408b839e3484692876f0ee21da46d3886119ce08940458115023e116463f8d2301223704268810b08860cac04682590a8a13f423e8e1684b3013c5968b3104b21f0c1fa8ce684b313446948e750a92020427e80e108fa02a2046cd25039e34843588d290ae6073c6908d250d6234a40458115023e31fc048810b10c20cac6e084430ede1da45968b310119022e692886119ce08943b88da70ee638fc0e78d210116151412c86ed8bc616f6218850084b3022c69281cf1d8a3482045c86119ce349411287711b4e1dcc71f81cf1a42022c2f1843104b2140a279c12d1ca90fd60278bc10102006c6e642599a4a1dcc71f886119ce08942f3847d0afa103c376408b90c2339c69282250ede1da43b58d8d1b1e1dcc3af8e430e56008c0e78d2103122cb45958b2f16621aac35886af0d6e34a41fa84f304aa095c12c85d11cfe37142de85d9011604b40488dc10656110c046c08d0f8703840e683e70b6f3b7400c408d9782006c746408b862a2cac5978c7f1b0a040407f808d011605a431987c31a46216440c861f09ca164c40683a303fe1d5434385b69b8b01246e28e3a9ddb161c2c7864c9d6f139c40c43f580e601c413a8277004e00941c982f507ea0f32746cd2519ce08940278bc1010237360108c0104020edc746803490c3008c0e78d211a4a01245de88610b72099477548d78e061d5a430c26d0ee638fc395818916562cbc2f085e30cae1ac43578d2907d218942798e3b07fa0fec46b894f0c660e4c6f983ce89e7133c26888191a45008e0e78d211a4a012469385bb0046055c75b886119ce089412d805300aa01cc00387791c6e1fbc27985e290c33adc0ab85bb165a2cc44308115023e31fc0b9817102de024469184d11b9a39dc5e0807d01c2210c01f802d01c5373608a8049165a2cc410f80e304c2085c2228019003e3be403748619d6e16ec0248eed1b9a20a443085e10afa3bbe1058ee69b9b055c4ef8dcd18fd3ade0ab85bb00921dac6e68c7f023e277a6e6c1731de5277e6c684d71dde03f2430c07d0b762cb4598821f0416077c2be85df0d6234a41f48ecf1d6e0a7a011cd251a4e16ec0e78d2100922cac597802319ce089412d886100a601540008007022a01c422c87791a4613443f7486184b608942dd87730ed6277c71f8e431072363c2f1827504ee2134303807100e61ac435781eb07260bd437c80250c131ef443240239a4a349c2dd81cf1a422cb459888610046182477b811f08b231fc69184d11dea39dc6e68bc09deb37042238049043e3bd45e08217004209540388ef98ef237143f74ef7965a2cc47768dcd80fa373277ac07d165a2cc46e6c20b01c207241ec8dcc8c1316ec02487730ed638fc30485e30d6234a42b58ef39a4613443df8dc587f23452304c773107216ec77982550c1215a469186f11b893bce10f876b0092085c10a8447062a370463f811f1de3363426b81011ddf003c3df4023822a06e40de80231d9e3bb2011cd251a4e16ec0e78d210ee638fc01185e31d8b1ac46e2c5731a51008e3b58d151a4a087c0de81bf022a349c2dd81cf1a4201241fc87bf09a2348c2b580230c52082c15148619a4e345469285bb039e34847778dc51d8a39dc4308bc09d8b0fe4024821f10c23bb408f845918fe348c04884d10fde04343bc84471d8a364a777cb2d166204546e28eed00fa03841f1c20b03a200fc1ec83e29ddb2f04765c01b00a1371601483f90b7601243b9876b10721fac3df84d11a46165c30284150dde128429e483381c200fa3c6c4271781073e6248833039e10b40a28d2508d2348c2b284db1b8a342c00e80530ee638fc2f186ab1c7a112c3c64eb7817203b41d88e6584c20baa716c02100dd373603e81c907c600fa6bfc2251ced2ef610f8e5e90c301f47654845804201c20e7cc49106605145968b31039e211473b80531782007468580e1093a112c24d80af0152) (ReplayFast.packedGroup 6 0xac40c150479a12088c67440bb9b0a187205bc0bb016e0062822c01d00a5410e2308070a083099c13482eaa07f052c81ec6d90a2921566c68d8f08d2215281dc6211f9d40e6342867f098d01b6010806ca06f0ec41d68e7ea06b11840395033a05e40c45e28419179940c621384211a5540be211902d883a10a45e147638ec62172815c5ab147940a6223843f204f1a0c3408618a04b047402a5023811e029a810c2dd005e392280fc4930a29345613b8bc11b252d8e7a787f19b161fc253fcaed1b262d8a528c0af01520ab468a40c7818e29542d98a7e818f16d42d78a508183031c0608018a03b11f480b501b8b76117c3df501980422186430876aa02f178480ac57d081d404e11285e2a023214c07e500f9b5213fa28dc4d108ba1fba28ac5150872146a806c117044a01527fcc76d1b1e3fe402840c3818602e4020500b803a3ef2804c6f10a55392e7258056a00f172c10d50058f262042801c45500c5400670384729fff039c7fec2bf014d3ca603e8f289ff71dcc3bf80531ff300040374ff788763fd6192821a9fe7047c7f8c01d00a13fbe0488fed864a04427d1c4551f453fae15c8de501a517f66f781dc8beb17d421d85fc8b4318442d0482581aa15743c5c78b10491a7e34e869f08913fa60d481849fcf0e7c37b4fe58ba23baa7f1c3a310190dbe0df836f07dd3f8634986f69fbf196417b8fdd868e0ada53ac7310766185453a4fdb8d4220341d587769fb31c6c1ca83cc9faf183c3884fd587260f327e9c0b101a13f4608283309c031c9417c86891c020f327e7c5c50bf13aa62688ea89a47012c0b484d91a4601ba7e6c4db08da11227e5c22d088e138426f82170436098c4064f4d8ada3d327e4c7bf1052178a7d2cfa51b813f1e09984e10a253f1622385128ac7158c7844fc389ce3f0609a8dc09f7f006c7dec12500a13c262368f089b8704b46e14fbb9c7e17827d7c7810ffd3e660ac806e9e9b1b542884d218036178465bcd8900a531fe26b87ee9783363c3d445d99b1e20d2046c0130089017e2738184806f113c77c4023811a3ebc5e0805f022a008c65b8e97046e371421b843b08a6085c10d8d210756046c63f8091003200dc2ec4f3b80f2339a692c1db015d348e3c08e3a9a2b023c1754d0b81d602a2624c6a110192cc62be8612965b004c05547c189ca3e62045ce3f0f81017e02f8f3b1e9a10e421b808b18fe02446e08111075a03a42eccb2d1662029c16085b68117017c04587791d221f943c78f3b1892348c0468f4d089e342c1fb84551a4a114c690804b09ae03f4044800501d202a468a847d08ce140c20485d90fdd017e04587790f1e3124691808d1e9a114c690813500be31fc26b80ff062a10ec10d48358052119c037408b906a3124691808b00dd20d641a8c489f7302146e24d23804632dc0ac8c7f011a04d40118cb702ae058c6e084e71a453d3677c8f4c9f6f04d474b4fb59bde131a7d9c5b9062a3b0241fc4db029e20fa7d8c1db0a813ebe2108d149f5b096c0394d9f88d6367a7d5c07504aa08627d4c7f310113e9e35283af0e193e961d681109f4701e47d0c24b00c93e7e27584e90b13160c2c4864c9f3b03b47b28f9b8f0220427ccc5d508913e5e0ab80729f2b20e43bf4f9382b238b27c8c23100d13e3e227883d80f220f27c6c5610a213e2e22885f69f13055c6e04f87812204e479b4f7b8b7617827b3c4d51c653d161ff844d081a102c2c18f451ef63c5a079c0f31ecd39d626b8f5f0a96363473a4f85880e252a2e3c48d0b8d3e0e26d8f818ac2144a7bfc40f008a07640574f7d88fa03b62a580ec9ef713ac2244f7982723dde0488110811b02346244f758f9e18ca7afc15d09b203f278ac56d0a213a4e0758e92981b3bb4208408d981a023478a801d1ee93c566068f5f1a4202340118cb7024a3c527bacf0b1a1502360468d149dff03a47b44ee3891e3bb276ac4d702b21e3407e4d9d81ce3b72046cc0d00463d7c5968b31011a006c00e8bc11a1603a477c8497081e3da421d8013015202ac0aa82c103b63b74195821a811b34940148467181a008c65b8f5f1a4204947b1805118fe1dcc3b58e3f1b1e1fac6c9806f1eca055c69184e71dc60244089808d1da9349e2e68d9c811b03a412a8b2d16623be424b84350876103c055857d1eea128420a85930b2e349c046861f0bce1c0c77f4f758ce214ec26485430ace1a3c18283af1ee73b740224f7181d603741754f6f9eca3db60ce8f6b8f3e1df27afcf5f1a29395609c8e549ed30104022820b01053d9e06d82ea9ecb11a40b1806e9e6f124c07480a889573cdc3b5447b895611ea7b1c02908ce056408b8f6180de36440284f5f9c4a3b527aec5d11b393d6e10b821b1eb307bc7abc3ab04d53d5622a823f00d13d4e2e48d929ea3098410b4f4f88d205a4039402380463d3668584191a293d2e053867301513d2635083309e8f15c428b45c98ef21db402945c78b92171c3264f4188a23d0276fc58d048a3b7a7a2c5c90b8e3c5a7a1c5af143d3d062fb85fb0daa18b279fc4eb065e044279ec46910893cee7718d149e7312fc0e94f2f88d23cba79bcd8f1e553cd611c81de9e67137c270880c9e63095474dc5cb0466085a078c0f103a51b6e36d86c91bea3a6c3264f2f82d201ba796c58d1d853cae7888d929e53210c01f4f278ef2)) (q (ReplayFast.packedGroup 6 0xbaa238c22308e145ee06d808f019145e611a9098a2e305748b84df99bf241ba8bbc5370ea9399e1068e66a2eb08d487151738586414a8b8c119100145be211841916ad45b61118c72a29f108c8a7516989ae45a22a1c41916a512de2a184b70a7d3f262dd8fc88fab1f544185161a2c2179a8b5c453027a3a5a8b4c11b09fd433e22990cea2cf0f1c2a8819ea2cb024409b80a8a2c70c9411a8214a2c3457c13c4ff7847604ec7fb8068a2bf38dc3d5515d812204d4054515b812204dc053515989c2043a89bc04d226d3fae2738feaa2af164433881dca2ab0e9c1f55153a06e06028a8c419084e2f328a7c4191831453609a8fe4a297049c2a59073101620027bcc4e11ef145262ab9147878a067a8a2c1230252333a8a1cfeb02a936a66d48056a283135c08f8500a27f0b0c0a183df071544f621c84470bf144ee22f845b17a933862a3855319c144e609280eca26f13643df513589ae134464e513389b2057407f513185620abc08840bf817e02e40534d7d8a9e15646be512f8ae60732896c4e11fdd3e2609b8f88a257024409b82c301593c3e10d8f0f042d138e0f184e30bf5420e2a79082a253110c00c512788be430a878c7fb2109438e16181e2a1bf40040284feb8122044a71ec685018a0baa571c4510dc2052c71e40fb823a03ea008c01108462b8a70fc42d1c3d1f8638d87e09c97089c7254fd985e23faa691c4691a453b5608d8ed49de3013477849df809a277a385c70b1fb138662308e189bc306446f04e23823e388a836d06d02fd3f4e1788fd29ceb046c73a4e5180923942854c11b21511c162b58704a04b089c8125031885240c21b7c2ff06dd3fa61d88fe8a14b0bcc878508180f6429283dc39b21c5195632a9080a07f08d47fa4fdb8ae240fa271c3671fb511ee271847a9d6f05cc75b4f2b8b9641ea2bdc44f08210aae2e9857a802300441554d8b8c9a0b140f14b519e9e040e6c581028557108c5a842a988a2437a008c01d07ee012c15582a9005200443bd8f2aa24b02e40c25123874a09aa890c5cb0bf1387e26885470c02421470f852aa23f3fbc192822f088e086a7fec549201103ae0758ffca23b04b40b88fe50746073288dc6710b21446616180aea22f0384279410185560a9c0804e0b9c16186288ac46902d21e322b2c5650a25444e2a984729d0b04e47424f8d89b63e32190c131064144461b0836b039134a6117831f04c6085268fcd1f1a51436607490d89a3f107468f510f844a381e8618e0721a944362cb89f2a21709642955109813600627c5c5cb1f15441e0108f64a20b13442804eb388023aca881c57d1ef544061fc84d108c61efa87fc5310e1d370e2738dc29e3f13442814f07889a3c7a084c1091e0d43f6248906a8a53058c234854b09a214a27b7c46900dd1bde0b18f6e84b30e6c34c831904b21bda7f2c091021514ee256853a9fb31c443dd83a9070d32ee1328fe48fc31a4c3f08fd898d731ac0b48cbaa1f71a5435e4beb8cba0ada5f4cbe917d543e629080d6a1ef0bf482850f5818a061a6f0c0b105ee37847ea50f38cb60ada3f0c7e10d7543c632a82b6a0df195483750ef9c5e3f82876c6951c6543ae1d98710a0331a4c37c4f2982ea05dc7944ecba0323b2a874c813109142367d78f4e9c0319447004e2389ae42347118054a1cf11f420450e58db2145a871c6990df141263119048a1c3009401387bca1bf1b842fc50dd9102006286dc00501f936be13c8daf00a91c1638281770a7d42ae331868e8a5342ac294481b8f02206a86cc08d1e6d435e7638bc180e62f0413b50d5824a0152869c159022e01cc3bc876d0f1e014400280fa857b0af410681dca13b01dc84e50d184ea0bd413b4d0f9a1e088460b50cf827a01a2866c221025201527f6c4e11fd91b7e36f864c9cd3138409f8e689fdf04dc7f750cb83f64262864c13500c5431e42c825b218941662349058a18b2f0413a415382a6114c85f50c38aaa11ca860c4450c3d42fe1268068a17b07bc108483f88a620fa85dc4730ff61db43c78051000a3d7a85cc07d1d1942de69d90b5883a34c2859c32b04293af675e8500a163111400c50af804a057c03750ad8a0e02b22bbc5770b3142ae40d878100dd42a626b815901fd429e12d8db100a942960a3824700c1428e00580fca14302540b7810ca13f08ec84ec14700c1426e0938800a1330b0c0ee5097843e085a84ac235042d39662368e58a127050c1f0838aa12308140ee508f811e036c055508d823e03f2845cda900a90a8e105807d0545422612785cb1fe9421e2c585850c9942162a3908388ba11ca840c2f30571392e35c85bb1c951bee1d086faa0ff0584716507d88be11ca83dc239043541e643286f8a0ef11541298066a0eb135c08d80fca0e7049c2a584d11d5941c635585dea01f08940294f138a023c4c4084f4da01e0152252c4511e990b3617880d081af02d425240cf81ae0b34067506f85e61a22836c095206e0612835c44f081541a642a876a9d3f0a5c74f5067823a2152832c0e90999121623a8484a0c70a1410b5061822e3fc282fc30907dd41766fc82b8a0b70a441f8505982d238b282bc44b0821415637086df0b21414e0a880aea0a3194c344504f8a0e19ac371504d8a620ed4388504b88a6054c03446778cee0bf405887bca09309147e74183855a) (ReplayFast.packedGroup 6 0x116e22d90c315b62ba2461d263118610a454648c393662a6c0ac88c3043e0b6416e80f502fa013c93082db05ba01fc0178afa96671fec7fc87f8918726cc54d811700aa11840ac876b1b1e01bc00f82d905ba03d40be82b111862bec14a88d900312bee4378e489187230c7244a9b883a2a6a57bc46100be045402a876b0eda363c3fd806f1eca055c59990c315f52bc616d82dd056200bc58b8a9707fe006254dcaf108522a6a578c9b315ee1dac578805f022a015410f926095e34984120821f15e2048c02a4b33855e0ac48ed4af79b1e118415782b1166601bc7b2815715ed2cce00f92410a862ce257bcaf71d462d7a554c24324c126ce55489b3166604d402f4b3395ee105c01b8af2955326cc1578aa924d63de42308ac324e649c24d9c461242626cc5618aa3a4da26fe230925c93670b6416e80f502fa056423086470c7a0abc15682b1154601e443789b31362006400f806f1b1e1fe493a91870dd626fc599527588c2430a551c15908c210a455185550236135c936879b1012067427f80cb08fa4632939cd8f24bb1fe486149bf867a26fa909d25d05b20b7407a817d159605645688acf242649c641a8ab6a427363c56390578ff241f2568c2af24252b1e3bc8e370ab2153c5688ac70fc62b3c55b85bb082e415c559526fa4ce2a5256dc4171c4a2b6a936cd8f1b1a214a935c157055e0ac45528aa902c6044c2738ac680bf0b6416e82af0562042c02f9130a4d309149304b87855e3de47128af3084a497c54745d98bb21daa57dc2af05622bec7518b8695272a549318a92a4cf0abc932c233200d498e1169260952710a45495261841648626ecc49723192c5e2128dd8952b2c7420f8417152a2c5c24b9258a4bf124c92c525d829e060a92dc13f24a94966074918ca4af1ed415b425384a6390292ac4e12261494e02c8082a4a3045c64840098012003480d524f8f3606728bfc57d08fa103a194c091065245fa304c1270c1141c636c8022a0af112c2488f8d20e2415a926c6710c99492e6b6854b1ae5492639580548b3f167c2bb81dea48f045c6435133812602b221fc43f0a313c6626c8f1922653e0e7c1876ea48b189c92245059d221412838c57d20e1491636a85f49f4311547d052358d6648d2921c6b123f5182635c8504877f0efc304524187fe39228c3c247230d48fe21184191a993e0e3f38408907703bc2b9883a8dbf11447c144a589261292366c6cd0dbd35f62aa8d7ca47b155c6b3523b845e085a6eec63f1bb948e60a182c3070148de246809301512e6e5cd8125022e2e9a3b3c4510ecd48d61e28354a467017c088523186f202aa6d6c5931b590826104820305d542ce13190b290a705644299074a07b124c81e522f81320442916c01903e60baa915c11f10a93b867708f0ea45308cc2fc456589b605142b24da9803a04a46d48ea98d6a3aa2913c15d186948962238518a4470a3c14182169da701f476952218122487e09680a6a43b056483a500989ce3fba06dc0db1b992ed608f8c9e97372e6c5da464388f619322dbc46b09b205a48044579845a082c90c8eef03ba399c33885910c82100c32185791e1e085c04882630b6d36760218d9d008d486e09b8dc0a4330ab40ee521784c60f5414f4dad8ba236b290ac20b22f13fb609f8feca3a70ab48e9521384ca39fa784c5671e11484612090988a87108c2a1520f884e10645eb520d884e2f82905c2af04394826094811d1935481e5a9841b153d32de65b85e6a31332dc8c4520588d21efa901cdef03c148061178e5ea3ff3b448a8c42322a1465e8cb87729f771dcc2dd8fbaa3fb080c130829ea03f051480f51fb8b76177a27ec43109f947e635989f6a3ef08b410d4ed3828a3b4a8fac4ad02ea14f28f9c091237d39862be8e60a3e315f477351ef8cfe1a043ac51ed8c82164265bc01d196d44fe120913ea3d705cc08751e981be3732725c1291c95479e0928dbf8d6236fa302c6790cf618128adc2c322b510be10e8c0f085d44162a59104a3cb10ec81f503d82a240f28f1c5730ead45660999158a3c30f8409881cc9b5716ec6d5501f8ade407a8dfc0e5092646fa8efc4030031477620c8d4ea3b713840894f5f822e3d7a6d8cdb1201d472622f91c8a3b303a48b951d781d2124c26651d58baa085a8e9c2ff05d547461578e7ea39f050405351cda07e008a087d03f064a04c4223810ea397126416480aaa39316ec30351c7858202ba189c2c10625219e11b8866a38b1a14340853ca387088c35c85e6a383165c4c651bf828a02a28dec0e52233050c88c51bb8d72048428051b99b0a39fa1c5c38b04260e128dbc3a507d946d61af8373043546ce33f84caa3630f0c66b51af8d561452753cea706b146b62dd84650f7d46ae2dd84650fdd46a611186b91f91469e1d48710a34b1f541ac447b891611ea8b9c49322e5468e0ae84d90a5511ee049847aa34310ec757519f84461ae48cec5bb0bc53c0e12a8f0322f1466e2be91748ddb088c35c81270dd93dde09a8f769dd340fc2238fee81cf039c774519986f207828cbce3f0bcd465604a8018a3270ab40f0519188b6117467b518f849a461a8c6c2b1055a02aa8c5c00520e946262c085e6a30f0534030518593ea27ce2d589f2a307036c04780a8a303083410282eaa2ff04dc088435387861acc1a9517d8172)))) (q (q (q (ReplayFast.packedGroup 6 0x98494d8eeb0ba6190a084c3a301ca027c155810905ce0614736843d221203a401742ab8d4e0c0c1d180e507d608b413091d505563f8a353c303074603941f5905f0146032c8e98ddd1fc6027c7428dc1045a110c21c844709ce085c8848f91050e09fc00f8ee70afa27b435385450e9244f450786f7155a2b145588aa7159a058c35c8a148def28bc58586f715d528be51986f7162228bc5804a3395de2b64517c2270d72289a507c9ed1a322b245c48b8d141b089c35c85bc8d4f3e444f686810cfe18d4342875313ce1bac78386a693db27b45568ac5024e2ac24f6c9ed166a048c58549ed824a04a458046a796ea108c5a342ab85ce0b241568dc108861a9c27489ed221219340ed81f7055527b62218447221207cc10b49e793ce27b45178527146d27b629185211465279e5078a0d0a3e285a4d6c9ad13ce13dc4f6529d8b763942687cd0f04460894604529b874606ac0c2525d83de49723d2c7c70f49493e0ac8855249d3396011841d19c94a6636a901e8b9300742e48f64a52f172c11c8f2b0bee17e42c585851dc21a84759864d09d211224dfc46102b201bc6c789bea52b058c7d6529380464a4620e84231a1139f61328e7ca4b707dc00c4ea1846e3a82832c49720c93eee0f7826a90873bac11691d50876174c1f1ceed181a193433981e2841f3eec02a420781de42e4107820707c605dc0ba8e3d2366210a1f1c0ef00fa47141f14fc588763f1292ac5cb043131ae3538f0e986f31ac61b4253829a094a834c14d09d5159624985649a0f05d40bb91808d831b046834fb5822e3ed282bd01b20ad3ed642a876b20c133f656d8493028a15bc8c19237095e3ed2360c41d19f91afe2e58f0e8c632c4c08f906887a704d47aa43cf8d7e18c436042cb87a60b2c1e74dc7a4b6371c92a8a70829336cc0a48084a51f3d947d79082a0ef112c83b40f18ae603c292dc6ef24b53d1e2288f46a42f08bc90b51fd845a47f2670c55519c12136235884c971f0c2c5c74fa581223e9215cc65f05711a661cd8698a2f700ac8bd4fe981723fa2583c45b160d2dde4618b768ebf11b43af4d1b9a36008a692c44f01ca050424b840d1a4a15027bfc0a900263dfa68dc41d1a354a36072849709e54a2e03d812f19cd49e603d9278a513148468c528788d2012c6c787bf001a3d92078c3e701e146b61fc91aca50b047c235815913be1dac7de8001000a3b52941c17b06563faa80bcf4d0ee611f471f9016a503370c63d51e387d2478a68ccd1924ff1074011486780ee219a861c7fb21861fe293ec159141d49ee2118022a4f30504673408b8b76022c7bd4e399c72215a93bc3c71a3d404e2dd9012a4eb0c547954fad88d63eb2939c235043549c60708143039149be2cb85bb08ca181a8ccd19903bd49b630a83b30e1949ae2dd8d22a4c30eac10d525b9b8e495492d525d876209aa92ac71f24a9496e38b8a6ea4ab1c94545521f84fe0c1c8db4f83803a3e0c02b47e9803a1fa420450c5a18a01c2909c3a31d3d482e27081390a2544e689c81251f3a2044000872b1f7913ae11d8540865313ac1944f478daa3d1a8f3c57d0af53e0626d84911f01474612d82769d7f450c75f51cf82823d52861c78f1b1e214a7b7c01d07ee012426b8f6ea0ef12742b24f6f8f7e1dac5894ef582e63b3246bc56b11ad1bb62aa90c30ff63a4471b86ec93c71ba41f889e29d6b089486a87730ee238fc6d38ef50862479a6c4cd8921a93a560cf833b2209386609d90be8bcb056441a45bd80aa1dcc3b88e3f1b4e16f42f24dd9828201dc5974bc1856e04ac3ca87b6971f1d3470a42b985e20ae25c5c3ff08963f3234cc69906312e1e0ef830123023b748ca4b6782820212589c11f00a12c3e08e822100ad2c160108f6e95ef116c59f4af195ee10a45784afd855e0f7c120923895ef3b4422d4aed855e2ba6116821495b705140728e9481fb1e3c07e4ad7855a0ac4070921e95ab051c7aa4ad3855a0ac4707411389ce0abc1588112959f11b475a4acb855a0ac48e74ac7828e41da561c13324a92abe070918c9187476c461842316912aae10f8afa954b095412d8aaa9187116c0728dd8822705cc08947ab84aa47422f1c26b2415116e56d88c3055e1eac12a845b154a096c73f8ace88b7476c46185e315aa2bb4112845b0ff61db402a900d022a017c569445b8bc62b5422d8adc8bc71eac12a91db11860abc12d8aab044a39fc9058b130b7210ec22385e300a640340008af715f9178e23087730eda38fc3fd85e3218611cc3558b8b0a8a14442488b4b082e2d9a555c2af1cfe2e3a3d5d1db15b6230c1368afb043e1eac5658b0f155e2bb23d5c7ab083a2c123d5c8c304da2bec10f8aab155e2b0c3d5876d21aa40345c38ae8958709b457d8471046a2b5a557c461155e386403987730eda390c3fd8277032a11ca557c7790efe363c3b68e430ff2015413b819908e52aae461826d15f6087c56d82d905ba2aac552846124b62f0403983c11b1e2abc3fc90c308e62b0c9098ac6a4b72a940ac926aa427496c0be51db855e3caa7fcc23d1d470abc80349b38c9618f4156824d13653a86032843b1d812bee16d82d9055e085410d85d104d52b6e4618a9b84da0b6416d82af153617441358ea095370abc7604a93810a3b22546c4310a0526ce2c881e291872a54549926f1185) (ReplayFast.packedGroup 6 0x332a580cb010b1a2cd45a1c4230832331a246c09309192cd665f841d197912360a882c3091a02b2594c85510112c8618f826a9603087c11091751d46172c1368b01042e3cac1d58b210216077c0f1830103de0bac1d880c122f642f2590c1e30b963cac3508ee1042e0eac5808ea30cda3acc0118b8708522eba58ec6131dc641aa271c5cb089a3cac2c684e2962308048634b0b85a609aa582c4ef20252bf612d8829106238fc00487f50f5e1ff442682770e4241f2577caef18e12bc603c918f16563e8c2bc4aef883a31ba575c58d22e92b760259204831b06347ea47b9832e380206bc65301ae1ee43444ad985f2194c0c88fd31bca0ada568c30b1c290ec61d88f04959b0ec48be4acb8cb63f72166c19b07990ae615c8de505992ace2728538955738bc3c140d38166034a253c0b308ea129c6f380d2952f0dac624464788fa479a089c2ad15b6287457e8a83158a2d0c59f8acd1692286454b8a1d03ca191c31e8b250dd61ae40728acb1566006c1138129155601545a287730ee2044c71f8da715e646748a08b4b0aa62d3c1f488d6959b499c50e4ac98b7611ac71d4ac59432481c50e91ff08b528665418a1d24d22862541ca1d24c62a0a558c163134d2aae26885471e252aa66c88b04954f1c0c65c4a9b837629ba54ac11702b2269a541c2db07fe408251fc1151e19079651f8aab03c9294e03d8db2947f079410f82af153521064618b5283cb2a0c0f247ab908239da0f2ca53152a2af454f87ab055e0ab41168aed24ce47dc1418b770b7228fc0f24a9ba4320a0c10a4a95952a1eac11887ab055e36cc1448214952b294c9038b3e9507498c3d54a5395e21eaa51fc57d1a411a5e12d846b2189002622f85bb10521fd430288310f5e363c12d884d1b3e01cc13b90d1072a002429290e10d2e41e251dc2ad0562368a3d5c7ab23b618aa3d5cad10f5628ec16882db04220ab47414a3b94761eac51f8aa9163928fe20e8ad1164128ee54d87aa9473224450fc71f11191eae3d58a1b95ca107456e47ab943e28ac1368a390f562bec5a982ad0052119c6c990c50ef21dfc0fd8a1b0eda38dc7218b7704ee08d40f08055004615f41a585e69473287c515826d055e108c20e8e7f15f6095459c8e25248208d45ad801f1652410c0948f2694572af420e8ab6943f2b4450eca951641286e15681fb1bf6077250cc64b0c7a1644105919293e316a44c349ed828e2cba4f4c773139238fc23e91af0bcd276e29b83b5018a1c3c32284ae873b0e7405887648aaf154c2ab8cbe939300747108408937719c41568019216244a43a8c6a91d651d3e38b89c88e930e9414283f28d4f0e9414383f28c8743bc4234397872e0c622e7ccc924a2306a10cc219182915ee1d4873907e512e608d927c874343a487d431b82b22cca181c2871d3508669238cc080770b0c01d410b886e11142fd410987320c6a04dc5230742406201dc303021600ec16f86428077042c084830313da1a9c1d38219013e00ec6f784b90b9e1d3c3a180e9147e026c0ed87511449026e1088a390b66287201dc2190136027c085803b0af6378c3a4403b9b7600ec0ec88b70b5e22f400c48b7916e00624d6c43d2181217e22684108ea3290c19f8a2a8e93286c50f457b8af616cc7a1457b947616d450c42ab90be41ea10cc6a7074e042408a8fe50556042c0e283f10e9204545298109014615ec10c843b0ea201a210cc10914a608643a8c1db02160aac0e283f10ea21d3c0ea80c68af704545f483e5043910fe21a843e8557045435383a714a6042405180e51fca0aac5f48fc504390aae08486a7074e042c07289ed150603a408a8fe5014614542bd89ad010a0aac031900300c229540ed89db0b0226ec4f449db9a36336c08c8ca49377276c4dd89f10682063c61b457b9f6215ea4d6caa7135a330408c8c86954f343463d811b19652a0e71381151eaa19b408486eb0d3a3b024d6c127024231b2155c115055626b252ac435087214fa353c10b0d4d294e0858303074a190a520c2612162087251ec123023a31b24f3c4370886144a2e7c74d1bdd0f9621d922487b7173c01140d78a4e035a164c67f0d021d4a150c2a11a26346a150c6b50d66350a085c10901460ab4150867f1bde130404f83db07d20f943a687430a2a026c10489e719ce0b240858be8859322ec50e82c90b5a28f24f3c2a11bde0f6c08484b90982027c1f487430e72028c28a809b01d20a444f9810b0a7a01fc2a092931482279c8a8902f1a7129068178c8085430424150828505220852519ca330b5216d45294a2f948240ac50e49f3874e28ba150c10913e60a841498214947f14f44f38d18943716a42da8a1a946f0ffc507c5e90b2127b634083a923a50a864f98a0f054227b40ed89ee942b477c2ce49f3942a283c1438a3713e6270a51bc3a50d0607d48e94a15942a0a1c4fa4a33950616b452a4a2f821605f250ac109142a085250fca1f0b5a28fa50aca0f03b60a4c0634a0f83b20a5c14c89ef13db04248f8827f051608524f2c5a513c91bde37b899493cb16bc541410ba466042a37bc5b111dd1a9e181864381ca0faa164c1f722110aae27d84f913c9042618183a301ca0fac11681091bba09848ea41098746039404f82ab030a0e8c072905f0592159c08442c986060e8c07283eb0592027c15582ad23a6)) (q (ReplayFast.packedGroup 6 0xddc85585e90b2643b4222843d0dba187c4708891111e1c5c44648e1a1da0ffc81985a9041a267c4d0871b0e32254c4be81c720551b7630a877686ef0c0c31643619ef22442181c6dd164a2d2c36e8b030bd217ac20183770b320d8487685fd060623846f34d119b5a2422470c8e11a2216ac6d64de7a48e23ca6d6c99f0692254a438d1df10e134461ff8d090b2e34425a5c6dd160617a42f5840306ee166474d90ed05060a1c2fe924096071b7420183770b32111458189831b5a085c1418b4a9b5b0a3c5a5c5b311d92c961418e9a9607111421b8b03046617ea581c6dd088a17b410b82830b4a16b447546dd84da0d841bb8dad0806166487683ff05a20b640898b03164a2ce45a583ef078a1b726d6c43706ee2d341b0843d252d2d36201859907fe2cf48e08b4c968f26544c689f38b5623ba1bbc3770c4637bc378830f048a0772378c445086e377c70a86630be518f6168863d1c290dde21e86231b5a0d841ff826d241e10f42228623204e10dc201898d1b06167437b81f5130a41242228437080610f436d869b1bfd0d86876844507fe10f46f38361169a188c813436187fe2cf4340867f05d21a0c221843d002e165c4c789930e2e1c7c3788991129a2d1c1ef836106ee27cc7385241a48226427a1c9090b52240a470c909120616ac4704de78492111421b8de703ca1b2c2fd84011e85494638d8952a48f239439288f0a483263c392894c9bcf09b41ff920f1bcd48ce4ce89950e3e25422abc5571a6e15646605231933626543928950a43348644bd5225911e06f44bf521993361c8c4ca520f82262bda902c99d0e36266a8f8c1631ec1479e69a84231aa145f600a801721b943b68be841921d9477e2d5888c896f110c21e84b68b9300a42e451db9b0623928e9c1f10b3546ce1b5821aa35f36ec0ee519d9f0a25128cac0590435464e222821a973f15545cf517d9aa2108c876515583aa0112876c3ff1a7e0ffc8764de7888a10dc1248de6883f483c20f513387fe40ca894c41d184543be69f90ed883a34d2874cd911ced4396334859090c30074110886100a538ae458893306822552066c0b10322033216bc2d71c5543862ad878b8f16033a863c4630052058c0378f6b9ed62002862c511014a145a860c24f21312ace85585fc89cb1bfc2b484e50e0a2acc25690bda3023dca596cb2d1ba902661588099210d42c62b987430382131a5e5c1f51bc6186252ec5ad14b9107e5e5841f1a6936c633f84c283ef07dc2ce4697844a1a5c12d80011b61279e2f6873f0dd10c3618689e6a1271a6c330872f0dc9423618382991c690dc61b8874705fe0a1c8db4b0382262b145418b02801300248ce5079846a0af282fc6a10dd5416e33185909ef32474392891a890f00ac8ca40b981720ed429881810f763de42ba41a181620e4c3b240d388ea034c0d08486a05f19443918688a0570e9413f83f29bdb0bc432d834f1bd940863a18ad0a00741bc42487b30ca940062868d94820b04141d68a969fbb15cc6f74fd3860e0a2c1f64fb18d76495c42d4b8f8cc62e3a6fccdf9056d3b0e876812b0f2a1f322f7c29d0e7a2eb42f748078cca2b42167c67d059e201c254479981ee1e6272ec2f121e5183607b860c9b5f005c0534d99838236625d6c24f0c5d183605887988bdf0a741d4873d1c52416c0d785ef0c5a185473f45ef8d4a1eec6c2870d1cf2139c00b860d0bde18ba5d5c2ff06da0fb230ece3122a907d630c81f50c392e9e226858d0bed2e7e23090c308e52e760eb821697370f040918dae959b1a148d94a91a11a4212547c26524750f561ea8ba493cf07bc566469f8b76397226fcec3091a3bb224fc4df0d3e14621eac11507aa2bbc5cd8123173e108c5d08a91151e3b0c24e844b091a3bb42c386cd09be14621eac3d513ce2e9c0948b9f15d6108c5d0448f8dae3dea1eac11513ce2e9c0948b9f17562e747d8848f175a154c1ea862f046a0b0c52f8a5b13a6070c0e380af24721a8482743d595222a3c1ef91ff048244fc5d0923907aa1a8424f86e2891f08d416183e115222a3c91c90930d42108c5d091751dda123c8994b9d95222a3c10f8225173a47fc8ba832717423bb424783d49f63279c5d38129173e1ac45d686ab1ef70b0c11a909293cf0454072856f203e124c77289e715222a3c2118ba11d86112c91b869f1dd93d0e19390869e1b15c48724f05a002403a771cd8f0b761efc0068d9e8e5b08d43964ea38b9608f41544e33a01e36446cf4bc189ee2f02710d231015137ee1d183a51cfd379e36585f89bcb00f40554dbb86ca086a6d1c6cb049e042a6c5c24f21c5350e0a690be9a43084c35446cf8d861b3c75946dd8b2e2532365c6cb0dba3aca689c4310bbd31b622a8135219231b40424cb98276091c2a04ca5842e0a048bc4c718072175400c4c6f8aa216da05ec0bd095d1e661cc8e3302d61e643e64c6d84963902103c569040d31261128f7b105220c46c7872b1b3e00048074c3780022c4a60ac13909c23a147d28184975f3b842fc47398e721c325c6c69502110f5616180ad21c64264049808f1dda08241ea83230701040e0b4905909b2040a585c7f120b108460f78b0b04212d6e7768d8a81fb03f43bc4b4f810a463a5a4c0c122f52c061128b01168b2d1466945d5a2f2023c8c043278baa0c9c9394b45883a) (ReplayFast.packedGroup 6 0x25541ff84030b22198c4a9871712ae22ee4f985a912990f1e22288ba8543229c1e3844506da0a8445f895485430a8487683030d560db491889530e2e255c4f9894d0b56379c849862e85430ffc181840320b643b418183ff1bbe0a846f7919903c63d9e147862e9b770de46dd4ddf86da25424a0cab303c50f1e45383ff21da0c0c1e382a1046a250256cc413131925061ff90ed06060a8422291af07fe43b418182a1088a25048558dbb03c5250687687250d560db422292311bbe49f21e3c445078e229c45fc3030dd222ee1bf91b2878f22ec453836d060643b41ff929b2462267c85b91c1254e2b6445f821f07fe476c923837906d209348cc892f128215f4852838f0bce1ec441688310f8a369c39583c719da300c28091411ecd0f1e1e3805517f54a9e4cf840303ae360c912c9890b4649028e0d0ed133e1c7c4d1836d246211146ef509387fe082c8194e118606100c1ff915703bd377e10b844524da1a9410d4ad9a536489245fc295111d22ee45d88bf11830c0c20183ff20b637bc0f0899b051e377a45fcab31bde078a45dc8a70606111437486610dc61a841bf821a914f0db418190ed1162229c45d88bd15b21c9c39088bf1182198434d86e295b322ec45e88b50982005c25d80a89177229c1b688b121da005400b87250e3e22fc46088bb0d3638442d788b6914f0db445890ed0886100c1ff8401002e470484988bd0e521c7c45a88c11176141c34087330d360794459810d114e1b347598d850cda22bc456833518f6311456c8159112621b40e18cb2a1270db445891c1060643b420184010cfe4a9c45a8721117623040f286cd21254a9e1b688b12382005c28384c1015147068768443086e145c45f85190e4a12ec45e51b5932a267438b899aa0c71c744ca4b47a1da005c05380ad038a12fc90c429385262d1a74fc0150086070402242b981620ae2678c5310f7521c600b80a7097a02b21b6c36d10e2338e1498445168f0a1c10b49f388064702438c3030c5e0db21b8c87111090db6445840306da2d1c1488db70b3a0c0c671898d088a27cc90f83711d3d27ce8db89f3130a198c5684ce3852218ba5a3c303168e0a743174b47888a418c1b68303086e0ffc714890700d2343c6018cf1044e338a1b6c445236a0db237bc8f30b6626221c4c9850bba266a1b6c303002e0db41c4829d052e1d2437b8def15a2199405646f78dee26123a4c40307fe1644162c2c503b90e261b692a7088a0e246ef8b470e92085a5a3c40305aa0c1c2ce8b469bbf0c0c31743899bde0c2c6ef838907460fca1b6c3030522005c1ba836d255237dc4cd80a721da13046cc899507521c5c4ce52a9802e0dd4148836d21da029c05684bf1b320ea44bf52a7802e06ec0e092a706da029a953c445002e4a940534833906640ca4bfd2a72552260438b897ea5531c7439189a2a54f267c4d0871912f94a961ad821a8c1b234445a89390c1a226a951c0170155168620185a0a54303dc63d529fa53e268c390897ea53f1c9c38d8980a5371c9c394899e8db71b6c4cf872912fd49fe6eb821aa4fb268438d899ea4d343b436d87250e3641344d05251a1da25544a987170e46255c8268948a48f476c67183c71965476e1e183c519552d36477830712a12d2e0de888c8de31c8c4a446db8e4a1c9c4be461191461c9444b45e98d4236821bbc6a9210e368a1b8c3a304390c0e1bb86f1169618442f685e90606100c4c78d8303bd0c0e37886110bd217b40f283770606111421b8403087a2d342d883710d021a6c36d86cb1b42078a8e0c60f0b310dc62f485ed03ca43b48e0871f2092476c1b889ad0c590dc61b881e2a3b7100c341859d0d9636de16a8db6a383100c4c98d8311e9412620191db12992d362f481e521da100c4c186830b32167430786cb05aa0b7c4c583ed0e3e252a308cb4b169a18447bcc5b30b6a261a308c44508060ddc3788b4b169a3de42cc86110bd6085a7bcc5b5131d2d365a586f106ee0c0c8768b4d131e49044c888ed0e2e1c8c183899312ea38d40e38884969b100c5a685989b5b100c4c18d8311d52d362018d830c1e23c4479871711e92d2e2018b4b1b0637c49014b4b8de22d2c2f685e91c1a077a5a5cdef06ee43b400b8991169a264c38c8b4a969b0ddc4c886f1088a10dc5a6894d171e17ec2f78884969b37bc87680170e4e2d2e4ba84c1097602aa378d0ed169a0ddc1818403131a360c2ce82db05aa0b7c37886f7169625441f983ed0d9648640e3888a86ef0ddc6d690491ef20ddc5a68dad209227cc2eb83ff130a491c41b91c0a48f111421b91df83ae17e25a6c445087a409c5a651c1886e10f4365929693e727cc4ca50498de20c2c4a84dad86ee41246d685ad11dd46de2d388eea0930ddc5a58f798b4626525a5cb4b132936b618786f096970edc2eb90ed07fe1004343871f246226144ce86810d36421c41bc8c3167d1b76340869b1d650dde1bb86dd106e042c70689f0964b254c581c5a3129520de41b86dd03aa093c2f6837707fe16944c48927068e49fc6844acb85da2b2a41bc5930dba093c181862d106e0ddc2d2894a906f487c41b89ac93e316944f848e18b4a257236ec3770b5a23ac2d1920311e10dde181862d0eee0ddc2f581dd0bfa17a418190ed0c2a1b7417f91b706b63caa36ecde70b56267c92889a086ef))) (q (q (ReplayFast.packedGroup 6 0x17fc307861524820d840f6888d0a16242413783970f4a097a285c29524a5065e15383b721da1c9436d81c3034e02e446d839324620bdc05881970f7a0ebe150860f0c2a49040f683608543079c87692310806166c92081ed03d60d846f383b3050609aa0d3d0ed2462100c33d867d248225bc307859b0a5a0b7c3884197a1da1c9405c88db06760e4c3e48dd0817343b40e186db076e48c41da92690a623f5c30a924106c20ed429890ed0e4a33c449f92690c2a29844ed8fd70eea25bc0d380b921da1c940f6833b054e228c17b80b30a15034608a8017075e03446f782a081a30ebc1a590ed0e4a0edc201840124621b6c0e189f3248219ec24c84bd0962375c451896f127e0bdc0cb80b3054e0e3c06887830f8a1d945c681ed11b60d8430a92688a171ef43e48dd28a0f0ed487f43af822a005c05483ff01d240ca1bec4c100890db6203897286cf26142038960851f4a7c4ab89550e3225220c5c18b1bde062c14781150607005c05682a1897e029a0d6c99b0e4e25ea0c5c28f06da0c0c87683ff031606b41509231133e42dc1b38509130e17744848df711190d9e28386da8543062c1478367035a24fc1be8017022a110c08890ed07fe0a8439988db01ee2bcc36e866d0a0d06b60d6818b21da1c941be828f022a0db418192310db627cc92085a313121424438418b86fa005c147811508860d9c088836d060643b420183ff12a60ebc91889551c5642dc4f986ad0d621c8c92089490316232c1da85310e1e18dc2c88b24875f0db44a981ad851e045400b81ad117d0df61b690ed06fa254c4ab871712aa0ebc32e836d06fa0ebc4a990ed12ae1c5c4aa8379051e045400b90ac875f43b41b6837d12a6255c38b81ad12a90df6876836d06f2005c147811508860d9c08883ff03860df438f8943133a07941d7850b0c7a237c2b0856f02fd142e20183ff08021b3482a86831316168c4c943af835a19721bed0ed03860db41bc828f06ce0ebc1be8507822a21c21d7c28f022a0c0c00b86e90a1642b21b3c28f022a0db418190ed002e0d9c1bc8507075e070a283d0ed06da0d9c1bc828f022a0c0c00b895312ae1c5c4aa83af8d4216c42834379a12639ea1b3c36d21da100c2008dd706ce0de436d89530de225521bcc28f022a0c0c00b85b10cd602b21b3c6a5051e0454181801706f236141d783670a0f413c05643af851e04541bc8d85088a1a941d7870d151e0db418190ed0c5e48c20c5c933022a110c21b83ff01ee042464387cd0a321e54095818b08eb12f444b43798886005c0888cf10219070e93e87250e3e268a0d6c3030b620a3c1b690ed035a0df437441ad855a19b436e8017022a110c088844508ea255c499871d1292141c05483791292045421b8e9707fe06b40e18a3d17f604645f641c3838621ea0d6c3ff18f6302407b8117119606b46594475855a19b436e8017022a110c088843707fe1c7c84989430a0e0ce4054837d18f618f423a88de917f02b4249865c914f1a0434d81e51d6519761478115002e02b4335836d060643b437188710d36424c45f89488c7b0ce4950450ba1da0a3c1b689530542141c18185b1022a005c28580a88b6319b435083670dc9142e1508115088610dc1ff8017022224fc19c837d18f603dc46d8475835a491c6598f91022e30221bec44506f30dec10d42a1822a005c849897d0d021a6c8a081e51d6619ac33680ac851f11d42d8836d060643b4222840307fe0a3c2c886370cd248c4150927d13e649b492085ad173a379a150c30307fe43b423a836d051e100c2c88669246216c439291c11bee223a147c37908ea16c415088a706da43b420181e11b060a3c39292250e52100c6c1850b214a377a147c37903c6078423a85b10542229c8768445086e0ffc1be850b0a1a0dfc849897d0d364504936828f248e3f1c747437d86f2078423a81e306da0c0c8768f6724610de623a85b10542229c1b6830321da0df4918863d1bce0de4392927d13e6490428485a7130d142620183ff22350de6876847506da0c0c45382a10b620df431e86db24620ffc70883790a12223a31ec30307fe43b423a88a7054216c41be90b703b207548e08725130e17744844509837a0a549234475860611d4901848388060ffc82d44758b6243b42228403080207ec2418e0d240a11d40ea866724fd11d687684830b6207ec70690ab054213b4453894111821c9c23a4483890616c415090ed088610dc1ff87f71bde1a3c4a08665051e14442b792468907120c453830308060ffc82d9198890736ec4a08241060618bc85585b121da229c31e8dbb1282230439382a109da11d6495897b130a19745658509096a1edc4b0896d100611d42414dbb914e11146dd437da1da142c1be866d1bfa424a8a0c729132942962d18974a127424c4c0871f12f9424e39487211341383670688ee8c7b19fc1508403080218f43664deb866a0ada6efc9730e52261a45fc71d12ad16c61b688bf12960c0c1ff909312aa42dc2ee88fb1bd6254c6ef81d50b6223926efc94b080607846c18dde9bd7424c1508443086e37ac15088a7002e14246f784c10155424e45f82a1114e0db4285894912a20db44a5909312a63834901509386da43b438e895713e6377e2d1894c917f0c0c20183ff21ca0db418190ed08060ffc45f905b246122fe1b6830321da) (ReplayFast.packedGroup 6 0x60449c82a70d2a0e645c6860d0f92147433b91a71fae18544ba81ed122906ce8768723035a04540c48443002e06cc0e381c5021a222c437889110d607a40c0887883d302c41d4888b054e1a541a0839902121e643e4851d0cee469c7eb8615110a07b443a41ad835a06fc0e3886c835b005400b88b5037643720c0c1811b0906ae1d182ff06b60fb201dc033016a11144a989a1075200ec17f81ab17564a941f641ab816a254c876825d03d2486201dc0b512a600ec0d6825d016a2d1c4a9403b925a02d44a9803b069e07aa01dc0b512a624b40f4803b0356397445141eb917a06b60dd888c835743b490c897d016a254c01989a10752062418481ab036e0fb446d88bd09f2060449f839901ee3b0a0c0c445030100ee87680b512a600cc4d081e924320ea422287b10f8a00ec4518309035606dc1f688db117a2e3449f81818d4a0d749368216807700cc4d0803b016202cc46d89db12dd00ee05a8953125a062444681bb1bda22f2019c0b521da1bbc019897f236a00ec38b8953035a06040f4c1c711190606876871704ba06041d1801707e20fcc1af8e9c830343b438b892d0d2619e42228443002e24fc1cd825d07e2464c1b988bd0222060447883070d4e08720c0c2d7067a196c17781eb123607a40c083f3074e236c08492570f91060615282d30612228c87987b1073a06043b241eb85de0cf415283a50b421a9c4c7830903d6228c87987b10f8a1d9408481818166236c4b7852f030106b601980b521da00ec38b89530dde46d44bf844505fe06b435381b90439097614e888c83730bfc1d1835b07dd06b617f90ed0e2e11140c481b3038a06fc46d88a3117a02c40d6893f07460d6c14983ec835b1a4c1a0810901ee1e643e685270f2a25bc09584fb0962258a01dc1b912ca02d44aa81ad05fe43b401986ef236a07944bf818b002a005c20389890ce2070c1b7825d038a00ec1f782e906b626ea12ec017015106e601980b512aa43b437791b503720a7444741b98dde43b401991b503ca02d44aa81ad0ce6070c4bf82ff03720fca0e1c44508860b8c1d187508373071c44741ad8066267c20181ad1b0616a44c841ad835a259401990ed0dde25fc0c58015097a09720d6c92f037206b44c88033133e16ac47941b9816a255487680330dde46d40f2897f088a110c2008307053206e431783f307e20b8c1d18376837306240d981c511ba0ae445241ad806602d44aa90ed0dde46d44bf84030b3a223c16f82d5053a02e60e383f280671bbc87681ad017206e401984bb055a070a019d0ed017206e425d8961031624ac25a84c112da22841b382f1215637c4477898d0066104c25341b993361c644bd40b983ce02e40f381e5035a1bbc8768719037225cc25d81c3098212ec95141b9a1da1c640d681b9051e201c4ad428f8976100c2d988e71b0616944af41c38cfe111422180170982199c75986a907460dbc05441ad8dde02d40c590ed051e12ec4a8894503ce3e1205ac18b21da0edc05a86ef0e360a3c0e192050976079c068c965080e262205ac0b501a2267c87683b7035a16d46f341ad933e43b42018d83021716a492040d1816a03440f3899a81a302d405cc9890316101c4b286650d1e1bda05ad0ed0e4e034405a80b902164a7c0d6926d0c6e1a3c1b0410b8172034405a818b0976042c1cb85a1032212d41d9861524da413438886370d4a1474260868f02be0e4c17a88e712be22644ac82cf12690bd620388eb130622744b5893b059f0bd40f580b308260a9c167439782160df61b3818a821743b420184012156198c6f884c103ce48144b088ef1142263425a8dd70cb20bd433d81eb12da24f405982a7071e0cec3b287b1056e37bc49540b981a202d4876818b0172042c25d837d072e48140f38190872f062c222843d209a0e5c6f881e70c350e5e1b3860f072e101c47585ad13050e5e470895e86fb062c85581910a0e18dc34741919316101c4b3410ba1da1c9c0c5810b21da06b41b0929e8173034405a90ed0e4e02e494f81ad03220d861b0897303cf079c559436191d227cc2d38974832343b4393818b021742ac34789730cca101c4ad40b981a202d40c58403032202e410f8ab3021612ec1b08def1b0613041be85dd247d0df64ae891711a6260c493889d072219ec0f682a505da3f7c0588d9686c3034405a818b002a130412ec04522a1064605a90ed08061004902891911b212ec25a839112c225b433e81b9130a42ac33188ef0982375c17a81e904e2228449e8191054e0cec0d08dda8373101c0c540b981a202d40c58015002e02e445481e7116e101c25d88b28173034405a818b017212ec0dc90ab04ba0a8643e825f880e220a12ece1b05360164085862e83cf17ac24141b9802a0df489941a79202101c47e4197922e101c489415f91a6101c46640b9802a06e40de804122a2062a05ad0ed0e4a0edc45e92310db6070c05a893f0d4a49b405c89091696142c44640b9888a425a05ac0b921da0edc39286950676065c30880b505da027c49640b5a1da097c36d82a7076e070c0d388db0726057c875852d12de02d418c87c905421ef20afc25f0db606e415388db07260edc918840306c22234285890904de0e5c3e487cb0f8e1e9c3ed83c902be079c0f6859b2481057e3de815f04b9097e36d81b911b60e4c0e183b72462)) (q (ReplayFast.packedGroup 6 0xcd41d9835d20f50ece49880a512cd0e6e02186dd21da0dbc22189570766055407a83c911f617b482f86eb228624cc348839b063a1f1c431907b0a3a03141eb43c987922bfc5fb8ce50d9e089c65843c996022ab45fc86cf04462d121d9c36f0086100c200837f1cc623ec57f8b0115590de6343836f00860de425386dd0e520fba177c1d306de0bbc050809f110221ec38a804305f2065443e887720a221bc3298849020a1ecc6f5887885e7010c33082f3111a2204876836f0e5221ea179c2f3008619b443b42f38086198444687150c9e0bca0e9c01707923d2c25b836f07920bbc0e98b070086110c21e86dd110221b444883b306ba39b458643b38806100473183b30c9912de44083c9002e02a487680430cd61212258c36f10f5129e1b7804306f21b740f2897a87df07944a843c987920dbc00a801710f621b486e819907de2b4c58343ef802e005486e83ef090a43b41b7887b10da066402184430806100421e8e630dba39b4448835d01ca2c32242c36f10f6010c390888b08eb229c44843ef86de21ec02186d30cc243b41ecc72911190f261b780430886005400b83c901ea44c479f887b10da43740cc83d910ee0bb41a283ed0c9e19ac5e0887c87db005c00a90dd0086110c2018401087a1b7432688911cda0d7468c43d9802e005486e80430886100c200843d014619b443e86dd0c9a13dc4488e6d06ba2e221e4c0e507910f5e4a3851f12ad0f265f4886c8733005c707436f80860dbc1cc43b38886005c35086c502222fa21d7d06312f50ea633086dc8733062c00a8e1d22a10e5e33586dc8727106c5ed438988060d6c2cc437d8cc222321bbc669141d079e0c581e705410dbe3a3888a86bb0dbc1ae42f5933a180c4c6404385ea44cc00a804286e71d34241894a86e313bc3f7436d88360db21b7c51d0a3e031443f436d882e2eea145c28b11e50d864c48927068e252a1aec52310dd0d6e2228015087a005c0fa8a150c310d462018401055a49321a7c8fb068e23da1a0c40323a50bd644582f5111d0bce179905d20dd031620080c5095d0bf617e868886330bf417b895285ff196c328892c85eb0bfc2018d8303ca0bd2186c3ab1e550bd6377844507fe005421e88852266010417a8319061a187c43a860303660cf6699841d1a790c6644286ef07fe100443784b7017a21fc20985271a5e108c6a542f58cfe0bd2185c9f11b5a16bc4c7430983de448a177c015002e0bba17fc89100761cd42018d83110a0bd62d4888c85df21ec86e819b10d50b5e4a9893f05a71a541c7833b06310b3e07b8401018a12bc2b39176806700ec01989a28573111421b840307fe198c0eb85f90b210a9e1c48906854b111491142998d0e100c312859906e10a4e2908970851f0d1c19d891e8517238c1a388e483870ea40e1427b9ff2368a132c14b1e19026e38c809a84bb08e427141ed861615ea0f5c28124b907a6562920e838b1984810403b8d5600ea0dfc2ad170d06de0268f188367108c8ee41b187f246aa0c0c127229102d62018d82807706040d88995036200ec2da88ee807703dc01d8033133a0ea405a81b703660fbc222902b247506de07b8033133a0ea401d80b507e606ce2da8b4c8363060407b803b0066100c0d8908d1b0626842d48992836306040d889f3036623c42d488ec836727cc2da85ad131d06c60c08033134216d447a418181ee201c0c0803b01ee0c2c019899d0af60ea41f7837d048242ac84c41ad86da256a0c0c0f7061606040d681e703ca19fc07b803b0066062c2228443032224c433281b90ea106b607b803b0d4e11141d48e3524760fba0c0c0f7007600cc56882b303ce062c3328191211a078207bc033016a255c07b895103ce27cc4a585a5129903de05a895321da00cc4ab80f7246104ae0b48aee8217121440187b6821310dc68b90bf0b9d03de4f9810a807702d401d80f712a2079c4a5818b0212101c4a2410983ce252c332868f0b66239207bc03b01ee06fc25d8017038a02a207bc03b0066110c200843d01ee0b8416c83a9074e0e8c0e183d71302250c46f853f0cce12bc4988971067a4a2207bc0f700760c2c1f68109025603dc5d6412b807603dc222821b03562502084c0f700760c2c1f684450212086c1af8445254a2d1a084c0f700760c2c1f6837317562d1a07bc0f70066338c4ce83d900760c2c00a801702121ce4388812b14823772095c443087a05d429d4109888a397c13d821d01ef43b40198ce3133a0f7c0c58443002a005c6c287bb1f4e099477a81731cbe3a6c0868291051606dc01f80f70d6a1acc5f1841b1aa903de68d80230d62105c2128bce807743b408480f7025600ec3918033036645f2095c29d038e486207bc10921da00ec3918033016a100c1ff923112ae252407b92510a0e183c31186372482164458140f7816a00ec8768723129203dc01980b50256255a084d0ed00761c8c01980b50302255c4a48109025715a43dd4109a1da00ec39180b50302252408481b110f5042605a818121da00ec391894901ef062407b81bd10f503de05a88cb12661a548768723129222c4715810901ee1f243e68795025613ec4a2847507320a9c01980b512ae43b491883af0ced0606876803b0e4606240198443002a005c0d68115036625fc90c90dd075217bc0d78d9911fe2344086889b06a2) (ReplayFast.packedGroup 6 0xada051c443086e079419a90ed0e62145c4be88bd125a066427c82ed014606341e688db07220b3c48d896f0b42263c209838b1a2d028e3ee87b51595028614c809f03ca0c7419a84030802028c084897d125a06a449f8dd70cde261c050831d0722246c05ec21303c5028617680a117d6228c3d987db017906a61c78acb0f661f6c05e80a11145042614c809f05fe079418e833505f21a240518299013e079418e83350806100442488510f6637cc155866f1bae2b2c492891f01420e3c05e889481470a6404f82ff03ca0c7419a90ed0e62100c20080a3080e06a433a81ad04be298c6eb84f505420e8408441a9863a0a6404f82ff03ca0cd40d4885b0f6a212c16682ed056d0b36492892d05f20a820d4c1e5063a0cd414c809f014627cc0d490ed0e620bfc1e790fb0bae0b3449682d38b5224a2166c4370886144456587b31092010c20c84271a2e2f3c83784cd127e00f41b48748835313d4179897c8147258c4f985a912bd027e14c81e5063a0cd404f80a3014a06b4166896305f21944344884710a21f146f982d302121a940d442cd84be194c17c8689108e212442887c5102637cc1698d8702121a440d4c3651fa2057c0ca8fd4821324d4203893a817b0c6416640a3813e0a640f2831d066a02f44be88bd05de24fc12f8987033213e41c789630cae43ec051885d114637cc18c83cc817b0aac04fc29903ca0c7419a90ed0e621a04221843713e60d4434886ff0d4a027c28b80bd05f2194408482f3054221244098d870d7a13e405188b28213042449c889b116a0e3c3dc41098ca20be4150884910261af427c88af11260e3c0cd8e00817b005c221811112fa22f449f819909f20e3c05e88a306320b5a05ec98f117a010c20080bd12de104c0848d530352148446d409f83ca0c7419a868106a21a9414c8345013e24fc1c7897d11460c640cd82d7879a1f643e282d6868b1a041a8869103ca0cd417c86510d12212440986bb0bae142214cc1e5063a0cd487687310532267a152c2a5063b22ec4a942a5863a0a940cd8345114627cc4c7804322a200f42d688f0868b079419a90ed06de0d121bcc04503f203ca1b7c40307fe0aac6de862706bb10642118cf2855716d4155434583ca0cd4152819521da1cc44f984c3059e16a446a43358db61b741cb86691bbe101c4ad872912c50a96152831d92fa27cc179c5a912e90b2e33486dc854b079415286db0e521b74335866900c50a968768731054a0be418c82ed133e228c49682ef127e1a5419d82cb0fb6204c6c380a312c50bbe340840308021a946eb83510ce6018a152d0ed0e620a941658d8107a20ccc1c8838f05de2474462890f06961a947e888aa85df43b439882a505960f441c8838f05de0a8442788211b02010c72382f31e3623241678fe909950bce28e84230ab90bbe688891b042624fa155c9f306150a963ee884b054227cc4c780430b5a106421188f1053633ca150d0ed0e6240bc14cc5a913e626420f3c1e50e6a0ea407b41d385023baa06bcac504da0fca031c25f12c5010e44580d700c6079c0e9887d11160794021866b0dba12c406b8a3921d9079e25d81e684bf101c4c341d388fa035c0c5806303a6130414c82a083a7018c0e984b50532035c12f818a853312c406b90ed143e222c021866908e9074e23e888b01ae079c26441d1880e2272082c403146d035e03180430e8a222a031c36f10f6005400b90dd00c6010c242872906f9018e03180430532143443e8403080243b436886c503a221dc17681d3066a21e415781051bae193443788910d0a19fc43f80d71119074e02180630d8a1b4436c81d28533018c0218443086e21b4289866b063a43b436c86c503a221dc1a281d387da079444541d18086018c36286d108061004156864d03a2124c81c41d1888610dc04f880480c7010c21b81d100ca018c1bf84430802005421e801721ba222c2f689e705e6223438a873103a621dc155906f0d420414423900110de14fc6e7887d21f2208c43f41d383a2222c021843700c60194179873111220dbc43d837f13ce223438a85ed002e005486e866d013e0294375886b10fa1a441cd90f683a3010c0e881d30cc20c74876873f1115074e00b801521ba0dbc43d826d0086223439490ed03a621dc156866d0dba1d64152829883a70dbc43d888d05f21ca4021906f10a237cc6c083cb10de21e4082886d03320d1416541d191160de487682ef03a6010c201873f0e6212c41d98d8307920dbc0218443080210f4155810503a214fc05080bd111a2244437887d078e21fa155c015002e4374446889110f20d7443b82ab20dd0f260ec888d1106168c44243c785f2035a1d9c2ef07fe0054419439b872a211c717835d0df10de61b7837910f60f6444043798086198418e42f386fe380a177c2f305de0c76242888085df43b4177804311161cfc44642ef85e6074c1b78043088a1a1c1bc90ed05de2c1c36e8759078e05541e4839b01ea23fc4a489810bda0e5482f86eb12721a4410e831d0b421f244ba87b50caa168c49281db12e50e6e179837921da0bbc5838043079221cc0e9815501ea0bcc1bc90ed05de2c1c1b7868700861b743ac839b088617b482f86eb22861a441d987c710f20e3c18e43b385f2218c42490510766250c1ca86f90a3a147c062893687671f6c431838f079a))))) (q (q (q (q (ReplayFast.packedGroup 6 0x46dc4c640d7931616944c940d5805214a201dcdd7043900ce019803a81a3100c1ff90e4816b04bc77040638cfe1984759403380c6198401985430db900ce8a880d10066018c0218445002a10f403b80d5008a1fdc05a830f0c32018c330867f1d661aac70a914f03661b1c367801d24f648fc113869e81ab03bc01940d180662b1408480ef04da079416d82d9088a005421e8045016a18642f1403b80c600ec07b9133002a00cc02180d7036a011405a81bd00fa19fc2228443086e100c200843d0a861a2c32680d101aa46040ec81d50e0217ec3ab86a90c560eac30f40d581a200cc021803b01ee44cc03b914f00c619fc34584030802150c326801501ae06d4022830f016a07ec0de81a3022a00c438a8189088a110c21e918109ca0e3438084af0d52066419183ab1a3226b405081b3043e0354488894d0c06255a06ac15f01aa23741a388c682bf22941a3889481ab0bdc05880d50f061d843cb87df02da429c1e840d180c619fc01d80f70d16100c20085430c9a1a4489980150066010c06b81b5008a068c0188715002e0324259819101a2057c0d6848282bf057c8ce8de10319034605081d701a246741b08347080e248a0c8c0630066010c06b81a3036a005400b80c9096600ec07b9133008a01dc8a780310e2a111421b81d903aa057c8ce818d0bf6378491f8227034d035e01d91330066018c1558fdd1c2619fc333840308020ab432684450886035c35483ad002a03bc02284370a2e010c03b914f058646040ec81d5214217ec91f927b044e22a4094811d0832324206bc03b01ee44cc00a803301de011403182ab1fba384c33f866708061004156864d008601f42228dd7076a1bf47dd821c814b110c21e86ff0a7100ee0198043002e07040dd803b014e00cc1ee8043035e06ec0e080630cfe005400b82ad015212cc064915123023a7a01dc033008606ec0e080631bde36ba019c0630086029401d80d7006603dc0f6829d1335035e031866101ae029400a868f008a44ca06bc0a500c612fc06b819104fa17c42f6836684fb010c01980f7052207b20c8c0d700c6111421b81910cc2198c2fd41d18726352a06bc0a500c6074406b80f70cc2064206bc063097e00ec33f84030802035c32684830cc203420e8c6370323018c1888e15014b018c2a1867f0806100400a91510d16193434880a50d9e06446ea81ad80c6175c8a880310e2a010c21b80b503ae076401e82b920761cd45c781b30142065c4d1899112aa22943018de1123a07ac46e41978086065c0d68931125222543018de1121a07ac46341ad8cb62b2c3b186ba832f248444b865b05e23ec2050c19712aa02844904197832e24bc1a1890a832f0d241a7419180c6150c33f80a50d9e100c200868b0c9a0a940218445088610dc2fd85f300b21cd43548369065e12940aa40a580c619fc2a1840308021a2c3269151054a010c1ff8015247e164415b80a50e6a1bf438082a70b320164041828d04fa0de2052c2b70806018c34583ff0b2245440188715054a010c0cb874b0e9a0b2c041862b00b217fc145803d03c60294068919d032206b40c683951fc22aac0e842cba2a2010c00a829b1ba9065e15b840300c61a2c1ff8591247e45441528043002a0d6c1c482a70366016417a808305220a3413e8757008a12f40cb42b7a2a2010c20180630d160ffc2c8923f0cfe150c200864d054a005439f872f0d420d6c1c481b305ea0adc0418dd50502160448b42b7808611148ca42a5854a0aae1818062854b0ffc81982a5002a3bfa152c43700d202e600a80e922a9018e20183ff035202e4082829906ee018a150cc8100450a6602182950536189c0dc428f8086005c2b98755038206ec053406380c60a2e00a8dd522a1018e0d481d9020a06a405c828b03ae100c6c181e500c645bc0219151007a1c542be84450886100c20080170156029c23e866f022a083432686a904263d0c147825324f60a4e6889003125e0d24490428f8fd2453a109c21306be070c1f5428b83520ffc2018dbd0a12010c00b8de522a1084e02181bb073106e628481dc820b027c4ca40b98352018c021840307fe43b40198669020a48cc10981c701ae06e414b830701720fc417186cb0b2106e603190ed020a48cc1098043038e06a4019866908060ffc2c885f103ba06e479540d785a20b6406b41058352018c0198669020909c612d825f803a3d4a109c3af133907460cd80ce8353100c7bc89f1061636b46c185af11e106660cc89810526237a0ccc19911a2147c46741998a46149c4b4418d83a22262084cb17240d028e051841b082e2f72051cbd3084a3532031c063132a018c04fc4030b6a16a404f88ee81430acc1a6834e813f360c4c6406383ca018c39e803b013e27cc16589910b52267a04fc0630e7a00ec04f899f0b5e262204fc04300c617bc2228a75042d018e0f2809f0e7603dc1cb82cb0556018a04fc31d0532027c1a3833b014224b4177893e81430a6418e809f068e0cec1a482a503ca0cd487687310806028414788f704262434138828b1b060b4a050c2ab0d020d4435281db11f1027e14c81e5063a0cd404f82ff0142028c17c81091bf22492084c31d0532027c05080a305f2079419a82a1109e208408488ad033213e4211855e8213079418e83350532027c05080a305f20a8442487b305fe) (ReplayFast.packedGroup 6 0xbf6074915a802b005424342f9802a127a17ac0151df50bce00a83b085df005491640c1802a030205bc015016d0bb600a9108837f00540df42e1802a3a1a16bc0151eb90b4e00a8e4885a300547e642cf802a1f02166c0151a4d0b2e00a8da4857300542244019802a006215bc7f921090aae6708cdc854f139c7c442a584aa425214ec4ab00a90a6e123806104163a841b28e82853346046e642958fe23cba147c037051d0a4e00a8eb122f209a4638429181d24572147c41d084632f2146c5c5051618fc787428b802a1ddc733826720820ec45a44281a33e088c57e427d89ae46a213dc0150eee3cac73383ab101a09ac31f82e521220274916421b98d6086a139c78d08b1084e7128cc8841b172c5d741ed8e062f2a0f5c0851b69079e26d856283a704a475641c3810a36e20e0d179196906e600a83f4835b04b47f241a983e2378a0d3c16908d2047c7b04199960241120cbc14f09c204320c8c7150ae9043600a8091021a3e9477d818483170db46798425177104261bd905281ef00a42338ed5000a3d8a06bcfaf2529034600a925a818f0bdc0d08de8818b074c77340bd8cc6125420740b9818e378c51940a180922c1480d4043822e3c9c2f2403d9ffe3b7201dc325043900ce10e8363042d005e1f0875a802b00ec20180151b0607ec06280330316010c1ff84012066107401e80170e7a1cd439d8731061613340eb866f03b2375c05083831a11005e019803b0086005414d83ff018a107459e84031b0607940c58445088610f400b873f0e961a2c75986a901a202e485b862b0c3e02f40ea90e30066110c21b83ff1a12411c862890b0d7234b205cc0d10066062c01d80170e7e11141ff80c5083a1d348198015086e17ec05c803307fe2cf42018d8303f6035c13d8d0881af0d842d2899112520d1c82440d18066062c01d80170e7e07941ff80c5083a2cf43458eb30e9a00540eb81d901420c9c684401787fe00cc062841d167a00ec20180151b0607ec0f2818b0616005c36780d0802f0ffc00a81fb0806360c1859033018a1074019818b03b20a3c1068cbd0076100c00a8d8307fe07ec18581d71e8600cc062841d167a010c819803d20620a6c0f2818b0e2a11142218017014e02ac08a847d092636f424c8d2d0bae1884759855501ee1a44354912704260a4c3fd81970a0900561ff8014818b0ffc0628015802a375481940c5821200ec06b85d70c5603141ff8033168207940c584450886100c21e81fb1b06075c185873f0e9a079c30f868b1a423aca06bc0c500660ffc5a08d2b007607940c58043080642dc31085eb0d9e34f42cc85971306264481981a90b66195c3a681e70e9623b44a680d712ea00f444f82f703361f841a380b9125103161ff8033021233ac695803b0316100c06290b70c4234f42cc85971206064447685b504e6263c3a6894c832300cc1ff8d2b0806062c01d80c5216e18842cc8d3d0b2e40c48198b4103ca1b3c4c88903086e11142fd8715008600f40c8898f0e9a079c4a6899303b20d243498196832300cc1ff8d2b031600ec06290b70c4234f42cb84030b32010c819803d113e2d040f286cf1322240c21b84450bf61c5432882fd1092204c019818b0d9e264438a8401210e07643488929069a1aea062c3ff0066042467584370806175c06281b90906360c7a182250446304c6a18022818b0ffc019810919d600ec2eb862b168234ac0f2818b008611142218403087a077c0f181fb1b060c04185873f0e9a079c333861f1d6640cc81881ef0d5200f41d582eb018a169448185dd13210316019818b0076175c38a8dad120222741b98413044637844b588d3095a0312084c0330076062c021829505320a6c0ef41058d423b02052c123044e015204fc5bb15fa178201dc105033200ec019818b0086111422183ff002a005c33f868b0d1a130425a87370e823acc819838906b61aa402280f7021207bc0f583ab0f11018e09291f08077027c019818b014a066403181050d163acc01d870103861d5a01dc403013e02940cc8033031604143458eb30322166407b84450802069c01d8108834f027c05281990066062c082868b1d6606441ff9033008600540d380f3008a0a047dd41a787fe40cc00a81ef1ba9066601983ff031b2ce420e8b3e814b1a146d84063814a3acc03186690351029620080330316100c367843d013e010c22183ff002a18dc34d90330b220d6c1c480a5098a011407b810903de07ac140853f095e0b84135410985ea246207bc03307fe0cf2052c3ff2066010c01e80f6813f00cc1ff8109167206342018015013e06640529033197a26540778665008a3acc6c181a7131a36f42d28984833300cc1ff8109167206342018015097612f40d49033008a19bc6de81a71d65029601983ff0212027c59c818d031634ac4ca866509663acc0528d2f0a9e25ea084c04308060ffc08484bf206600f40cc81910b3228ca0ccc18d00660ffc084903301de2bdc25f81991d6504261ff9033083a04220d3c0330316111421b86c30bf2075c2f94109802a011421b818d0066062c222840307fe2cfc24c8eb3021236f436191de82130ffc0198b3f031a12647598015008a06441a08109130a12cc4f24191806606440c541998cde06a20c8c6fd06b5063601983ff02bf2cf420e8b4082132b644b640f7930a)) (q (ReplayFast.packedGroup 6 0x6822e7c04b159117165768842890b354c648885518ad061e17a8186853b171409485ce8517121414e85d7108212f42c4828a886f131484784370155173e0908bee8b8f04a478945279b163cac2f485268b8b302c63e811f1a2d16f60e08cc6890b3cb424245b1860a03bc7b945ab9dba0062079c0f30d1a3dca2d1ccf318820fac65643ed980a0fb467a45a1982204a4696459b9e5606ac0ee4599884633a223cc479095d1646641811d1a1116268b78b3c8ac7163481944af818212ba2a8d04500aa047464642ab8556158c2a8923d19a115fe0959227187915ee2bd8c5119860564644457b825630e40ae8c3085570aac9258cd68aa315442a48cce8ac71564670854d19b1150e4fa89f90e2e27da29fcbbb084e33aa29dc6451e1d027604e81dc8a7334fc8228c2c883f107c9068d3e8a6f271c3a789c48a631264057452f9c7a43d429b81f48a5b130401145278472078a291cd1f0a2f148c28b8c2e8a4704a408e8ca6898348242608c248a371c0c2b587588a3329f453c871f14d1145e0908bf4855735f415545139fee320a286c423176d142e22a8e4116ce0192284cdb30a8204bc0424507826a390226fc1630246137a1f4c3e9225d14162c4885e89fb008403144fb82360564234854b22e213e63ce879b0f1e363c80844f782322152277c7ff0f421fe40b1854f10aa067c63d83c118e913960058f6081b7036c17544e38ab2153c6af43eb88c233d45518c7686d30b541f54299844236a204bc255012d0366161814301b2408a0b7c09101ce072c88e816f05310cd60ba833480cf115411f8369025e019a1b4c45506d1137e2a89146890f119c014848683d32a0c0f444c9852a21540028f20898708e477085f4898304845f8412b82c604aa25fc01d097d0a7625e829d083210747128b410bae20dc14544bf9e223d4a25ecf0b206512de86a9045197d12d665f8f651a7112c60bb870889572c4c7de8aee853b3c2c14e44a782d209ca14eccbb053a107424fc41919d5121e0ac8272853b0a74242c44d0b8a16347838aeb1e5608e42fb85fb0d421884373429d883a0a7420c8d36853b121424f8475083a121c011822102520a72243c485093e11d42e2841d1ff21ddc81f82551b261de43b68421090e2e947f98bc4893f127c12884551f9e3d542e28eb11d8209a41e98a96894b3ac412a8d14893f09446dc8f5508aa09b42e2849f010a2b540978eb10c2e086c15c449f83ca1074243c41916820a2a242cf0b083a120e20c8c4c88eb3c2c23a41bf8b1a097411c8f2b065606fa23ac41d08b3453c60944499f3e0ae2185c023061646c465742df85be378c70542f9828a0394225849d246e15bc81c8ee505f23032222cd1b076303941d843cb84da2a0c12082c30796161c0f14443844e0894672443d823e0f5221bc479095d106e072915a882f09b450c8413a166101e76e81b8872b02943b88da7044e15541ca44038586050c05341c58926407c2b781c5098d100622582d687ff045407483f507fe34347c38c7a87ff03a48ec915b043107160e281cc87eb125c7bf43f3888e0bfa1f7c22500aa1dc46d387731c7e0ebe1d7838c87db04a467243d98eee3cac11c8f5903bd0f5e2c585c687a3124c76943cf860203a41d88082879b125c07480ae87970ca478b912a8793005482043c78252047c9408d18878b03848ad43b585f2137a1c9c4e102723a14064cfa5072502de16185d1046a49cc83c909521220c7c82082f31dba175405b80c101910ece35b857f0bbd06fe0df81e28763125c88c43afa2fe470a022c1a903ee0112145c23905150ea626b91ba874315bc26e4033a08200ca1cdcc75176e3e1c67643998dfe1b0c8f140fd81fa20d21cbd1010ed643521cac1250d7218248bf85bc87270bd40c243918a3643c21c7c555024a437a1c6c6b9151a39420e7c76b08da00a46c787eb00e220d412a81570c36073c76b438b82523aa21c4c497222d0bfe0148d8f0fd601c417f883486ff099c726437d88a63e42083c7771e56041c195837b803200b4135437989a2151c75e908486ef04bc03d8b2e8553172c154820c859f0b3c553437388da0b842e8821a812f0c5492a402ba0f20c9c2278e97046e174475890411d82099c179802b016e03040648365012e3bb40f1436f8aaa07020a3c14709d50a56014829486db179c355901e86d308fc1064293848e05342a0427b9a86463c161843b2122425476082931641070e2eb82531eaa09444618141026a09ec0e143679d6208dc13482671cce0bac179917a851b461c2bc427b851a09ea1b1d1c714a107b623681ec86c3473c0e1435f8d7213f48b6435b88763a5a1a8d1a11d2d0d3e060917a869b139c78443458686191c30443438d72344c18e43418896136c170430b86161b041e28ce485d30b54177417d85d20b8c0be91c4867703a404881371cad0cd6256917a827701e4123813b00c10c8e65c813b010a2cba18ec6b91d150c6623690291cd90c46065847d22b90c2e1e09276851f11f473a4213809a31fa0e0c30b197610742118cbd04261074666842917620c2c105828f17fa0c4466585bb1ca20702188c41d08463c2c65e430b883a10a45d8828f084632f4183c0830601030e061903723023672167c46d059d0c0e34b85b318910c0624b80e9081e011c78081d901550bfe0ab82550ebd) (ReplayFast.packedGroup 6 0x369c1d7440b88423522082c22502090ebe09483ae85eb04a417a41f78ba211e425780c10032192424481f70816133421a868d2082186a208c2f303910e5e88c802285eb422c0e942019aa22d4c5ab81d0802f15c436c8016808b125c207808b01de0c042c383b107ea011401181bd044610dc0ec81db14ba293a045c0370115075e0b1914a82bb433c2bf817f1491022e0158307010e0e5c225808b157a30b45608b930402270c248849b0822161c0ae8df513a63c541119070811700ac183839709220c1c112808713a600ac1cb844b02ba270c045882682bb075c208408b860e08940438889009200ac1cb844b08c610845f08bb30ada1034905857d174a13640ae808b137a0bd48a98bde872f125c1cb8b93084230621cbc2250092021c2c7842117662f645cc8397024a152c07b90c70b7247345d2458f844a274c5e682011386075c207403b84aa00ea1cbcb93072e2f32076c80b01d90af610f82232096008a031c46900c500ae01582bd083a33da29bc23712090af601582bd0c05133e111823713a50af615e860700550af62678dd9005610742678d5b083a316471280ef083a30745af8d5f16c2354c11283ef1a3208d415e859f1aba297434b42bd80620ccc11a82bd07c21cb45008a5904ce0bcc6f08a48899f00ac20e8d5b0056183429b84cf0c1a00ac2c785a70bf6108c11b90cf02fe15ec52445a78aaa108c6a0458f883a163c2fd85a70ada357a306c037099f00ac267841d1ab5133e01584cf0c0f10742118d2e8c0710742148bd0899f00ac71284ce8bf7087c111904b1a3117be12d91c88b4f08dc52d458f8382396c20e8d531ab631643768d19173e3fdc64944dd8ada40f2267c1c1083a354c60e836f044a049486a8e070ee610ac2168e3f203a3d321f1c5bb04b611ac62486970b4e181a015c5f11c4a00aa0e8c57109b9041604085f2805734046b78d670056041469c83f70b02318c025846b1892309c0e88d19233e46a441484cf226a363c7e081571f5907466b78d391a0216046318c49184e11ac1fb85bb03a233447fb8c9d02b2084c3bc8fac820b17bc2c78d6f1ace346494e8c27089e0f8c34e81048b1f35bc834858e8bdf359c6808d6f0bde41a468c86b9044608dc52f45f58f02173a2f7cd6f0b76359c613858f1ca234622c7cc271a02318c0dac697189207ec7304059846a06d2015cd6f1ace34046b880590d5600ac69c85810b1e109c5ed8d19238620b4744836b184e17bc4338cd08bdf088c1e08127105e0d522c7c5ef1a710dae00e8225232e403a015c0591ae2359c6808d6f0056359c5ba8b7106d635bc68c83ef82520fba1b5c36b184d0f8e3758d950b1e10421b5c44f1d721744760823720be1a8431d83e2805734040158147184e08942e8823524e640fc1b58c9d036b047c51240599ae217c46808d6f1ae617d468c82231ace1ae452f8059036a08dc6b78d190d72309c0948a43037a27da0dacd011ade346411186b914be08dc6808d6f1a321ae461381b5010227da0dac6b90252290c53d8189006227dc0dd81b5034629bc5028a4d077a02c441240599ade359c68c86b91a0233440938a43078229bc1118a5f0bf601644fb45fb9a02346466883c11ade088c5ba8b71184e05546008497012206e45ed8dfb1d263b722facf7b0be917de07084028beb35bc015cd010056309c11280830be708d44e9402b95262dd45b8802a8be334e420c8d4a816702cc7ec41d1849a42740e845ef884e2f6c5ba8b71016d171e2358f928a6f108c66145278382334228ccff70afd12f621c92968573107467442998e2a146414c8b7103c50a668e785190a4e0ae429b82990e2a17bc12d8ea300460f0c25e8abd03c512f611084bc853314dc15c85190e2a171c01181e316d60a6455e45ef95ca078a2e3cff903c514de38a85d7106e078a15cc7150571149e28c871505162df40f145198e2a175c46181e2897b2fcc82242b98226078a154caa91ced0a8e35a85c6852f11ac0b485b7103601d2127c519049e1ca43908a88849f1464538871d14d9078e0f1828b049e3cac11c87770d420eac7dd826b05ca0b9c16a82971f160aa404c82ee852f3cac350852722f237fa098c131245d078e12781e30dc2114414585cb1f9611bc15c41e3848a093c14b8f2b0d4236846ff81e2852f093c79590890eee098c2e581870baa0394888424f849e11442e582390bf1093e12782a3052e36dc14591230eed0a5e14582a3234e09142fa858b0aee2b4414b828b048a17d42bb858d097a145c6a8910d1af1145e20e91e6897b0a2c12285f50aee12f410591850a6d0a5e14b8a32854717bc11c82a30516145c3bb8563861a3eea28bc28b0a2e3c6c8034517849e0a8c2b185f1051617d42bb8dc71a3e3cac3bb83ab04d60b9417382d5005a0bbc0dc809d0a2e28ba151c5f50b1a0a8c81945f1956617d22f7c45504a244821a3c9e1068e2762127c28b049e430418487768707023c201424f849e44fc2b185f5051643040ec820507063d5c3bb45eda0f238522b1c5630be9121e08d848689f7135c27d44c38b96130a1ccc627073117ae11c820c85531144154437385ae0dca1a9c22306a5019e563806687eb03a41fa421b888e086a14dc0790535033617b80cc861309fc18445e980963b8a2f1c221173517761458f408bab08bc65241a185ee))) (q (q (ReplayFast.packedGroup 6 0x58c04280f0820b3e94892915a81e311a407882a91ff638fc2c08105137a274c4f785e700461eb40ed834685bb109c5d942bd805602d400b82bc85a737047d2918303090af6169815d857a3b1409e817f0afe20ac0ae42d381060b4c09c82db82fe15fc4de42d3a3b2020c7c3817f0afe0f6c4d341c585ba0b6c01782d2802f071405a802b241a005c77980f1884e2e4a00bc367009e020400b8023003a089402987731c7e1dac8338571028a2b6c80f849301ca372407882ad0d561d0c7728fc51caa072c1ee9013098e14bc65041c5816a0d5c0e28c2d003a403c3b98e3f044a16041b64205840a15c409984e12142460472681711c25071e0a28f8715b6407c24981d51f8a3b820e2c0b50ae200ac0e389eb0ae203bc0a291d91f0e46fc80f8493146a008c23c86c5216207141988a690672299a0e3c0ef00620624276855f103e1e1c2b88189237e407c24980cf08f2131c501872f0a3e281a05ac045016a071c85b440b881635a206bc0d720f9132e7be915c872300a46a641d39d8e096c6ba41c7a47e02d6022802b03a602d426581c70722330484187f91b1e1174627929502c635147638072872308dc1c88429178d0e4603b909d13a6088c68641c7899602d402281d30056071c20e845d0382312c137c6ed173e144c68441c7805602d426581d3072200ac0228237210a1fe46c78547099e0034444890512f2071c4a7826f2086138a267c4cf09c710a45ca44cf846e42143fc8d8f09a22b742dc821704aa2a44821801f004200640488ba0872301dc4448887072208dc6e289d3022a176c1bc44cb884602d225bc6e913ed0a76266829d09950d9e2138b9881830fdc2fa8858816b0ffc0e980450056030469b80b5189a34dc65f816303ae008c7fb8c8502fe0d9a05acc4d00ee1344234804b213e008c1118537213e008c35c82231f9234f42e8909f046e371405a8a5e890b0fdc2fa9294818303041d74477816e35aa060c1d3008a00ac0608c5508ee16f40eb8485004512d63bc8072890b09345ab8b5304f511de03b909f00461ae406ac58113de27dc75c90e4818300ac0e9804508ee030406a8023187a3fdc28c817f186a0d9e08d814d1421035661e854b09a2088c35c831d024e0f048a5880f02ae15fc3e98355062a4532060c46309a20fdc0258029088a030401189b306ce152c0b180d51eca12843bc877d0fde205c2dc852b04b2121c7fb90791d5e05fc6508af922f641021b3ccd5161202da060c3f709a211140eb8cd516122c1c758823706ce399c060904088ef074c03b909f099e008a14ec477095d074e022802b03a612d4242849b08ba10746968bc30a8e0a7225ac1d3008a00ac242849109371074608449188ba089420e8d2d0a8e13448428e0705ea1fec0e08d090eda0384161922100aa047c64144858846074e02281d308b111162fa885683a711140e983af883235220e9c445005613441d7808303a6152c5a143af888a0ebc1ff444587fe01140158d371a7e304c1128d2b189a00a422284b51b2212da222cc13189a08942688d2b088a0bd4011803b0ed6015408f80e1090900ee0248d8f245644046c98c850b7200ea222c0ef088a1dac02a8129023e008c242d15b190911160778d2b0052118c0248b3f1682363c3f5922b2202364c41a8c850b7209542908015043a1054195859323023dcc3468a3283a7089482287711b4e074c2f9802287ff011481941f783ee17a21d7c0e1072f089482287731c7e16044e491c308fa0e5a043c573010d0e262348388810f04b40e540459c4a00dc0158045010e11741d781c107fe10746aa8c1f024a437c000928f18b50ebe22e841d1aaa307c2a383ae881710746aa43ff8a8e153c66d43af88e61fec3b690cd08890e2600d84fc810f00dc043435f828e2efa001c003000e0e420fbc84d0a4a3eb20c1d1c30c8e0d7a043c0450056060c04381c121061fe46c7841d01062f940b1928f252a26f400f8c2120da0062043c045044a060c043802b08ba07042a790831c0e3c143fd80050eda1e3c7af8055014a10141ff41d1883a389460d418380560114043818301de389420e8c2315722adc60d8be50ae6151c268804b12f2415c61081f71cd5060e112845d0306151c1128e25083a0fd408a812d00aa12143b5418388e61fec3b68055022a0fd2043c0450056060c043841d03822e4484187f91b1e441c5f24087808a060c20e8087005611740e881c117ae138c14ec01b1e090746112841d08ba07042a78e071e0a27ac00d856d179d060e0228183225201140c1802b083a11745eb801b1e0a151c7128d58830700ac02281d105f205140c141d18ae603941d8849709e610740e8841d0a8e421414e897712f21fec1bc83910eda176c35c8055181507462148bce808b00dc02240178ae2052c1f080171e723f6a022c04503a23534210830717b907460228d77071235a45bc8b7703a10e260228d77005630a45bb8b79075e353463283c501c20e2410f82211a3642641f0923907060c7c8c0438989920e2464f43c58252047c68d83c5193d0ebe5ee84211a99022e227823705c2142410d404581163494022420198be3d6a022c08b008a0ebc1008a9f05f108062108200820b04145c943af81160ec424880230816108460c83af1afd124604580450762008c5ec83ef17250ebe3b987711c7e) (ReplayFast.packedGroup 6 0x353c2dd8f6e83cf04a4110804907f2079c6328c6704fa30d20f3c0550ed6363c42b81cf883234f20d2c30500ce17440e781e703e21f8c16881a50a1e235a0e7c30500ce1b046bb8d6d1aa230b463482251c4a119c0e7853883cf174423687031d6e2b3c1b681f504d20d9c3f181e724be0e421b3ceb70e0615a46b48c2519fe2dac6a48c610a5a0d9c1128a5502ae04e21cfc46705fd0e460ba8569063211b42978e4d0d1a146a1b6c5d10ad20c642368703159e0f8430c81f51c26146c2ce81750d1a192c82043678ad20c6438182cf07ce47d4175430589da07c20f6c56901de3be424b9065081e10ec18280bd03da385219cc1bb059d0c3e51189fb054b1e2c2ae41f180ce0cd42b4831908da03bc2e882a51df2125c8328439155e12c418282eb20823dcc0f8861a860b0c141878b2c854b019c2b48319054a0b1e0a18a3b016d0a96033845708da0b842e88dc3066a15a418c821b043e02ec12a826703c61c0c16786191c9a192c2ce41e39a7e3544616825f18d102ee2e880bb1cfd05be163853080cf005c0b7807700cd074e20e8d5682df005c785816f0a2e074a0b7c01703a605bc36b857307c20a2c3ab8f1b0dae0f840a1833882df108c15c8423093610746848221083a2cf4697816f1906164402a876b10aa312a0e9c01703a62e0c0f141d3a532074a147cceb10ae31320e9c1d30be10966247802283a7074c145828f022a050c01182a504b20d1e20c8c54851f074c2b9828b051e0f8436b87571e360ce611e8386851f008c296828f054b33ac6098d2b190a313411084c8851f14b4011825918862f9c1108239144909668a78ff10ed6363c42a8c79191e215c65041d38ae604b40b786850d022b045b782c90dae008c09481d316e905be56b812d0ae603bc0b78ad70ae603bc88e809124420a2c2378259035e1c4c18285aa84b32b5c0968dc123c212f209cc5d900a900ae09c82d2802f005c01581eb9a06011620e8cf880570a94712801704b2107467a802b002e01140f582a504b2107462081c116362c7c16e8ce51fee31dc4df906b00160a3a12cc1eb008a005c0158caf04b233fa152c017008a0a9415e8e2719fd0cc67fb8c7485bb11a42a584d120e60b7440485bb250d0a96152801705790b760b184d120e6049c40488111b1e1fcc94387a11eca42bc039852b0b7e067c0138fe7073e0efa152c1eb008a005c0158caf04b333cc62181630096118c2a584d1106a1de43be8e910362205c839852b004609647fb848718f107ae0228017054a07ac6ec82da854b005c02282a503d60b742148bb685bb109428642a58056005c36080450ae607ac03b8357083a0cc467a41eb9a4a14fc03b815d1d9233aa022c017054a07ac16e802b054a011400b86c1083a0ce426e8cf486730704001c1250a9e117470390df06f2176c00143318a8e27aa16ec017008a0a941d882bd883a1662152c045002e1b040158c07057a0a9436c82dd19d6112c59181e9093a054421f83b485bb32bc6218fb5027e31e2152c2bd0056005c360804505ba33fc6038caf17760a947df42dd810613746578c0719fe0b746758cff195e301c6798c4301ee0cec63c42dd824a310c7da8c79026e26aa15ec017008a0ec40c2c15d19d5011600b802b030a011415e82db883a10a45dc4045808a3894601804519ca30fc0e3803109da0e6a15ec0451c4a33aa152c76b1b1e441c6214045808a0a92154c41d19e90a966758c0719ca33fc09486b9088601543b88da71e3e11f43b98e3f040b3b642074185884606120f5c41d1809061600b815d883233ca05ac9e92089011620e8ce519ea0fb435c8378802f00ac02280b5002e05746a38e271a76117460b81eb030a33142a7912d1916045c85d4185830a07ae6878d1b182e07ac645811d00aa1dac42a8c5283d73e1c69d8429179105c641c83e282bb0ffc05a817102a60d5c229815d0056005c02281eb02fe15ec10290831d321ffc3d0854f09de200462242059966088c11b8a4883d702d48b5817182e2476405a4171808a005c0ae80b500563e1c20e8c11083a312c68481c71905057600b8045189a011400b80b5005605c46958cbf02c620d43bc876d02ba32fc609900d072632120b8c02b008a005c05a8d3f06ae304c11281711a55071e833876b204905c61ab8c130ae22cfc5a08171190a132408a91d9038d05c607781eb040a05c402340d78a9e035a00bc423002d071e0e390d884cb03bc2b781331d9a45647099213011905c6766817101de15bc56181af23de081400c802d01e60a720f5c0ef0ade2b0c56682050119074e51a8a310a3e2912084d01f0926042204ac56f14b5005e05a802b002e319404a8cd304ca0a9464f81eb02a6074c011811916c602240a78f36854b065c132cc6519a630a47da8c9f027e0994011413f89c204fc0828e8484cb08842e48d4c812b005c05a802b1aee3bcc63283f71852007404a8c9f01e2088468d81858db23dea078c16908d2014c3b58d8f20ce44dc0398d1b0b720a9204ac4e1185231942348e8502ae025468d91e504c902561c88860802f0af41b38017057a021405a802b012a335c5f091070ef21db46bf8db51859025600b82bd010a02d46da802b002e0af404282db016a005c078821f0446008c7f6832522c61b6409f8e69012a0e1c1d2818481e300ac00b82bd05ba)) (q (ReplayFast.packedGroup 6 0x113420685831e0e15ac0778acd1e2e1bfc36187530eae1a3425983dd1dba14f40d7804080b3019c23d8dc3004e1074004828b0b1203bc2eb88c30b96123c2618239210e3cac7338f5b065a3dca022c47d09ea0812004c02700ce002402c9077055201641d88009004e01140048067004e0164672841d03da301494e8cfa80b3002415e8026801300241d880588137047c711800509c90166004802700ce107404d80591ac61074070851d031200c42b48c231ab2089408481e680b3026c013841d1ac6009c04d800900ce10740a18dc31846326411280588137009c004809b083a13742118d2c8137009c0c2809b004e028620e914f1821026e004806701c215ac0a183e1039a055c013841d1b860db404d84231895026e11284611ff638fc20e80a1023e026a050c225083a22e451a80550ed602840d98d328013019c01380d51a3e02c483b8009083a3562004c41d1ac6107411183ef001102c606a8d1f004e05ac06684ed01621ae425b416b883a358a066c02701aa107461180d5004e019c6e180e10a3a00c468f82230aa21db43fd841d031232640358d59023a11cc0a290e113f902c6013806701aa107427684571ac6370c27685230dd2107468f80e10a3a062401886b91332290c5028997034606ec5268a6f016203341dc87831c5e1e5c6e7816d02d612a423084d714ee46a437d8a8b0a6a14cc1708d6481ab009c03380d5083a05d45bb81e282eb05d4013841d00ce035483b8c1b02ea009c20e806701aa41dc0f6849718ae0e446ab4175804e0354033817516ee10740f1c56b01c23be419a906516ca10d421c868d0e0a42f20bac027083a035403381751816107411180098d7207b455a8be5001230820bac027083a019c06a83ef03da311c1818d1c81ab03540ba80670ad6147407081890062269487089ea81ab009c948802701aa061620e81e281ab009c0708175030a1ae4276841d01aa30420c2c6b9044643340948e5113a61dc42188da70a0611f4780804703aa02aa0bac0272522009c20e81e300ce009c6e1841d030a026c070851d031200c403581ff204a04743b9876d10721fec239855b103e1e1c06789fd028a115c62b817507c6355a0ffc4231821079e52d90e1140106162768457004e10740338dc302ea061468d8d091816311c63e8d1d07ee3fcc26b872b0b9d05d619a8174830b1074434841d030a078e2118d30830b107435c8423166e312c0048d3282eb15ac6e1846d06320ce405d82cf14760dfa04dc4231905015e0fd8046804f219c0ba80271e160612013c02702ea3c2c22c402782ea019c013811500ae2b8c26d80231e8e0a3a02bc02702ea019c16880571ada047c0f34057891e0b42013c17500ce009c57180230442015c712828b1af231a412d81e280af136c0a28f46804f05d41458027013631a46bc805715d634fa02bc0571fe1026e013814301c2019c2b5851d031200c415240578ed6363c42b8d50804f008c11081751e16019c0ba828b04fa009c79381fe804f14740c4801d0022015c3b9876b0ee220e46c78da7060a009c1a584d7004a140c7c184ff0aba2074717834704b63eb404d85a50c150d2e6a4827118c10096013801d00ae1dac6c787731c860fdc02484d7090211fc01287be804f11ac2328c54804b0d1c2e185c104b609c46cf8fad16aa009c01281670fa243443ae43058516319c25f8d4e81fb119c01480e1028607340ab80fd000a3d820fac3f917ce370c0fa8bf085a3370c296428f823a370c651427d9b860c120ffcd3d051e34aa0e7c58106d50696381856b08ce04e402a81570ed60fcc40c417582ea069467f8cf31c4a127a0d2c175034a30947128458834b05d40d281ff039e09f46b48e25247e34ea13ec1b504f907fe0118221039e07fc6328d4d1ad209c47128d3a83ff019c01181cf0ad203bc28e818903fe09f66308c551c4a120a0ffc22103fe045402a817182e21dca0ffc031054a04740ff8857191e3e1c6a441ff84b608843bc877f1c6e390c809834b04ed073e6a78d6b1c4a073a0bac1a500ce05d43608d771af235446168c690b760fe472884450046135c0f3d1eb194505d60d2806702ea04540f38c0702863414681844319e60fe46218dc318f2135c92485ce83cf05d40a181e683eb135c22241f187f211120f3c1a5004607d40118175022a0694033822103e2088428e818916f635d45bf8d4f18ce370c02a827d19421dcc3b5816702ca135c7218d8f05ea364c2ae8257103e1ef41de81ff04f105d60f381a500ce15a48f583e11c26055c0ba8d031a0a33cc6218c790b760fe423282d1106905d6033856907c2384c0ab91eb034a05d46148be7183230ac5f884671f5a0fe42dd82d184261de20bac0670ad20f84709817702ea055c8f791eb01de14740c48031061e0b441b383b518ca353464f811f02710ed601882a5023e30d424b8391a02a3122152ca35054a27f21b3cca1023e09f2187c21f15f6460484c42d1860a047c16843059942323c61a827119090b460c48235061d09f66a7813918cd079e27681e704fa019c62181a51a0a11ac68185bb180e370c77c8c791ede33aa0f3c02309da06940fa81e704fb0fd422b41f183e201520facc2917ce30646158e39233d07c63b58d8f0ee638fc8cf8c6510ae35320f3c023034a019c77c806b1b86079c6a68d2b191e) (ReplayFast.packedGroup 6 0xa2c5a080ef00120794012c5cb0eee08e47ad830d04d60b547b9401188b200e414580090c5a01141a3803b00120a2c3168011003a12fc822848f1a9e35243b7827d05a21f9c85380250b66102201dc009051618b401d80458442096201dc28b001218b42b98347051641143b9876b1c86363c25f8d4f1a92352c12d8fad245609dc0ab8c8f076e041c7094039801218ac00480390c5e3adc01d8c851a7634ac69b8c13189a047c11281a4807700e42b48459001218bc75b803b07c201146b48c651a9a0f1464f84d701f9011600e900f0ee6390c1128f030e5900ee01182d104423fc43b98e3f007631940d28d4c8077160420c91c31a9100e6004862f08b200240f28573007234ec6958d37189a34e4112805900460f8401d87a90089016626884670052089409482f500aa04e43b9876b0a4238fc3f584150b4a470a01cc57301de00e401183e100b208945bc80b680b341143b98e43008b174411a903f0e5a49cc12a826904ea061c0fd8e1306ca077201cc3af044200741fb803908fa0e5c6328d6f01e2445c64f4039825241143b88da7071a48fa004c0391e1600e4145800905321c543bb8f2b047215a42b18fa703ba166c6f7824e8083172c11e8f5a807301140f580391c4a00240208045007201640048041008a00e420e8c1f18b6355423091130ff61db41e790cd1a35016603b89ed0129010601c8e25008a2de401c80090e2a35a4020807713da346c37486b5078602cc5374041808a35a401c8c29078a0f3c0228d6900121c5468d86e90d6a0f0c02040458072376401c8e250012011405d8038808b00e402c8c0719fe01141808038808b0f3c00486b100721c543748023088604a403380550ee61dc471f8da7008a0e3202cc03900b2002405dc0bb079e1acc358841d1a2d02ee01c80090e2a02ec0678715019a02f42f640cd819a2a1a05dc00900721c5437480bb017a37bc34781e114ae37c42d68a848177002438a86e9150e1c5437480cc80b3002401c871500b2033c02c80bb001208d44fb86b1184a08944e940598176016400440cf864e033c31a86e2819f08d457d83270dc618ec31c8b5a817700e41e780ba819b16a42d785b5150a2a040d48a568177002401c87150dd2008c35983c314de38a41fa40b380ee36cc4f6906b1d1a1254244921f1fa60b641d1842e8073219c01c40958e2a1ba468d841d1d4a27da01cc09501760ae401c4095812a00e405d90b4812b025405d849b0071025605d80b30072002420e8225046a0254697856914b6154c8ec8d2c812b08942a68095092102ce05d8039093602ec0668c45007202ec004806b0165033601c841d0176342401c846101760024059c6b3078610746878715019a033c02a876d01661fec697854d08e5033e8f98590816702cc64190250ee638fc72185e70b6609e2066c6e90b42010205dc423007102e620e8c1a807302e403b909f017200e4681800906ae33fc35880cc817300e400480b919d6301c68180bb01aa33fc80f86ab019d035635880cfa33632da05dc0e1028605bc5918a1d043e17dc84c80b70126080205cc0090072340c01186b3180e110c8c48cea807300e403b909f00720d5c05c8d6900121c5401186b506ae1ba405d40cd80ee1c5425b40b9807201dc84f80b8817701dc4fb40b9807201dc004835700b31c5401186e923f100e601c8347189900e602c8d3b1a9a2de45bb803901de370c19a847b0172050c0b78c5f01760c3c18f9272817701646148d3b1a9a00e45bc8dc3017209c41638d74817330a4011822104be09c412a8d7508da02ea059c56901de05cc09982650395010602089f680b300e4077805922e600e402c80b31582309460c82c703ea30aa059c03900b2050c51d8009044a02cc69b8b6f069611da059c2250286370c2b486b1039e321469584d7023e2894521837501f901666e180090ad21c5401183c304461acc02c925f0aca407c56d84351cde19b4372869b14d605dc702824f14b207542d840598012008c1e187150dd214b402080b8807300e40048715016635a401c80090e2a02cc69b8c25003a35245b48b6d01de06240188059044a403c12f89a50ee61dac12b80cf1c86363c3c1883503420e7417d8278816703bc67e4059807203bc0048c251a6e35246b3801d201e00a43b9876b0fa6363c79788351936055c9108059035a0acc011831506a500e601c84ed01de002438a80b3185234ec6b78d4d003a13442a4802913d60a8c0d38023193e050c0b7911701223fbc05884bb06421a8c2a140b3807213b407780090e2a062401886b10166033408a852d098205bc4d289f7019e1b8c3c1869b0d421f144fc869913b9033635884ed0e2a02e64d589f702861ba2059c6b109da1c5488b849913ee02c637483290dc500e601c84ed00120164077814302de13b438a80b1064e1b8a058c143066603bc0c480310bee0b0c23c80b301621ac45028a65019e0bc43c287b3056902ce4fe8a43145228c432d80b281632ed46144059828603bc0b787150652024491086e3064203ac38780591c2a371a02cc1af035606b201cc00900720162033ca43037a29ea02cc02307861ad427687150dd21304020ca9b148500e600480ef2442024438a8def003200b401c80b8804f107462b400990ce009c00480411e16145a020c067004e00242eb88c300b2)))) (q (q (q (ReplayFast.packedGroup 6 0x316c5f28adf15c20e540928c47009a0f2c619408b88be155423987f91b1e10740038b9f011604947038b33071e087c0ab800100e2095410581dd1dd611042238e7122f2051c94e80df1929051e10581dd18fa037e160841681172e7c22f855508e61fec71b8e91083a062422d8007183e2ae45f7822d1dde15f400a90b30686302c8b190791cc9004686a876d0ff61554239842b085a43540929016800f108c21480df085210740038461172d001e20e8429000e38945e740078846001c045841d0852051c0d282251c0e070400885450a8e154c5e88bd70e063adc5d18b970136055c52a8ef88023069421180070116089470381c1083a10a40088174828f108c003808b083a0694214817306062e5a045c429083a2e44214841d01162f3c211800704da0522045c15b08521074211800704da060c2a3836f17a211b40a3808a830741a420e8429034a108c00385d7177e01ac0c1415b885210740ad90fd179d056e20e842917aa2a642118007034a056c1b78b9705020d7a0adc41d08522f5489d8a9d034a11cc0c187fb0ff22efc3c781471fee2ec45d1811b009904066c781f681e30c9473f404d88be16ec026810101e2056c4ef41db8cda417a0c1c1a50846001c23987fb1d2238dc0c141a58852069420e842908463c2c5e141d58ade05146e4849301ca072c72a83a7030d07267ca807080cf41840ac8066837b3cac3bb82cb07563cca020c04122f106ee8ea8ae91fc60a7a064c1351f2210e40648fc0835f08c422a8fa11d360a2410641ad8c56005a086c135219210e4086415d82ae05720d5c6270daa49142b685f9227a0b241eb851083531ddc14485ea82cb11440b241a38406077a062c5cb018905262278e97046e0522003c42901be001c2148e250345069620e8bd2834710745e741a1822e0c6a0b2c6d50c4e05920c2d1571dcd05b6585800f1a4505ae78d870b0dae0e1a07dc6d701f5001e00382da82bb04b407281ad039607242b981ab244104ce3bb858d047208440ef4007a05a10a400340fb8c4e478a003c00701f610745cb8133174605741498bbe82bb135c1458bd3046239f4529831503820dbc8549005063904ce5cb828b17a62a7454c844f06ee0c8c0e08bbf020e0b5c5e84107824e041c16e40fb883a03ec0038bd5172e2e8c595807b06de05745e9907d173e1fec0e08e9102660ea45df415d9e4a2e7c0e040fb800e10741bb836f03820c8c5ea8bbf02ba2f4c07d907c8093363c0244007997605ac0b681731e1610745d18bd3083a047c26b800706de4a740bac3b1177d05ce20e8bd482db10745c8416b883a2f545c88f0b17a64a7488f8bbe82cf1db43c7918b1f7905767928c6c8093058c0ae80ee800f012422f9057000e437a0b2c5cb2451057670f9034829708cc2e5858d0eee2e9c1418ee6826701ec4f64109844e0042083c6b106f1041611382f481fb0a2c62d40fb8ff63a4471b834481e316ec26b845f20fa415c3fd87f907fa0fec7488ef10a02374435b80f081e7107464140f18d5e3dd2077c4d1250d03ae78d823324a9037e20e8bc281ab3bc43b540cf95f609ea05fc2c31cce486c7d29091017e0baa066c1052435031e8cf825b10621ebc23840bd9442016c4e64045824e152c02240bb87460e9c7f540999e560cbc00a809923023cd2059c4e71d7d02761288f550eee158c186809d06f501160b18f6b2529002602280088023394421882f4801300441808011001200e40778573159a079477c849720ca10d421c840f222e1cd434680b30e0a29547b981a303b20f32059c497081e131477c843b086e076c29d84ae80ef460401f401180ee004404ac2b919d501de211815d002300440048095001201dc00880bd007210740598b3d017502f600880090072025403b8b410022002405980ba80ef01dc0088357229d02ce0f2872d20f2185405940bb828a038491b857103ca407c56d91f309261b443a386c50582460c32681cd20823d2460740b58442089468d40b384ce052c2b886d907c21d5433f82f31c2501de2118076812b079401c862b0ae2025203bc0110012079401c857100ee18ac04ac4510b9608e43bb86d50bba3d6c186826b0b1616140ee82e71bea431203bc1e5012a01dc1a340958ba20a2c2b8821f0442089410b802316f209a4133814b20f20f8406f82f3039901de145857103ca41143b9876b1c86363c03b825504d2099c6c9827704ea2d5c6a683b703f616041b580f30d56391a03bd0450ed636342e8828b0ae2425410e806b00460c5403b8eb70fc61c0c0ab82ff10c2323c00580fa80ef48fc822876b083216046a580b520ce04cc647403b844a2722008c8670021009620e8d2e8023004401d802500b310746964025802200ec24d805900ee00ec008800903ca038420e8b3d0049016602c8077802200ec03b841d189501de0048011007600e42b980e10e2a118414590b7044a17fc20e81e503122cf459b8b3b092234bc05b8dc30e060f1c6848c8300aa394435c809b02ca059c3b987710b7e38fc7218da723860e342d9847d04f209d426683bd04ae1cfc3de80c710ca1bd45044053844a05c402940679b223eb202cc62b001101160a180e1001207941c18403058600e41f08573039a02345668d0723020eb41c2873f053900ee211801190ce004201cc62f051618b2008c0390022) (ReplayFast.packedGroup 6 0x9460018d04849f000c67f424580062c8a10ec003184908660018b6a8423000c6b6420f8006359a106c003184d08160018bda8407000c5e24201800634aa0ffc0031a6d07de0018d3883eb000c62641ed800635c20f3c00317bd078e0018d6a83c3000c68041df800632ba0e9c00319ad07460018cce8387000c64241c1800630d20dfc003193d06d60018ca08357000c64e41a58006326a0d0c0031749063e0018c8e8313000c63c41858006353a0c1c0031a9505d60018bcc82e7000c60c4161800635220adc00319e505260018b56828f000c6a8413d80062f6209dc00317c1041e0018bb281fb000c5dd40f38006304a070c003180d037e0018ac0817f000c63340b9800630f2052c00318c102860018c54813f000c5cc408b80062f9a03bc00318c901360018c42805b39cc0c240278006002465740038846000c01340259f46027a008c5c11ee9001e1198e9b05060832001c423004a1074003828b000634ca003c423011601340c48011009e020c0128239000d00460508010800f001c01285d711860a2c3bb8563061a077413582e505ce00b41768076814300940e1808b8846028401280071f46013404580b9017e028423080a5004902fe20e8003224e34b2045c04d083a00942eb88c308a209140d5808b0142001c230800308e606847c38c82814b3c4405240b98312000c00381250246086417e8d0c814b1fec3fc876d1b1e382402840a18846001c0128fa30021027e145809c8117000c2ac8d3480b305647b040258846009202bc20b07a100960128003216900962118025004f10740018c4a804b108c012808b04da08942308007001207047038059009e020c07491d9004e015c2f1408b883a000c2cc80071432001c1058025000608b40c285d301160704211846123ee0c540038eef045a000c10b825521a615f465d841d1a6616ec0528c83044e40fc949408b800e08b41058003030a174c10b82631ea2190403e91e920f2022a01ec137017d0096211803d004a0044003826d0012000c0e0841d1a5e028404f80588143001c13680090382420c3ff87a10ffa390c2a7841d0006054c684847122e20954641813d06a1009601e8003000e00440708025001233bc6558b19162a46446768c3f020e339484187fb0ff21e3c0504025804a02e420e80de804b000c01240e18006001c01884ed06ae114c0a9883d19de32ac6728c3f21061fe427b839a81bf001c00181c118962cdc59d8d2d01be041c09d8d088143363c4298330807b108c003803d0012028400181c101c210746968c11013f10740018c4b013e09ba070c003057100f601e800700f2000c14640df80062e7c07940b9a102022a02cc00300b1027e0018e44807b001c20e8be5014200f405c81c10006027c17e8578807b1074003826d14322ae401e808a814320fc00180a08117001c0018578804f000c20e8d088023126c001c41d0006004401380fc8023037c003808b001207040708011083a009c7128c5681c3022c20e80271881037e01b841d17ca009e003808b0012009c02780830602001a013c037004e013400381d10676027a013c41d006e118404580030516009c0e840d7846e0dca01ec07d07be49c40a180e102ee00f479440a58bc211844188e3f0e561ff47fd8055031e11ca04fcb9f083a2fba01ec0130079022e65d80039c4a000a008c2250021009e00380090382301460586ed183d000e00181d30006009c0458003000e027c00480a5083a345c06b8edf1aa9035e003800900fa089c1058eef045a15dc4e085ad13a10296001809f083a001c0048f8f1835027e0458003000e070420e8b5d1a2e027c60d80a5037e3552052c123083a001c0528227041e05c42be8eef19e9027e001808b000e037c04e841d1a2e037c67a8b591aaa088c598809e811710740458003000e2d74004807d24c60f7c105907923fa485c8f4408b8006009c0e98aeb000610746aa808b19ea035c0da8c1a81af10745ae845b064e2c72001cf0b0005022e90a80068007000c026c1c1000e012676880088007000c20e804919f631746b08461173e1bb464b8d1d1fee443c6104049883a000c2aa845f009233e462d907d01ae430c3fd87f91ab632543b68d8f1f5a367c0ab80011f7a3f0c60f404988be1074001855520fa16ec3fd87fd0ff23a4471b878f10721814024844f068a022c62384eb1c3204540268c328117155483e87fb1c6e3a441a2844f0b76117c3fe88390c0a1fe46c7841d01de184c2be92430bbe1abc35b81471c323394593808a828f1adc35785bb0aaa41f43fc80ef08be430c3fe88390c0a363c20e83eb15ea022e2f785e9109a3eb42ca84d302c21f5c43290188093117c20e8003009231048878be480930624001808308be107431580491c0e08942218ee90b45012602585551112415c26984d520fa117c86185bb0ffa20e430287f91b1e1fec71b841d180a2ad45f786ed0bde3eb41d98c0b0b2a058431983250f9e0c5c4ee40038092001c20e8c5d1ac2000c7c78c208007107404580031ab9022e20e83951a3a0494230841d0aaa11cc5cf8b33054e325a024c08b01be10740a38d5b18b6012415b4147883a1554003907d0ff2051c0248c1d072a08b410581dd058634620a3c41d18b2000c5f2408b8116037e7c780068117117c2aa841d08e61fec3fc878f0116)) (q (ReplayFast.packedGroup 6 0x232054c0e91f6a063c0488f8702c244e42a5847d02120d0c05440dd9caa037460a40178516005a085c1231d95005e8198027002e0ab415880e924b2029c23e8115031a28643f48ff10ed6363c2c0810a802f40cc65d8009022232ec013804f012a2cd485b822506be3e1c22b81ff05ae3ad400b4111a06632ec00481111976009c02780830832097c2de815b02c23ad40e7858101b2005c01d85671d7504467c38cbb004e013c04184190b7a05240c78159018626f2086c10d166a08040fb81ff01ee44e40e1847d22c9043620c85bd03063ed488f818e82172a9453f40e799be0dcc6bd40d98b7a058475a814681af124c2768333058604fc0a8817f059602b44da89b108f2197c4db810b057502f623d813702de0b3205dc04f05960ae47b04027804e32ec004903280bb09b4089814307be036490881cd02ee082202dc0211d820c540818303011204842018022805708140d0816916a1009e1458cbb004e42dc59a80f3012a03b441f81ff0056008c11183c1024e1ae402e81c302b2174411b80d706d6016c1b3405d85ae02ec073805d017900ae8c7802b010903b604a8b35216e07dc0b180ed0046452c71381fe81db057c8c7824d00bf033c04240278516009c65d805f229d039e09a80bb1351017e213805f01ce03f4042826506622d3c01182230d7217441b540e780be20fc1fb802b0542039c0df840b04be2d140ac846700520346068827281cf20fc5a1802308da0fdc07383c1044603b408686b90ba20b8402d836a821b12940b040ed80460fdc0738223054203b435c838281db008c11183c1054206940ac823706cd039e0c4815b049e119c014848701a33ecc18d405f826a017c7dc846d1f6e10ec7e1817902f6139c0488135022220fc074829105fa039c7a580bb20be034401c85670e0630ec1a640d1a04e46041758edd05de03440fc40e39c620bca058c6690161009e2138026816f0fdc07140278516009a015c36f22ea18d48f64027805602dc77e8027020e09941028331010a03f40b181d7021a008c0bf81a1029a046c4d340278bfe03b4165817f004e09645a281bf03d6102c23484fb09b2046c2a5802310aa13e4927814d1012067c16a84b922d2441417b83bb04ae005c3a5873b0902284c50b86430d11009e07682b3004e149c57781d106ea008c15085812386215441442b381da05fc16582b303c2083c1c7802304461ae411b85d11dc2292a1c7c26f06dd0ace07682b300460a841c781d720e62ca40c4438f804611a4165824f0782088c86b42b381d205340b7836f23da45d2076c29108fa0acc12c8b4503d6102c0b1854b1fee008c09380ed21350ace09a805f056609a411b83511cce0f22159c13501d2024405382b3071e078410785811fee008c1e08223024e1ae48d291c2871f0a4423e8ff700460e3c09381d71f3a0e46014815a871f10640b0438d8aea0aac4dc40b7805609f410e820d1456037c13d828f070e3a4483980b700450e1e0b1877906fb20d40b9402b892600ac8a78db5029e0df404280e91e6e00e423c856d0a2a1cfc263402b9c4e124c015817f059632ec04189bc8057065c015827c86ab0f0435c835485ab058c8b342cb85960b521c2c13d00f208721c1c5d1046e3b84513437f801203f21bdc00904090b866a182e086f31ac42ef437799762a4a1bac269160e02da05dc091017604d475542e1846e3a5c170813504350db654a836c86e732a407b8d5a86df174493982af016d0db61ea8ab117510dae11b8ee113a90da6213813c86cf288430e8a0a86cb045c0d2435f8386010c1004353906a063a1a5c48d0d990d1e26b8278868b006c7b14343826e008a0ccc1df168a2cd40b88198867304d4174c35105cb0244941826b05ca0ba2167c9cd059e272a04bc27d003a025a19ac15922d23e6c7d641018fea0402198c0851b6a04f2196c11b024a09e2165c15905950ca60ef825b16021eaa191cf6d1c590c867fb8022863f3634851807481b7082c116917901b60c768598e67080d0c6e10987791f310c6609480231dd210f218bc00904050bfe1368fa305fd0c3e1118b1085ff080c79280fc8537135c17f410188d60402067c29b019d033609b80cc85b7499c16d430b84721afa098c4e902610c162268448860711a425342ff88d617a20dec1bd1dc210fa17dc2e304c61712099c5ff02660bd607e82650b7631242be8e5122ea008a06ac11f01aa2c4a178ce4b00450bb62dd822718e50b9e7d485b680a7093c029840a812f03f4029826480eb363c6c68075012e03fa16dc5cb0466372c7a887c285b3055c742812a85ab04ac29342d1a3fe080a167d123074a0da2165c16303550b26111847122be36aa0ddc25b10ae3e54937402d845a00b2015c4e10055036e1168e670376098c13080da837708b40dd4003800614b2163c00306150af600191348543000c15042b980060f6a15bc00322890ad60018a9e8553000c6ba42a780062a82152c00315f10a8e0018b78853f000c5b740238006008a14ec00315750a660018c2a8527000c55f428f800630a2146c00316e10a260018b728507000c66a428180062df213ec003172509ee0018bfe84f3000c5f84277800630b213ac003170909c60018b8084df000c5ba426980062c22133c00315cd09960018bdc84bf000c6a64259800635ba12bc0031aed) (ReplayFast.packedGroup 6 0x79a09fcf5105d504e62dd82271b35047e5b18aee81331ddc795825504c60c540388d9321a6007c0ba8149031e026400c410580660aa412d8d9304bd03664228d9302e9030e21390b68167005c19e40a98012079a00ac09104663cac3bb832b002a399c1774043905a07ec7448ea6807311a409084a6806700e414580330086034c132842104bd010e021828b006606fc5bb82a30072005c12c8d25051e012413280210036069c1d0840a8067005c0598039015200cc01182270086030c069856901b239dc3b580f1197604141f7815a820b17446c78d93073e09548dc40f18842058206cc017027a32ec1f7837e8067005c01c80b30ad2125c23d80e50286394c81c918d015e05bc04782bf0b9a00ca069c00924c6081a059c039016601240548023044e010c02780c3000603940698205041e0af40828e510a8a10b465d8ecb010207840ab8f231801034e05480b30046071c01c804900860684210818e816700e41d88016815300e400b8d25007232ec04dc009017a09f2036c3b10045010e01c928d002d00ee0ac80a8807300e42de803902ee034a01cc28b0086097c021803b02ee064c04d8225007243543b58d8f1b1a05d40c78159215201b418a87068073064c04d8043007605dc01c8017031e047c0ba8159201a02cc3b5842b1b1e363409f806c8137010c65d815a808700ec0bb8193051600e4236801708ce010c0df8159022e03dc1a0810c808700ec0bb8cbb032601ac112804308420682035c189068a03f201dc03b0b7a00ec145825f007600e427381771976064c145809b024a056c75a822521aa1dac6c781471cb2055c0ba8ecb00da0954078806a8137026c01dc17701a605dc145803b0842099201dc19300760494276803909ce013c65d80830516036411290d502721dac0ab8d8f1cb2364c12a80f100460b1c1f886e91c9d03660c9803b024a13b4233803909ce05dc0278cbb01060a2c07e8fbf1d961dac0ab8d8f1cb2364c36082550d6203c416389e280770a2c01d80d9081500ee0ca8467007205dc0c98017044a17445c5813d1afe1eac3b9876b04aa1f4c6c7803b1069036606c8038832b32ec01c80d9049d00ee0ab80f10075064e0bb819502e605dc0c9819586ee005a0c9c17702f7108413e417782ee00dc00b4177802e32ec183409b8136058209fc2551d0203fa08fc115022e06942258f8081673b2c0ba403b80460a2c205822709ce013c0598e590075036620080168077084418a803a813700e42368341002d011e7128037043900e602382cb01b200e4293811f15de11a41458b45038e026c01182252402077a08fc039002e38940e84047807216f406c8039002e0a2c5a28269160e125c06e81d1008e034e2108106815710842de4047812203a472b8115008d00e606c80d30156081400d803903563d8c0c1403981a602ac102828b04b20a2406c8017092e0374107912b0072008a055c0d3051a0a2c12c826f01b2005c712820f024a011c0d580f70305011e24b840f0afa3be421d84351c4a03a40278091067602ac01181d9141a011c2a282ab01064194312868d05be3dca069c0d9009e0a2c00b816301a601fc084811f027e045c15c80d7034904fe23480c30219047e0b1846905160e2413281a10136089465d80fc822311a40e38ecb0341042624b809101ba042408a82b7015b02b416180228213058c2348497021a0e24268854b04ca0414084410d9d9604f2069c0d9009e005c712810d0222034c19683648223005c712828b037e102c07b825e81a7005c712803102c61014088854b2272047c3b5879b101212ac0ce819f220a000417b86b701a5047e6c7922b06a504460b181a509b202a40b0410d802e3be421c8497081e03a406c804f01220b4c055811503b23754023801f01063d943bc876d177a015206cc017092e41ac061828b0bfe09ec106828f05260a7410e846902c613442a580d904f205fc196810d04fa01fc0109107071a09cc3be8715102e0b74885410d84f6087406c832d04f200c42a584d102c611a400b840510aa13e492783871012067c3c79169220a0bdc83a86590016034e069852881b30a2c147827b002e125c06c827d220e1de47489073021344ac01140d985160a3c00b833b004641cc74883868187389400b40bd884205ca054c8350ef21e3c7b1811721b500e67df87711b4e1dbc3b4876b1b1e1dcc3e981250036008411386b91ca210b42188ecb20fe42bc0828503032a064c1ac80350cbe07f2013c4270341005e01c8201002e10841014017802e32ec0044005823e00a40d380050529005e8198039004e2cd4100828b216e013c054845703fe049407b81c3002e0254112813905ae058c0fb40178072080459a8027015207fc07b81c3002e0a2c027845701d2057c85b81e50c4a43bc2ab8109004602f408640a980722cd4013828b216e3e1c65d835f044a025201cc419007247fc00480a88073106401c80a9884e05d201dc123246900e601384190b7a005c145825f009e03a405481830072058480581250ee61dc471f8da70186056c041822501b2159c2c081cf0076470c27a847d00463c0471089ce81870a2c12f8625028e16046df843106f100e620c8027002e0a2c12f85bd0152060c0a481e5009e158408880830072030c3f14111892603a4027862523ae37bc0558f011c36))) (q (q (ReplayFast.packedGroup 6 0xa8c00d801308d600140008dc3037e2c4c3b58d8f108a0954061801d88f6171200ac01523fe001400085690026006c072801d092e40e41368113011e0bc200ec0050002370c009801b0096070c26b8b130ed646b410040158036004c2358005000211ec213801509561dac6c7884504aa00642e382690b8a2cd200cc2a50b8a070a00ac0050036004c000900905e1004e002803303ce10840c24005802600cc0028271030a005419e8e250092078c14180f7003e06d200ac033000a0614138801304da286400e801f01b606d403e8f63050500160098ed1000a00640098015034a0a7c00fc26d143208b418e4015800a004c1368a19045a0054134831d15dd00560098eef0afa08b4002820b08d609b450c8031024a45e47338023003e00b478580990ef21db47f8815f002a070a016c26d14320a8c20981be803f089c6c48138800b004c777822d0416077433880f504da2864733800508f6007c06d8c5f00b201f47a880e304c60d3c175401f802608b407a820b22f2086c31f830b1e1e110421d8ef900590016009820b22f2008c07a8019003e0b8c14f826f0292061c26b8005007609d441d8268803f03d40278013041645e40018023045a399c1368a1901b601f40aa817f05960fd45058227069e0b6c07390b71f6a2d1200cc46b002609b450c804f01d23e1c02b80190416476415c803f003a3fc43b58d8f1ed2023400f91cb00de02ec03881570ac211ec12a91c500b3317c775403fa3b2008c00980571f0e389410081c3166a17943bc876d015e11440d4401981d23b3c0094017803a0162009c0e90012019c02780830472019c0318405002e172c00c80131eb600fa033c009010e018c202819900ce0d74822876b1b1e05c40824067803a022411280b500ce3ba40df408982b607ac7b184431dd20622043c063080a005c0d9407fa2f2008a031c063009e00240418301009e002404180330166080407481bb216e3c0400c4063809e00240418301012900d60879163064a08d481f925d02620b1462f40198eee0c3400c81f304d5000604380350002006c031846b009e01fc04480a720b205a431887791d9607fc3f28003022e45d40e8857d21ce46f2053c07f00c6000401a8087015a022600d846b04ba125c04481a5037e0e24725806d15dd022602781690c6204340018117237a074203fc089038a00d4000801b0042018c235804f05f201fc06b80ba8113021c01a800100c611ac2ff8493014e02b482c87790eda1e3c0448315015e008c161823522f205441c08309042902be812811d1fe242da056c035004e070a053c4930b961ddc795823904aa0eac1578315108a1de43b6878f01120a940e18ff1022a06f48b9917903de3dc2044c16909b2040c07f8089022a04740564087814e1de43b68087041e00d40d580010036008403185ff015e07847198b0f04b203160208022815f124c137828d015e09841318f7122e60d8c0118115204a3fc412c814b03ed02be137828d1dd61ddc2e98259204a0144011811506960f92053c087041e124c01a800100c611ac42288591c5a09540f082cb1dd605142b78fc4810f00d40d580010036018c2358b130ed6363c422885904aa07847758ae90b720c5406a40358002018c2358035004604dc7f78325088e3f947fa8157043e43a47164035806a021c10780010036018c235812900a21dac6c7884504aa1ddc7258258806b00d4043d1f3072500d6000801b00c617fc0438219053e024401a80e5251a04b40ff8f3f014e13cc160848b015e47fc02940afa10e1ddc11c83d91e6a068c062827f082100d6043800100360084031846b03a2441c0b187790ef61db43b4810b004639dc10f915b0196432c01a40878002006c031846b0bfe013c268838901ba008c0948ecb00a2055c3b587710e56363c6d38f3d10b20e2c12a8087015e01fc0e981110b9e04240758b4482230fe42de410988d6012c2e78e3b168a180431389f8815f0004094801b00a21dc46d3838b015e4a3420f40af809e00041c4806308d604a47658157003601443b58d8f10b21dc46d3838b010e04b42358ecb02ae02ba043c08103be1b04072808681bb00041c4806308d6447c20d8328815f03941f4409389a23ff2002c38b0a920b9a000c20500c611ac049810702c6000401180af0246080c00e8f61005205d2000c2050126041c0b1804f00fe001407e911f034205fc1b6811710aa05443b5813d1f7a059c00087791ec902be24b8093020e08140578f07021102be04981070046048c1028163009e01fc00280fd00c611ac0d0817f06da044426c84f902aa099426f81650275024e00280fd056a0a9c10280dd04064a340d0808f0046071c0a58264811f125c0728e53045e050c0b78093011e02bc62f8d29057e04fa06ec00501fa10141684005800a013c1368081040a018c0ea813d012e1dac6c7922b1f5a05740d0409784da04cc10183191fe10016136820500c6013c08392950ef21db4002809704ca080c806810903410016031820502c617fc0ba846f005203740d080051f6a04f4712820281bb172c15a82a701ba080c24b830510bd037623588612112008a031c063028e00cc213833c80c7051c019801b0042018c06e81a703d903760198e2503c5018e0da8063092e4a3406e81e280c7006c010928d03da018c14141478066) (ReplayFast.packedGroup 6 0x4c02f400b80ba00bc235804b00561de43c08e37001600e40df85bb233e02dc0119069038500e6019800b0a3a00bc02e802b0efa205c2358169012606b2015c25b10b23eb47a781a1001204aa005d27500ba00bc1298023008a134412d84ed001600e48e78aee80171474005802100560024150811e80bb00bc235805d04a63fdc83481eb031202542dd83f70426016c3bc81df06fe004c82c81e080bb00cc011805d03d6018611f809d0a15017612281e9005e00cc2dd805d031204d403081df00b20ba40f04061826a024401785bb048a07a4235804b1b8603941bf928d03c213cc7a58021012a122c62f80b70f023bdc757405d805e16ec090805d06fe004c010816d03c1017601781df00b60fe40ad405b89ae16ec235831b0b9e002c3c9921c80b341cc077880880a3001412c403f801200bc8cf88291b1e216442b8174806b00fc006800f801e3b52017c03300a206d401a8469005d00d60198051036a00d4017c02f03d900d60198051036a000414c851d006a045402c928b1f220a0c21c8127019a008a02cc1150066000414c8051036a08dc74b83510876498413581f3037100d602c805b006a00cc02881b500020a6409a8ce680b701640198051036a000414c803500f601e414181e702c6152c010832306223e7201ac5d7006601440da82710502000414c84ed04a2016c141812f006a08dc74b802308761ae41118ec11eb6289c0ed8e8280b700cc02881b500020a640eb832080b300cc000829900a206d41e982a880a300cc0288467030901460198001053200dc019833d030a00a402c82830002014414c40598066000414c801301ca050493c81ed01520d6c02d402f802e00cc138828100b2007e7e1801f037201740bc8261005d016600b803304e20a0419c4053802e08c400280590046031c0f481270d7211ac27385d709da3f0c7bb8091026a3e9402e8179065e018412a8261050a0bbc0298f711a161de423e8d951d2228b44ff819b0c11017611884e708f6024409a8fa51f22017421d8f4b1ea23dc2031c2550075017662f821680b33fdc00b40539f2e3f0a028c3f702360564068404f80f2036a002c005002e097c20c8037216d001600b8455000a013c1298db9010a0f4c0d4404f802e00cc024cfa3013900fe0ac8213096900ee014846b039249ba018c0011e1600b600380f2803700a4235800104f20cb426b8159066a45a40708809046601d200bc00102e6000400b8475051d005e0198001053213b402585d70b76001c079849702e6165c00b856704ee18a4358840f0afa15dc1bc8a85105202c41a391ac802f125c207803300020a640b9859700520fe424b85bb08d6012c2be8577002e03a426284a1082a1fb471b81b123f60dc42788a72802f00040bd40078002453a002c0010026037c5158007000a09f403e80da800b109c0024015862a03e47d54013802649e400280090315004e136800780124544002c005000e349400080bc800f0014069800104fa001c13282ff06c1001e06981750066079c000827d1c2e06ec07e4005831a001418b820704050016210820080030054009846b000a0004003847b003604f415382b509b611442b084930ece3e340ba920b020e1b2401481a10076005c101401b8062006c00a8013000a000401684510ac2124c2b286df24160454028876b1b1e21640ad806b03bd00c600a8005000200b42b084510aca124c905817d04da07a423d8f8d0d9200ec819402d81e2001e009846b000a00b400380fd04b6025c3b58d8f01b1001e002802d0062068426b843d002a004c235823300920c54003831f04e61dac61b4007806200fc0168005034201246c280150b9608cc7a8800102ae0564083856901ca14f452a84ad0eee0c2c2f582630732377400385fd050e0c4a024cf2b002900fe002802d0062068401f810701ee05d201fc015000a00b411e80310342135c21e801308d60004027856901ca050c01f876b063e055c0e581cd07be020201fc005005a00c421e82b5054e004c04b8ff101fa023c1014031802a3cac1978005005a0054000847b054e0ad401d8031040500ee24b85048063001420c8174805b0054009846b005a00ec024402d805a0054009846b007e00b401880050002370c15280e50ad2006c276804f0ef21db4028805d000501260188aef005a006c00a801308d6447c011812900a21dac6c7803f9e622112018c01308d6006c589876b1b1e211412a802d1d360052016c02d00360054009846b007e06240188b12807f00140168015002611ac0008dc303be00ee7df80318ed6363c78e402d802a004c23585ff04da096c3d582210189005e08b8016802b00540028e25206500560098005000200540168021003600c412d88591c661de43b6801b0bfe013c205808116ee0a8c3158b1313ae0b940df4031800a000423d802d003600540098a1d03d6014c1228e4b004645d419384271dda0252016c0150026001417a813c802b0054002813d0036000423d829f04da07a4009846b06d207fc24b85c505f6095413080d91ee21de451f8362802b004c0028001002a00b42dd8031201239440114031800a004c01685bb0096068426b9285020e0b440ba91ad10520bb4036402d800a099200ac01308d60014000801508f60a8c0168b451f7e1dac6c7884504aa109c2e290b6805b)) (q (ReplayFast.packedGroup 6 0x1c713800a801f00040088023001a01dc002804d0b02003c0fa808b1c4a0fbc052400780020044011800d00ee001402680090172001c0008223046e37147508065022a0c5422980a523861f541aa400780020014026800901720044011800d00ee088c045812300aa1dcc71f91c3014a3894003401180220004003800500160c02008c00104ce0934067400f8002003403b857d0b02184c0fa400d8002001400480b9001a008c012808b009a088400583c1051608e478882ce801b0a2c02080058002001403b8f0b0002001e0fa800108320282002c0050002082c578800d0115001600080070ee6001457880550115001e000820b15e2022c003800d844e01fa003c0011c7e32ec7779103017d00160008af1011600141338a1b022e048c09281c100460294270824100790016000820b217202e2001c09f0003000400380050066000c0f181bb02c100060068001000e00140198299037605ca006c83f001a00cc0f6800704b6003c136800d000a0dec2938e2503ee054c1648d18801f001c006800502a63464187800d006607b2003c007002200340f04007801e001c229883d0022003410284210305004600880078002003c0038e2501e5004641f800f8066000c0f18003049e000c0b0800f000610640ff400f80060a7c006820f000a00ec12a801c801b003400080bd1c4e000c078800d801e00dc00681e900060004008829f027a093c1c280da8023003c006851d000a00cc0a78db50022065c009807904a2062404a85bb07ee0e44691401388a63e4407e400f801a11a40028033000600040258299043a09f407085bb1f0e015c712827904f603cc26c83f70fde2b7440a882918de09dc26e8023057206dc6d5833f003100360018001008e003413680050066000c0008299043a09f40798f87001209e4007827a801b000c0068e2702790036136851d000a175c001800901da00340b182d903a1003600a800d1f0e004a006c015002e053c0a9800c802f0014019800303c6003c0d2400d8a3a09b4004817f000a175c0198023001a06d408c862b1421005613680090006389c0e84013800600cc0f18321001b00141e0800c80230d5c76d80fc801f1364242400d844600148e881010f510016002800308160004713828e800b0014018400b810600240404005800a094c01140059eaa0ccc0a080331b7201240428c6d035d000e008800d001e001400081730052002c07a8017041a00bc01984ed0026045400183df049205ac07d82770a923cc414b40138022003c002800102e600a400b820d0016134488a8001041a05a407f831524c90046002800102e600a41fc8017041a002c017926b051d00360058005000209ec017801101e63c2c0064011800a000413d800b005e0044006c00d051d00460028001005e05cc00b820d001605a4268827b0236152c007826d00520fe407a846b09da012c2eb801b0b9608cc23f8481063e20242808011086638ec0db87910f02005490e4011800203d40bf820d02d20a7414985c30b821f5c3d1885b00220ccc0aa82291415004611586bb0322291a007c005000205cc01483f9002e083400580f509a20a74149802f08d6012c070800f0ef21df43c0878f102e173c147801304f63c2c2a584fb0a5242a407991a3066a128c05b86f30d3212040084013800a000404d400f800200ac070400b8002001400b800b051e09e406f8a2b006611bc7a2914f01e5002e0178001000a005c106800f04f6058c268800b0b9e1e041be400f800a000413c8001000a4a34016400b800a00041fc8172800b002c93c800500460534005824700d210ec2ea9186800b001409381150016090c79d8541020e109c59a4005801609b40f4800504d2003c59a8427009e041a007cf8f0156041a002c00f005e0014006801306a200e40c74013801e0014009802f001611ac04880c91f2239e40ab8e2d0efa1e7c0c0801f1cde159c13a401f8016014c0174013805e16ec02c800b00263cec10282a704da07a400f4013805e003400581a100f2004a002c00f006a002c0028f3b04c9001601a800504b2152c0b1800f005e11ac88383230ef2032c74884cb000a09640b1854b220e1df43cf819f0042002c017846b037e05fc13983370462282a00cc58123f5004e005826d03d20a9406d81a0801f04d4005800f00262cac0e182a504da07a406d8026802700d4005802f08d6135c006815909f20014118825902fe152c42a89af033e2024009400f826a00d4005802f00f200640d08265001b016c006800e803304d401a802f08d6008400c81bf000a135c0ac85c704b213e413987790a963a4474a4019804204d401785bb00b2003c0d581350016063c23d80390832006201cc063005d003e235800f00b500d60058fa10496141c12984550351004e1a49104801700bc02e825b08d6002c00980351f86055c03987791c6e467c19040358026002c02e802f1fee008c8cf803f018e20a408085268027002c009800907a64a3405190b68027002c002805d005e3fdc1e9802304b201145a2400b80ba00bc00980230016467c01f80c710520a6c577400b800a002c019806104b1004e005825300a241a4005802f00ba096c23585bb007200d402f81f700262cd202fc05d005e135c0f8846b0b76096c01a800b018216f4009837a8073463c11d81ab054a) (ReplayFast.packedGroup 1 0x50006108400080a0800b000400280090172013400680770022008c11183c1001e001c0058013014a049c35c91c300864582009c005001e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29579 : (runProg 6 (evenMask 217) (s29579,get4 s29579 0) p29579).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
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
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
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
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [27, 24] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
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
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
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
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2552 := (m.upC 49 0 [51, 53, 57] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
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
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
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
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4033 := (m.poolC true [7, 55] [4] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 50] [32] 0 1 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [58] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5993 := (m.poolC false [3, 34] [24] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [58] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6065 := (m.poolC false [5, 34] [24] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6069 := (m.poolC false [5, 39] [24] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 39] [58] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 29] [58] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6135 := (m.poolC false [6, 34] [58] 0 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6137 := (m.poolC false [6, 39] [24] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 45] [58] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6257 := (m.poolC false [12, 34] [24] 0 0 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 29] [58] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 46] [58] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 54] [24] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 33] [24] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6455 := (m.poolC false [23, 33] [58] 0 0 (by decide))
  have Z6457 := (m.poolC false [23, 34] [24] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6459 := (m.poolC false [23, 34] [58] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6497 := (m.poolC false [29, 34] [24] 0 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6501 := (m.poolC false [29, 39] [24] 0 0 (by decide))
  have Z6502 := (m.poolC false [29, 39] [24] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 39] [58] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 39] [58] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [24] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [58] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6569 := (m.poolC false [34, 39] [24] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 39] [58] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6577 := (m.poolC false [34, 45] [24] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6607 := (m.poolC false [39, 45] [58] 0 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6611 := (m.poolC false [39, 46] [58] 0 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6621 := (m.poolC false [39, 54] [24] 0 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6623 := (m.poolC false [39, 54] [58] 0 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6656 := (m.poolC false [45, 46] [58] 0 1 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6680 := (m.poolC false [46, 53] [58] 0 1 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  intro h8 h36 h38 h52 h56 h71 h74 h82 h85 h99 h104 h108 h116
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u71 := negOk (f:=f) (i:=71) (fun eq => h71 ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u82 (R u74 (R u65 Z69 65) 74) 82)
  have u10 := (R u74 Z459 74)
  have u81 := (R u85 (R u82 (R u65 Z862 65) 82) 85)
  have u18 := (R u82 Z883 82)
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u100 := (R u36 Z1818 36)
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have good : Claims4 f s29579 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3708,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u52 Z1008 52),(R Z4962 u56 56),(R u52 Z1008 52),(R u52 Z1008 52)⟩,⟨(R u101 (R u65 Z1703 65) 101),Z6940,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,Z2821⟩,⟨⟨(R (R Z402 u71 71) u104 104),(R Z4024 u8 8),(R (R Z402 u71 71) u104 104),(R (R Z402 u71 71) u104 104)⟩,⟨Z1233,(R Z5858 u56 56),Z1233,Z1233⟩,⟨Z2134,Z7347,Z2134,Z2134⟩,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨Z643,Z4348,Z643,Z643⟩,⟨(R u91 Z1422 91),Z6308,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R Z2353 u38 38),(R Z7662 u104 104),(R Z2353 u38 38),(R Z2353 u38 38)⟩,Z3241⟩,⟨⟨Z773,Z4672,Z773,Z773⟩,⟨Z1547,(R Z6624 u104 104),Z1547,Z1547⟩,(R u52 Z2553 52),Z3390⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3762,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1109,Z5091,Z1109,Z1109⟩,⟨(R u52 (R u36 Z1828 36) 52),(R Z7007 u99 99),(R u52 (R u36 Z1828 36) 52),(R u52 (R u36 Z1828 36) 52)⟩,Z2887⟩,⟨⟨(R u74 Z498 74),(R Z4108 u56 56),(R u74 Z498 74),(R u74 Z498 74)⟩,⟨Z1250,(R Z6000 u104 104),Z1250,Z1250⟩,⟨Z2170,(R Z7375 u104 104),Z2170,Z2170⟩,(R u121 Z3138 121)⟩,⟨⟨Z681,Z4428,Z681,Z681⟩,⟨Z1476,(R Z6462 u104 104),Z1476,Z1476⟩,⟨Z2389,(R Z7706 u104 104),Z2389,Z2389⟩,Z3274⟩,⟨⟨(R Z802 u8 8),Z4728,(R Z802 u8 8),(R Z802 u8 8)⟩,⟨(R u27 Z1572 27),Z6769,(R u27 Z1572 27),(R u27 Z1572 27)⟩,(R Z2646 u99 99),Z3475⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u100 100),Z3837,(R (R Z189 u66 66) u100 100),(R (R Z189 u66 66) u100 100)⟩,⟨(R u82 Z1132 82),(R Z5187 u56 56),(R u82 Z1132 82),(R u82 Z1132 82)⟩,⟨(R u101 Z1896 101),(R (R Z7109 u71 71) u99 99),(R u101 Z1896 101),(R u101 Z1896 101)⟩,(R u121 Z2936 121)⟩,⟨⟨(R u91 Z554 91),Z4188,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u82 (R u74 Z1347 74) 82),(R Z6072 u104 104),(R u82 (R u74 Z1347 74) 82),(R u82 (R u74 Z1347 74) 82)⟩,⟨(R u108 Z2268 108),Z7447,(R u108 Z2268 108),(R u108 Z2268 108)⟩,Z3184⟩,⟨⟨(R u74 Z708 74),Z4508,(R u74 Z708 74),(R u74 Z708 74)⟩,⟨Z1510,(R Z6540 u104 104),Z1510,Z1510⟩,⟨Z2433,Z7754,Z2433,Z2433⟩,Z3302⟩,⟨⟨Z820,(R Z4784 u8 8),Z820,Z820⟩,⟨Z1620,(R Z6831 u104 104),Z1620,Z1620⟩,(R u37 Z2712 37),Z3578⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),Z3881,(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,⟨(R u85 Z1175 85),Z5529,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R u37 Z1962 37),(R (R Z7146 u71 71) u104 104),(R u37 Z1962 37),(R u37 Z1962 37)⟩,(R u121 Z2973 121)⟩,⟨⟨(R u74 Z602 74),Z4256,(R u74 Z602 74),(R u74 Z602 74)⟩,⟨(R u91 Z1388 91),(R (R Z6136 u71 71) u99 99),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u101 Z2311 101),Z7482,(R u101 Z2311 101),(R u101 Z2311 101)⟩,Z3204⟩,⟨⟨Z732,(R Z4608 u56 56),Z732,Z732⟩,⟨Z1530,(R Z6584 u99 99),Z1530,Z1530⟩,⟨(R u108 Z2462 108),(R Z7794 u99 99),(R u108 Z2462 108),(R u108 Z2462 108)⟩,Z3337⟩,⟨⟨(R u82 (R (R Z933 u66 66) u81 81) 82),(R (R Z4855 u8 8) u56 56),(R u82 (R (R Z933 u66 66) u81 81) 82),(R u82 (R (R Z933 u66 66) u81 81) 82)⟩,⟨Z1648,(R Z6862 u104 104),Z1648,Z1648⟩,(R (R Z2776 u38 38) u56 56),Z3619⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3742,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u82 Z1026 82),Z5056,(R u82 Z1026 82),(R u82 Z1026 82)⟩,⟨(R Z1737 u38 38),Z6982,(R Z1737 u38 38),(R Z1737 u38 38)⟩,(R Z2830 u56 56)⟩,⟨⟨Z406,(R (R Z4035 u8 8) u56 56),Z406,Z406⟩,⟨Z1237,(R Z5870 u56 56),Z1237,Z1237⟩,⟨(R u108 Z2145 108),Z7357,(R u108 Z2145 108),(R u108 Z2145 108)⟩,(R Z3075 u44 44)⟩,⟨⟨Z660,Z4360,Z660,Z660⟩,⟨(R u91 Z1426 91),(R Z6320 u104 104),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2368,(R Z7688 u99 99),Z2368,Z2368⟩,Z3257⟩,⟨⟨Z777,Z4688,Z777,Z777⟩,⟨Z1551,Z6656,Z1551,Z1551⟩,Z2584,Z3437⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3810,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R (R Z1118 u18 18) u21 21),(R Z5123 u56 56),(R (R Z1118 u18 18) u21 21),(R (R Z1118 u18 18) u21 21)⟩,⟨(R u52 (R u36 Z1837 36) 52),(R Z7013 u104 104),(R u52 (R u36 Z1837 36) 52),(R u52 (R u36 Z1837 36) 52)⟩,(R (R Z2906 u104 104) u116 116)⟩,⟨⟨(R u74 (R Z507 u66 66) 74),Z4132,(R u74 (R Z507 u66 66) 74),(R u74 (R Z507 u66 66) 74)⟩,⟨(R u57 (R u27 Z1269 27) 57),Z6038,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R Z2195 u44 44),Z7389,(R Z2195 u44 44),(R Z2195 u44 44)⟩,Z3155⟩,⟨⟨Z691,Z4452,Z691,Z691⟩,⟨Z1483,(R Z6498 u99 99),Z1483,Z1483⟩,⟨Z2404,(R Z7711 u104 104),Z2404,Z2404⟩,Z3283⟩,⟨⟨Z808,(R Z4757 u8 8),Z808,Z808⟩,⟨(R u91 Z1586 91),Z6774,(R u91 Z1586 91),(R u91 Z1586 91)⟩,(R u52 (R u36 Z2655 36) 52),Z3545⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),Z3859,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨Z1136,(R Z5218 u56 56),Z1136,Z1136⟩,⟨(R u101 (R Z1904 u69 69) 101),(R (R Z7120 u71 71) u104 104),(R u101 (R Z1904 u69 69) 101),(R u101 (R Z1904 u69 69) 101)⟩,(R u121 Z2942 121)⟩,⟨⟨Z560,Z4208,Z560,Z560⟩,⟨(R u82 (R u74 Z1353 74) 82),Z6084,(R u82 (R u74 Z1353 74) 82),(R u82 (R u74 Z1353 74) 82)⟩,⟨(R u108 (R Z2273 u100 100) 108),(R Z7455 u99 99),(R u108 (R Z2273 u100 100) 108),(R u108 (R Z2273 u100 100) 108)⟩,Z3192⟩,⟨⟨Z712,Z4528,Z712,Z712⟩,⟨Z1515,Z6558,Z1515,Z1515⟩,⟨Z2438,(R (R Z7770 u99 99) u104 104),Z2438,Z2438⟩,Z3306⟩,⟨⟨Z824,(R Z4798 u8 8),Z824,Z824⟩,⟨Z1627,Z6845,Z1627,Z1627⟩,(R u101 Z2734 101),Z3593⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z3888,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,⟨(R u85 Z1189 85),(R Z5734 u56 56),(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨(R u37 Z1973 37),(R (R Z7151 u71 71) u104 104),(R u37 Z1973 37),(R u37 Z1973 37)⟩,(R u121 Z2977 121)⟩,⟨⟨(R u108 (R u74 Z606 74) 108),Z4288,(R u108 (R u74 Z606 74) 108),(R u108 (R u74 Z606 74) 108)⟩,⟨(R u91 Z1392 91),(R Z6146 u71 71),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u101 Z2320 101),(R Z7643 u99 99),(R u101 Z2320 101),(R u101 Z2320 101)⟩,Z3208⟩,⟨⟨Z739,Z4624,Z739,Z739⟩,⟨Z1534,(R Z6605 u104 104),Z1534,Z1534⟩,⟨(R u108 Z2468 108),(R Z7805 u104 104),(R u108 Z2468 108),(R u108 Z2468 108)⟩,Z3353⟩,⟨⟨(R u27 Z941 27),(R Z4883 u8 8),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1652,Z6917,Z1652,Z1652⟩,Z2790,Z3641⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3749,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1040 u116 116),(R Z5069 u56 56),(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨(R Z1763 u66 66),(R Z6992 u99 99),(R Z1763 u66 66),(R Z1763 u66 66)⟩,Z2839⟩,⟨⟨(R u74 (R u65 Z437 65) 74),(R Z4048 u8 8),(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,⟨Z1241,Z5968,Z1241,Z1241⟩,⟨(R u108 Z2154 108),(R Z7364 u99 99),(R u108 Z2154 108),(R u108 Z2154 108)⟩,Z3105⟩,⟨⟨(R Z669 u69 69),Z4380,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u91 Z1430 91),Z6340,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2376,Z7695,Z2376,Z2376⟩,Z3262⟩,⟨⟨Z783,Z4704,Z783,Z783⟩,⟨(R u27 Z1558 27),(R Z6722 u99 99),(R u27 Z1558 27),(R u27 Z1558 27)⟩,(R Z2588 u116 116),Z3446⟩⟩,⟨⟨⟨Z141,Z3817,Z141,Z141⟩,⟨(R u85 Z1124 85),(R Z5168 u56 56),(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨(R u37 Z1885 37),(R Z7058 u71 71),(R u37 Z1885 37),(R u37 Z1885 37)⟩,(R u57 Z2915 57)⟩,⟨⟨(R u27 Z518 27),Z4148,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z6060,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u108 Z2250 108),Z7431,(R u108 Z2250 108),(R u108 Z2250 108)⟩,Z3172⟩,⟨⟨Z700,Z4468,Z700,Z700⟩,⟨Z1496,(R Z6504 u104 104),Z1496,Z1496⟩,⟨Z2418,(R Z7738 u99 99),Z2418,Z2418⟩,Z3292⟩,⟨⟨Z812,(R Z4771 u8 8),Z812,Z812⟩,⟨(R u91 Z1596 91),(R Z6784 u99 99),(R u91 Z1596 91),(R u91 Z1596 91)⟩,(R u52 Z2662 52),Z3563⟩⟩,⟨⟨⟨(R (R Z269 u8 8) u38 38),Z3864,(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨(R u82 Z1140 82),(R Z5404 u56 56),(R u82 Z1140 82),(R u82 Z1140 82)⟩,⟨(R u101 Z1939 101),(R Z7132 u71 71),(R u101 Z1939 101),(R u101 Z1939 101)⟩,(R u57 Z2947 57)⟩,⟨⟨(R (R Z588 u10 10) u44 44),Z4228,(R (R Z588 u10 10) u44 44),(R (R Z588 u10 10) u44 44)⟩,⟨(R u91 Z1378 91),Z6098,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u37 Z2278 37),(R Z7463 u104 104),(R u37 Z2278 37),(R u37 Z2278 37)⟩,Z3196⟩,⟨⟨(R u74 Z716 74),(R Z4540 u56 56),(R u74 Z716 74),(R u74 Z716 74)⟩,⟨Z1520,(R (R Z6569 u99 99) u104 104),Z1520,Z1520⟩,⟨Z2445,(R (R Z7775 u99 99) u104 104),Z2445,Z2445⟩,Z3310⟩,⟨⟨Z828,(R Z4808 u8 8),Z828,Z828⟩,⟨Z1631,(R Z6851 u99 99),Z1631,Z1631⟩,(R u101 (R u85 Z2742 85) 101),Z3602⟩⟩,⟨⟨⟨(R Z323 u8 8),(R Z3988 u8 8),(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1206,(R Z5749 u56 56),Z1206,Z1206⟩,⟨(R u36 Z2016 36),(R Z7299 u104 104),(R u36 Z2016 36),(R u36 Z2016 36)⟩,(R u121 Z2981 121)⟩,⟨⟨(R u108 Z610 108),Z4304,(R u108 Z610 108),(R u108 Z610 108)⟩,⟨(R u27 Z1397 27),Z6250,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2335,Z7649,Z2335,Z2335⟩,Z3219⟩,⟨⟨Z753,Z4648,Z753,Z753⟩,⟨Z1539,(R Z6610 u104 104),Z1539,Z1539⟩,⟨Z2477,(R Z7810 u104 104),Z2477,Z2477⟩,Z3376⟩,⟨⟨(R u91 Z971 91),(R Z4892 u8 8),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1656,(R Z6924 u104 104),Z1656,Z1656⟩,Z2797,Z3663⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u69 69) u81 81),Z3756,(R (R (R (R u65 Z34 65) u66 66) u69 69) u81 81),(R (R (R (R u65 Z34 65) u66 66) u69 69) u81 81)⟩,⟨(R u85 (R Z1092 u69 69) 85),Z5082,(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,⟨(R u52 (R u36 Z1821 36) 52),(R (R Z7001 u99 99) u104 104),(R u52 (R u36 Z1821 36) 52),(R u52 (R u36 Z1821 36) 52)⟩,Z2853⟩,⟨⟨(R u65 Z450 65),Z4088,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1245,(R Z5993 u99 99),Z1245,Z1245⟩,⟨(R u108 (R u74 Z2159 74) 108),(R Z7369 u99 99),(R u108 (R u74 Z2159 74) 108),(R u108 (R u74 Z2159 74) 108)⟩,(R u57 Z3118 57)⟩,⟨⟨Z674,(R Z4408 u56 56),Z674,Z674⟩,⟨(R Z1469 u21 21),Z6455,(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨Z2380,(R Z7700 u99 99),Z2380,Z2380⟩,Z3267⟩,⟨⟨Z793,(R Z4715 u56 56),Z793,Z793⟩,⟨(R u27 Z1565 27),(R (R Z6740 u71 71) u104 104),(R u27 Z1565 27),(R u27 Z1565 27)⟩,(R (R Z2641 u99 99) u116 116),Z3465⟩⟩,⟨⟨⟨Z173,Z3824,Z173,Z173⟩,⟨(R u85 (R u82 Z1128 82) 85),(R Z5179 u56 56),(R u85 (R u82 Z1128 82) 85),(R u85 (R u82 Z1128 82) 85)⟩,⟨(R u101 Z1891 101),(R Z7072 u71 71),(R u101 Z1891 101),(R u101 Z1891 101)⟩,(R u121 Z2932 121)⟩,⟨⟨(R u91 Z544 91),(R Z4175 u56 56),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R (R Z1331 u10 10) u18 18),(R Z6068 u99 99),(R (R Z1331 u10 10) u18 18),(R (R Z1331 u10 10) u18 18)⟩,⟨(R u108 Z2259 108),Z7438,(R u108 Z2259 108),(R u108 Z2259 108)⟩,Z3178⟩,⟨⟨(R u74 Z704 74),Z4488,(R u74 Z704 74),(R u74 Z704 74)⟩,⟨Z1503,(R Z6534 u99 99),Z1503,Z1503⟩,⟨Z2429,(R Z7743 u104 104),Z2429,Z2429⟩,Z3297⟩,⟨⟨Z816,(R Z4777 u8 8),Z816,Z816⟩,⟨Z1608,(R Z6820 u99 99),Z1608,Z1608⟩,Z2700,Z3570⟩⟩,⟨⟨⟨Z287,Z3875,Z287,Z287⟩,⟨Z1156,(R Z5460 u56 56),Z1156,Z1156⟩,⟨Z1958,(R (R Z7140 u71 71) u99 99),Z1958,Z1958⟩,(R u57 Z2952 57)⟩,⟨⟨(R u74 Z592 74),(R Z4240 u56 56),(R u74 Z592 74),(R u74 Z592 74)⟩,⟨(R u91 Z1383 91),(R Z6128 u71 71),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u37 Z2291 37),Z7474,(R u37 Z2291 37),(R u37 Z2291 37)⟩,Z3200⟩,⟨⟨Z726,Z4592,Z726,Z726⟩,⟨Z1526,(R Z6577 u99 99),Z1526,Z1526⟩,⟨Z2455,(R Z7786 u99 99),Z2455,Z2455⟩,Z3315⟩,⟨⟨(R u82 Z924 82),(R (R Z4834 u8 8) u56 56),(R u82 Z924 82),(R u82 Z924 82)⟩,⟨Z1640,(R Z6857 u104 104),Z1640,Z1640⟩,Z2758,Z3614⟩⟩,⟨⟨⟨Z391,(R Z4004 u8 8),Z391,Z391⟩,⟨(R (R Z1227 u8 8) u56 56),(R Z5847 u56 56),(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,⟨(R u121 Z2106 121),(R Z7335 u104 104),(R u121 Z2106 121),(R u121 Z2106 121)⟩,(R u57 (R u27 Z3012 27) 57)⟩,⟨⟨Z630,Z4324,Z630,Z630⟩,⟨(R u27 Z1401 27),(R Z6264 u104 104),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2345,(R Z7657 u99 99),Z2345,Z2345⟩,Z3234⟩,⟨⟨Z763,(R Z4659 u56 56),Z763,Z763⟩,⟨Z1543,(R Z6620 u104 104),Z1543,Z1543⟩,⟨(R u121 Z2519 121),(R Z7817 u104 104),(R u121 Z2519 121),(R u121 Z2519 121)⟩,Z3384⟩,⟨⟨(R Z985 u81 81),(R (R Z4900 u8 8) u56 56),(R Z985 u81 81),(R Z985 u81 81)⟩,⟨(R u37 (R u1 Z1672 1) 37),Z6935,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,Z2803,Z3689⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3713,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u82 Z1016 82),(R Z5032 u56 56),(R u82 Z1016 82),(R u82 Z1016 82)⟩,⟨(R u101 (R u65 Z1704 65) 101),Z6972,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,Z2824⟩,⟨⟨(R (R Z403 u71 71) u104 104),(R Z4028 u8 8),(R (R Z403 u71 71) u104 104),(R (R Z403 u71 71) u104 104)⟩,⟨Z1234,(R Z5863 u56 56),Z1234,Z1234⟩,⟨(R Z2138 u44 44),(R Z7353 u99 99),(R Z2138 u44 44),(R Z2138 u44 44)⟩,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨Z644,Z4352,Z644,Z644⟩,⟨(R u91 Z1423 91),Z6310,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R Z2354 u38 38),(R Z7664 u104 104),(R Z2354 u38 38),(R Z2354 u38 38)⟩,Z3245⟩,⟨⟨(R Z774 u71 71),Z4676,(R Z774 u71 71),(R Z774 u71 71)⟩,⟨Z1548,(R Z6626 u104 104),Z1548,Z1548⟩,Z2573,Z3432⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3763,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1110,Z5095,Z1110,Z1110⟩,⟨(R u52 (R u36 Z1830 36) 52),(R Z7008 u99 99),(R u52 (R u36 Z1830 36) 52),(R u52 (R u36 Z1830 36) 52)⟩,Z2889⟩,⟨⟨(R u74 Z501 74),Z4112,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨Z1253,Z6006,Z1253,Z1253⟩,⟨Z2181,(R Z7376 u104 104),Z2181,Z2181⟩,(R u121 Z3143 121)⟩,⟨⟨Z685,Z4436,Z685,Z685⟩,⟨Z1477,(R Z6464 u104 104),Z1477,Z1477⟩,⟨Z2392,(R Z7707 u104 104),Z2392,Z2392⟩,Z3276⟩,⟨⟨Z805,Z4732,Z805,Z805⟩,⟨(R u91 Z1580 91),(R Z6770 u99 99),(R u91 Z1580 91),(R u91 Z1580 91)⟩,(R u52 Z2649 52),Z3530⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u100 100),Z3841,(R (R Z190 u66 66) u100 100),(R (R Z190 u66 66) u100 100)⟩,⟨(R u82 Z1133 82),(R Z5188 u56 56),(R u82 Z1133 82),(R u82 Z1133 82)⟩,⟨(R u101 Z1898 101),(R (R Z7110 u71 71) u104 104),(R u101 Z1898 101),(R u101 Z1898 101)⟩,(R u121 Z2939 121)⟩,⟨⟨(R u91 Z555 91),Z4196,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u82 (R u74 Z1350 74) 82),Z6078,(R u82 (R u74 Z1350 74) 82),(R u82 (R u74 Z1350 74) 82)⟩,⟨(R u108 (R Z2270 u100 100) 108),Z7448,(R u108 (R Z2270 u100 100) 108),(R u108 (R Z2270 u100 100) 108)⟩,Z3186⟩,⟨⟨(R u74 Z709 74),Z4512,(R u74 Z709 74),(R u74 Z709 74)⟩,⟨Z1511,Z6546,Z1511,Z1511⟩,⟨Z2434,Z7756,Z2434,Z2434⟩,Z3303⟩,⟨⟨Z821,(R (R Z4795 u8 8) u56 56),Z821,Z821⟩,⟨Z1621,(R Z6839 u99 99),Z1621,Z1621⟩,(R u37 Z2714 37),Z3579⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z3882,(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,⟨(R u85 Z1176 85),Z5602,(R u85 Z1176 85),(R u85 Z1176 85)⟩,⟨(R u37 Z1969 37),(R (R Z7147 u71 71) u104 104),(R u37 Z1969 37),(R u37 Z1969 37)⟩,(R u121 Z2974 121)⟩,⟨⟨(R u74 Z603 74),Z4264,(R u74 Z603 74),(R u74 Z603 74)⟩,⟨(R u91 Z1389 91),(R (R Z6137 u71 71) u104 104),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u101 Z2313 101),Z7633,(R u101 Z2313 101),(R u101 Z2313 101)⟩,Z3205⟩,⟨⟨Z733,Z4612,Z733,Z733⟩,⟨Z1531,(R Z6590 u99 99),Z1531,Z1531⟩,⟨Z2464,(R Z7795 u99 99),Z2464,Z2464⟩,Z3339⟩,⟨⟨(R u82 (R (R Z934 u66 66) u81 81) 82),(R Z4857 u8 8),(R u82 (R (R Z934 u66 66) u81 81) 82),(R u82 (R (R Z934 u66 66) u81 81) 82)⟩,⟨Z1649,Z6871,Z1649,Z1649⟩,(R (R Z2777 u38 38) u56 56),Z3620⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3743,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u82 Z1027 82),Z5058,(R u82 Z1027 82),(R u82 Z1027 82)⟩,⟨(R (R Z1760 u66 66) u100 100),(R Z6983 u99 99),(R (R Z1760 u66 66) u100 100),(R (R Z1760 u66 66) u100 100)⟩,(R Z2831 u56 56)⟩,⟨⟨(R u1 Z417 1),(R (R Z4036 u8 8) u56 56),(R u1 Z417 1),(R u1 Z417 1)⟩,⟨Z1238,(R Z5871 u56 56),Z1238,Z1238⟩,⟨(R u108 (R u74 Z2147 74) 108),Z7359,(R u108 (R u74 Z2147 74) 108),(R u108 (R u74 Z2147 74) 108)⟩,(R u108 Z3090 108)⟩,⟨⟨(R Z665 u69 69),Z4364,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u91 Z1427 91),Z6328,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2371,(R Z7689 u104 104),Z2371,Z2371⟩,Z3258⟩,⟨⟨Z778,Z4692,Z778,Z778⟩,⟨Z1552,Z6666,Z1552,Z1552⟩,(R u82 Z2585 82),Z3439⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3811,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1119 u21 21),(R Z5134 u56 56),(R Z1119 u21 21),(R Z1119 u21 21)⟩,⟨(R u37 Z1879 37),(R Z7014 u104 104),(R u37 Z1879 37),(R u37 Z1879 37)⟩,(R (R Z2908 u104 104) u116 116)⟩,⟨⟨(R u74 (R Z509 u66 66) 74),Z4136,(R u74 (R Z509 u66 66) 74),(R u74 (R Z509 u66 66) 74)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z6042,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u108 Z2197 108),Z7424,(R u108 Z2197 108),(R u108 Z2197 108)⟩,Z3158⟩,⟨⟨(R Z694 u10 10),(R Z4456 u56 56),(R Z694 u10 10),(R Z694 u10 10)⟩,⟨(R u85 Z1487 85),(R Z6501 u104 104),(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨Z2406,(R (R Z7733 u99 99) u104 104),Z2406,Z2406⟩,(R Z3288 u56 56)⟩,⟨⟨Z809,(R (R Z4764 u8 8) u56 56),Z809,Z809⟩,⟨(R u91 Z1590 91),Z6776,(R u91 Z1590 91),(R u91 Z1590 91)⟩,(R u52 Z2656 52),Z3546⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),Z3860,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨Z1137,Z5220,Z1137,Z1137⟩,⟨(R u101 Z1936 101),(R (R Z7128 u71 71) u99 99),(R u101 Z1936 101),(R u101 Z1936 101)⟩,(R u121 Z2943 121)⟩,⟨⟨Z565,Z4212,Z565,Z565⟩,⟨(R u27 Z1363 27),Z6090,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R u108 (R Z2274 u100 100) 108),(R Z7458 u99 99),(R u108 (R Z2274 u100 100) 108),(R u108 (R Z2274 u100 100) 108)⟩,Z3193⟩,⟨⟨Z713,Z4532,Z713,Z713⟩,⟨Z1516,Z6562,Z1516,Z1516⟩,⟨Z2439,(R (R Z7771 u99 99) u104 104),Z2439,Z2439⟩,Z3307⟩,⟨⟨Z825,(R Z4799 u8 8),Z825,Z825⟩,⟨Z1628,Z6847,Z1628,Z1628⟩,(R u101 (R u85 Z2736 85) 101),Z3594⟩⟩,⟨⟨⟨Z320,(R Z3976 u8 8),Z320,Z320⟩,⟨(R Z1199 u71 71),Z5736,(R Z1199 u71 71),(R Z1199 u71 71)⟩,⟨(R u37 Z1974 37),Z7296,(R u37 Z1974 37),(R u37 Z1974 37)⟩,(R u121 Z2978 121)⟩,⟨⟨(R u108 (R u74 Z607 74) 108),Z4292,(R u108 (R u74 Z607 74) 108),(R u108 (R u74 Z607 74) 108)⟩,⟨(R u91 Z1393 91),(R Z6148 u71 71),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u101 Z2322 101),(R Z7644 u104 104),(R u101 Z2322 101),(R u101 Z2322 101)⟩,Z3209⟩,⟨⟨Z747,Z4628,Z747,Z747⟩,⟨Z1536,(R Z6606 u104 104),Z1536,Z1536⟩,⟨Z2471,(R Z7806 u104 104),Z2471,Z2471⟩,Z3372⟩,⟨⟨(R u27 Z945 27),(R (R Z4885 u8 8) u56 56),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1653,Z6921,Z1653,Z1653⟩,Z2792,Z3642⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3750,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u85 Z1070 85),Z5070,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R u36 Z1773 36),(R Z6993 u104 104),(R u36 Z1773 36),(R u36 Z1773 36)⟩,Z2840⟩,⟨⟨(R u74 (R u65 Z441 65) 74),Z4052,(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,⟨Z1242,Z5970,Z1242,Z1242⟩,⟨(R u108 (R u74 Z2156 74) 108),(R Z7365 u99 99),(R u108 (R u74 Z2156 74) 108),(R u108 (R u74 Z2156 74) 108)⟩,(R u57 Z3106 57)⟩,⟨⟨(R Z670 u69 69),Z4388,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨Z1446,Z6342,Z1446,Z1446⟩,⟨Z2377,Z7696,Z2377,Z2377⟩,Z3263⟩,⟨⟨Z784,Z4708,Z784,Z784⟩,⟨(R u27 Z1559 27),(R Z6723 u104 104),(R u27 Z1559 27),(R u27 Z1559 27)⟩,Z2594,Z3449⟩⟩,⟨⟨⟨(R u36 Z161 36),Z3818,(R u36 Z161 36),(R u36 Z161 36)⟩,⟨(R u85 Z1125 85),Z5171,(R u85 Z1125 85),(R u85 Z1125 85)⟩,⟨(R (R u37 Z1888 37) u38 38),(R (R Z7059 u71 71) u99 99),(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,(R u57 Z2929 57)⟩,⟨⟨(R u27 Z522 27),Z4156,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1307,Z6062,Z1307,Z1307⟩,⟨(R u108 Z2252 108),Z7434,(R u108 Z2252 108),(R u108 Z2252 108)⟩,Z3173⟩,⟨⟨Z701,Z4472,Z701,Z701⟩,⟨Z1500,Z6510,Z1500,Z1500⟩,⟨Z2420,(R Z7739 u99 99),Z2420,Z2420⟩,Z3293⟩,⟨⟨Z813,(R Z4772 u8 8),Z813,Z813⟩,⟨(R u91 Z1597 91),(R Z6785 u104 104),(R u91 Z1597 91),(R u91 Z1597 91)⟩,(R u52 (R u36 Z2663 36) 52),Z3564⟩⟩,⟨⟨⟨(R (R Z270 u8 8) u38 38),Z3866,(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨Z1141,(R Z5408 u56 56),Z1141,Z1141⟩,⟨(R u101 Z1940 101),(R Z7134 u71 71),(R u101 Z1940 101),(R u101 Z1940 101)⟩,(R u57 Z2949 57)⟩,⟨⟨(R (R Z589 u10 10) u44 44),Z4232,(R (R Z589 u10 10) u44 44),(R (R Z589 u10 10) u44 44)⟩,⟨(R u91 Z1379 91),(R Z6106 u71 71),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u37 Z2281 37),(R Z7465 u104 104),(R u37 Z2281 37),(R u37 Z2281 37)⟩,Z3197⟩,⟨⟨Z717,Z4544,Z717,Z717⟩,⟨Z1522,(R (R Z6570 u99 99) u104 104),Z1522,Z1522⟩,⟨Z2449,(R Z7782 u99 99),Z2449,Z2449⟩,Z3311⟩,⟨⟨Z829,(R (R Z4809 u8 8) u56 56),Z829,Z829⟩,⟨Z1632,(R Z6853 u99 99),Z1632,Z1632⟩,(R u101 (R u85 Z2745 85) 101),Z3603⟩⟩,⟨⟨⟨(R Z324 u8 8),(R Z3992 u8 8),(R Z324 u8 8),(R Z324 u8 8)⟩,⟨Z1212,Z5797,Z1212,Z1212⟩,⟨(R (R (R Z2035 u8 8) u38 38) u56 56),Z7301,(R (R (R Z2035 u8 8) u38 38) u56 56),(R (R (R Z2035 u8 8) u38 38) u56 56)⟩,(R u121 Z2982 121)⟩,⟨⟨(R u108 Z611 108),Z4308,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R u27 Z1398 27),Z6254,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2339,(R (R Z7652 u99 99) u104 104),Z2339,Z2339⟩,Z3225⟩,⟨⟨Z754,Z4652,Z754,Z754⟩,⟨Z1540,(R Z6611 u104 104),Z1540,Z1540⟩,⟨(R u108 Z2480 108),(R Z7811 u104 104),(R u108 Z2480 108),(R u108 Z2480 108)⟩,Z3378⟩,⟨⟨(R u91 Z979 91),(R (R Z4894 u8 8) u56 56),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1657,Z6926,Z1657,Z1657⟩,Z2800,Z3666⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3757,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u85 (R (R Z1093 u69 69) u81 81) 85),Z5083,(R u85 (R (R Z1093 u69 69) u81 81) 85),(R u85 (R (R Z1093 u69 69) u81 81) 85)⟩,⟨(R u36 Z1822 36),(R Z7003 u99 99),(R u36 Z1822 36),(R u36 Z1822 36)⟩,Z2855⟩,⟨⟨(R u74 Z488 74),Z4096,(R u74 Z488 74),(R u74 Z488 74)⟩,⟨Z1246,(R Z5994 u99 99),Z1246,Z1246⟩,⟨Z2160,(R Z7371 u104 104),Z2160,Z2160⟩,(R u121 Z3132 121)⟩,⟨⟨Z675,Z4412,Z675,Z675⟩,⟨Z1470,(R Z6457 u99 99),Z1470,Z1470⟩,⟨Z2381,(R Z7702 u99 99),Z2381,Z2381⟩,Z3268⟩,⟨⟨Z796,(R Z4716 u56 56),Z796,Z796⟩,⟨(R u27 Z1566 27),Z6764,(R u27 Z1566 27),(R u27 Z1566 27)⟩,(R Z2642 u116 116),Z3469⟩⟩,⟨⟨⟨Z175,Z3825,Z175,Z175⟩,⟨(R u85 Z1129 85),Z5180,(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨(R u101 Z1892 101),(R (R Z7073 u71 71) u99 99),(R u101 Z1892 101),(R u101 Z1892 101)⟩,(R u121 Z2933 121)⟩,⟨⟨(R u91 Z546 91),(R Z4176 u56 56),(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R (R Z1332 u10 10) u18 18),(R Z6069 u104 104),(R (R Z1332 u10 10) u18 18),(R (R Z1332 u10 10) u18 18)⟩,⟨(R u108 Z2261 108),Z7439,(R u108 Z2261 108),(R u108 Z2261 108)⟩,Z3180⟩,⟨⟨Z705,Z4492,Z705,Z705⟩,⟨Z1504,(R Z6535 u99 99),Z1504,Z1504⟩,⟨Z2430,(R Z7745 u104 104),Z2430,Z2430⟩,Z3298⟩,⟨⟨Z817,(R Z4778 u8 8),Z817,Z817⟩,⟨Z1614,(R Z6821 u104 104),Z1614,Z1614⟩,(R u37 Z2703 37),Z3572⟩⟩,⟨⟨⟨Z288,Z3876,Z288,Z288⟩,⟨Z1158,(R Z5490 u56 56),Z1158,Z1158⟩,⟨(R u37 Z1959 37),(R (R Z7142 u71 71) u99 99),(R u37 Z1959 37),(R u37 Z1959 37)⟩,(R u57 Z2953 57)⟩,⟨⟨(R u74 Z593 74),Z4244,(R u74 Z593 74),(R u74 Z593 74)⟩,⟨(R u91 Z1384 91),(R Z6130 u71 71),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u101 Z2304 101),Z7476,(R u101 Z2304 101),(R u101 Z2304 101)⟩,Z3201⟩,⟨⟨Z727,Z4596,Z727,Z727⟩,⟨Z1527,(R Z6578 u99 99),Z1527,Z1527⟩,⟨(R Z2458 u44 44),(R Z7788 u99 99),(R Z2458 u44 44),(R Z2458 u44 44)⟩,Z3316⟩,⟨⟨(R u82 Z927 82),(R Z4843 u8 8),(R u82 Z927 82),(R u82 Z927 82)⟩,⟨Z1641,(R Z6858 u104 104),Z1641,Z1641⟩,Z2762,Z3615⟩⟩,⟨⟨⟨Z393,(R Z4008 u8 8),Z393,Z393⟩,⟨Z1229,(R Z5848 u56 56),Z1229,Z1229⟩,⟨Z2112,Z7343,Z2112,Z2112⟩,(R u57 (R u27 Z3014 27) 57)⟩,⟨⟨Z639,Z4328,Z639,Z639⟩,⟨(R u27 Z1402 27),Z6270,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2348,(R Z7658 u99 99),Z2348,Z2348⟩,Z3236⟩,⟨⟨Z766,(R Z4660 u56 56),Z766,Z766⟩,⟨Z1544,(R Z6621 u104 104),Z1544,Z1544⟩,⟨(R Z2537 u81 81),Z7834,(R Z2537 u81 81),(R Z2537 u81 81)⟩,Z3385⟩,⟨⟨Z989,Z4906,Z989,Z989⟩,⟨(R u37 (R u1 Z1677 1) 37),Z6936,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,Z2804,Z3690⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3716,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u82 Z1018 82),(R Z5052 u56 56),(R u82 Z1018 82),(R u82 Z1018 82)⟩,⟨Z1712,(R Z6973 u99 99),Z1712,Z1712⟩,(R Z2827 u56 56)⟩,⟨⟨(R (R Z404 u71 71) u104 104),(R Z4032 u8 8),(R (R Z404 u71 71) u104 104),(R (R Z404 u71 71) u104 104)⟩,⟨Z1235,(R Z5864 u56 56),Z1235,Z1235⟩,⟨(R (R Z2140 u10 10) u44 44),(R Z7354 u104 104),(R (R Z2140 u10 10) u44 44),(R (R Z2140 u10 10) u44 44)⟩,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨Z647,(R Z4355 u56 56),Z647,Z647⟩,⟨(R u91 Z1424 91),(R Z6314 u99 99),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R Z2355 u38 38),(R Z7665 u104 104),(R Z2355 u38 38),(R Z2355 u38 38)⟩,Z3247⟩,⟨⟨(R Z775 u71 71),(R Z4680 u56 56),(R Z775 u71 71),(R Z775 u71 71)⟩,⟨Z1549,(R Z6628 u104 104),Z1549,Z1549⟩,(R u82 Z2574 82),Z3433⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3764,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1111,(R Z5098 u56 56),Z1111,Z1111⟩,⟨(R u36 Z1831 36),(R Z7010 u104 104),(R u36 Z1831 36),(R u36 Z1831 36)⟩,Z2894⟩,⟨⟨(R u74 Z504 74),Z4116,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z6030 u71 71),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R Z2193 u44 44),Z7385,(R Z2193 u44 44),(R Z2193 u44 44)⟩,(R u121 Z3144 121)⟩,⟨⟨Z686,Z4444,Z686,Z686⟩,⟨(R u85 Z1481 85),Z6494,(R u85 Z1481 85),(R u85 Z1481 85)⟩,⟨Z2398,(R Z7709 u104 104),Z2398,Z2398⟩,Z3277⟩,⟨⟨Z806,(R (R Z4747 u8 8) u56 56),Z806,Z806⟩,⟨(R u91 Z1584 91),(R Z6771 u104 104),(R u91 Z1584 91),(R u91 Z1584 91)⟩,(R u52 (R u36 Z2650 36) 52),Z3538⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u100 100),Z3854,(R (R Z191 u66 66) u100 100),(R (R Z191 u66 66) u100 100)⟩,⟨(R u82 Z1134 82),(R Z5189 u56 56),(R u82 Z1134 82),(R u82 Z1134 82)⟩,⟨(R u101 Z1899 101),(R Z7118 u71 71),(R u101 Z1899 101),(R u101 Z1899 101)⟩,(R u121 Z2940 121)⟩,⟨⟨(R u91 Z557 91),Z4200,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u82 Z1351 82),Z6080,(R u82 Z1351 82),(R u82 Z1351 82)⟩,⟨(R u108 (R Z2271 u100 100) 108),Z7450,(R u108 (R Z2271 u100 100) 108),(R u108 (R Z2271 u100 100) 108)⟩,Z3187⟩,⟨⟨(R u74 Z710 74),Z4520,(R u74 Z710 74),(R u74 Z710 74)⟩,⟨Z1512,Z6550,Z1512,Z1512⟩,⟨Z2435,Z7757,Z2435,Z2435⟩,Z3304⟩,⟨⟨Z822,(R Z4796 u8 8),Z822,Z822⟩,⟨Z1622,(R Z6840 u104 104),Z1622,Z1622⟩,(R u101 Z2729 101),Z3589⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z3883,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,⟨(R u85 Z1178 85),(R Z5648 u56 56),(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨(R u37 Z1970 37),(R (R Z7149 u71 71) u104 104),(R u37 Z1970 37),(R u37 Z1970 37)⟩,(R u121 Z2975 121)⟩,⟨⟨(R u108 (R u74 Z604 74) 108),Z4272,(R u108 (R u74 Z604 74) 108),(R u108 (R u74 Z604 74) 108)⟩,⟨(R u91 Z1390 91),(R (R Z6138 u71 71) u104 104),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u101 Z2316 101),(R Z7634 u99 99),(R u101 Z2316 101),(R u101 Z2316 101)⟩,Z3206⟩,⟨⟨Z735,Z4616,Z735,Z735⟩,⟨Z1532,(R Z6592 u99 99),Z1532,Z1532⟩,⟨Z2465,(R Z7796 u99 99),Z2465,Z2465⟩,Z3341⟩,⟨⟨(R u82 (R Z935 u66 66) 82),(R Z4869 u8 8),(R u82 (R Z935 u66 66) 82),(R u82 (R Z935 u66 66) 82)⟩,⟨Z1650,(R (R Z6892 u71 71) u99 99),Z1650,Z1650⟩,(R Z2778 u38 38),Z3633⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3746,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u82 Z1029 82),Z5065,(R u82 Z1029 82),(R u82 Z1029 82)⟩,⟨(R (R Z1761 u66 66) u100 100),(R Z6984 u104 104),(R (R Z1761 u66 66) u100 100),(R (R Z1761 u66 66) u100 100)⟩,Z2834⟩,⟨⟨(R u1 Z424 1),(R Z4040 u8 8),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1239,(R Z5958 u71 71),Z1239,Z1239⟩,⟨(R u74 Z2150 74),Z7361,(R u74 Z2150 74),(R u74 Z2150 74)⟩,(R u108 Z3097 108)⟩,⟨⟨(R Z666 u69 69),Z4372,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u91 Z1428 91),Z6332,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2374,Z7691,Z2374,Z2374⟩,Z3259⟩,⟨⟨Z780,(R Z4696 u56 56),Z780,Z780⟩,⟨Z1553,Z6680,Z1553,Z1553⟩,(R u82 Z2586 82),Z3441⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3814,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u85 (R u82 Z1122 82) 85),Z5146,(R u85 (R u82 Z1122 82) 85),(R u85 (R u82 Z1122 82) 85)⟩,⟨(R u37 Z1880 37),(R Z7015 u104 104),(R u37 Z1880 37),(R u37 Z1880 37)⟩,(R (R Z2910 u104 104) u116 116)⟩,⟨⟨(R u74 (R Z510 u66 66) 74),Z4140,(R u74 (R Z510 u66 66) 74),(R u74 (R Z510 u66 66) 74)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z6044,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u108 Z2203 108),(R Z7425 u99 99),(R u108 Z2203 108),(R u108 Z2203 108)⟩,Z3160⟩,⟨⟨(R u74 Z698 74),Z4460,(R u74 Z698 74),(R u74 Z698 74)⟩,⟨(R u85 Z1488 85),(R Z6502 u104 104),(R u85 Z1488 85),(R u85 Z1488 85)⟩,⟨Z2414,(R Z7735 u99 99),Z2414,Z2414⟩,(R Z3290 u56 56)⟩,⟨⟨Z810,(R Z4766 u8 8),Z810,Z810⟩,⟨(R u91 Z1591 91),Z6778,(R u91 Z1591 91),(R u91 Z1591 91)⟩,(R u52 (R u36 Z2657 36) 52),Z3550⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z3861,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨(R u82 Z1138 82),(R Z5308 u56 56),(R u82 Z1138 82),(R u82 Z1138 82)⟩,⟨(R u101 Z1937 101),(R (R Z7129 u71 71) u104 104),(R u101 Z1937 101),(R u101 Z1937 101)⟩,(R u121 Z2945 121)⟩,⟨⟨(R Z586 u10 10),Z4220,(R Z586 u10 10),(R Z586 u10 10)⟩,⟨(R u27 Z1365 27),Z6092,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R u108 (R Z2275 u100 100) 108),(R Z7459 u99 99),(R u108 (R Z2275 u100 100) 108),(R u108 (R Z2275 u100 100) 108)⟩,Z3194⟩,⟨⟨(R u74 Z714 74),Z4536,(R u74 Z714 74),(R u74 Z714 74)⟩,⟨Z1518,Z6564,Z1518,Z1518⟩,⟨Z2443,(R (R Z7773 u99 99) u104 104),Z2443,Z2443⟩,Z3308⟩,⟨⟨Z826,(R Z4802 u8 8),Z826,Z826⟩,⟨Z1629,(R (R Z6848 u99 99) u104 104),Z1629,Z1629⟩,(R u101 Z2738 101),Z3595⟩⟩,⟨⟨⟨(R Z321 u8 8),(R Z3980 u8 8),(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1201,(R Z5747 u56 56),Z1201,Z1201⟩,⟨(R u101 Z1998 101),Z7297,(R u101 Z1998 101),(R u101 Z1998 101)⟩,(R u121 Z2979 121)⟩,⟨⟨Z608,Z4296,Z608,Z608⟩,⟨(R u27 Z1395 27),(R Z6158 u71 71),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2329,Z7646,Z2329,Z2329⟩,Z3210⟩,⟨⟨Z749,(R Z4636 u56 56),Z749,Z749⟩,⟨Z1537,(R Z6607 u104 104),Z1537,Z1537⟩,⟨(R u108 Z2473 108),(R Z7807 u104 104),(R u108 Z2473 108),(R u108 Z2473 108)⟩,Z3373⟩,⟨⟨(R u27 Z954 27),(R Z4887 u8 8),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1654,Z6922,Z1654,Z1654⟩,Z2794,Z3644⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3752,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u85 (R (R Z1089 u69 69) u81 81) 85),Z5071,(R u85 (R (R Z1089 u69 69) u81 81) 85),(R u85 (R (R Z1089 u69 69) u81 81) 85)⟩,⟨Z1791,Z6995,Z1791,Z1791⟩,Z2841⟩,⟨⟨(R u65 Z443 65),Z4072,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1243,Z5982,Z1243,Z1243⟩,⟨(R u108 Z2157 108),(R Z7367 u99 99),(R u108 Z2157 108),(R u108 Z2157 108)⟩,(R u57 Z3112 57)⟩,⟨⟨Z671,Z4396,Z671,Z671⟩,⟨Z1447,Z6453,Z1447,Z1447⟩,⟨Z2378,(R (R Z7697 u99 99) u104 104),Z2378,Z2378⟩,Z3264⟩,⟨⟨Z787,(R Z4712 u56 56),Z787,Z787⟩,⟨(R u27 Z1560 27),(R Z6738 u71 71),(R u27 Z1560 27),(R u27 Z1560 27)⟩,(R u52 Z2595 52),Z3456⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3820,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R u85 (R u82 Z1126 82) 85),(R Z5174 u56 56),(R u85 (R u82 Z1126 82) 85),(R u85 (R u82 Z1126 82) 85)⟩,⟨(R u101 Z1889 101),(R (R Z7060 u71 71) u104 104),(R u101 Z1889 101),(R u101 Z1889 101)⟩,(R u121 Z2930 121)⟩,⟨⟨(R u27 Z531 27),Z4164,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R (R Z1328 u10 10) u18 18),(R Z6065 u99 99),(R (R Z1328 u10 10) u18 18),(R (R Z1328 u10 10) u18 18)⟩,⟨(R u108 Z2255 108),(R Z7435 u99 99),(R u108 Z2255 108),(R u108 Z2255 108)⟩,Z3174⟩,⟨⟨(R u74 Z702 74),Z4480,(R u74 Z702 74),(R u74 Z702 74)⟩,⟨Z1501,Z6512,Z1501,Z1501⟩,⟨Z2425,(R Z7740 u99 99),Z2425,Z2425⟩,Z3295⟩,⟨⟨Z814,(R Z4775 u8 8),Z814,Z814⟩,⟨(R u91 Z1598 91),Z6787,(R u91 Z1598 91),(R u91 Z1598 91)⟩,(R u52 (R u36 Z2667 36) 52),Z3566⟩⟩,⟨⟨⟨(R (R Z271 u8 8) u38 38),Z3868,(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨Z1148,(R Z5412 u56 56),Z1148,Z1148⟩,⟨(R u101 Z1941 101),(R (R (R Z7137 u71 71) u99 99) u104 104),(R u101 Z1941 101),(R u101 Z1941 101)⟩,(R u57 Z2950 57)⟩,⟨⟨(R Z590 u44 44),Z4236,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u91 Z1380 91),(R Z6110 u71 71),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u37 Z2284 37),(R Z7466 u104 104),(R u37 Z2284 37),(R u37 Z2284 37)⟩,Z3198⟩,⟨⟨Z721,Z4548,Z721,Z721⟩,⟨Z1524,(R (R Z6571 u99 99) u104 104),Z1524,Z1524⟩,⟨Z2450,(R Z7784 u99 99),Z2450,Z2450⟩,Z3313⟩,⟨⟨(R u82 Z920 82),(R Z4811 u8 8),(R u82 Z920 82),(R u82 Z920 82)⟩,⟨Z1634,(R Z6854 u99 99),Z1634,Z1634⟩,(R u101 (R u85 Z2746 85) 101),Z3604⟩⟩,⟨⟨⟨Z326,(R Z3996 u8 8),Z326,Z326⟩,⟨(R (R Z1224 u8 8) u56 56),Z5829,(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨(R u57 Z2067 57),Z7333,(R u57 Z2067 57),(R u57 Z2067 57)⟩,Z2998⟩,⟨⟨Z618,Z4312,Z618,Z618⟩,⟨(R u27 Z1399 27),(R Z6257 u99 99),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2341,(R Z7654 u99 99),Z2341,Z2341⟩,Z3232⟩,⟨⟨Z757,Z4656,Z757,Z757⟩,⟨Z1541,(R Z6612 u104 104),Z1541,Z1541⟩,⟨(R Z2485 u104 104),(R Z7815 u104 104),(R Z2485 u104 104),(R Z2485 u104 104)⟩,Z3380⟩,⟨⟨(R u91 Z980 91),(R (R Z4898 u8 8) u56 56),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1658,Z6931,Z1658,Z1658⟩,Z2801,Z3668⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3758,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u85 (R (R Z1094 u69 69) u81 81) 85),(R Z5084 u56 56),(R u85 (R (R Z1094 u69 69) u81 81) 85),(R u85 (R (R Z1094 u69 69) u81 81) 85)⟩,⟨(R u52 (R u36 Z1824 36) 52),(R Z7004 u99 99),(R u52 (R u36 Z1824 36) 52),(R u52 (R u36 Z1824 36) 52)⟩,Z2856⟩,⟨⟨(R u74 Z491 74),Z4100,(R u74 Z491 74),(R u74 Z491 74)⟩,⟨Z1247,(R Z5995 u99 99),Z1247,Z1247⟩,⟨(R u74 Z2161 74),(R Z7372 u104 104),(R u74 Z2161 74),(R u74 Z2161 74)⟩,(R u121 Z3136 121)⟩,⟨⟨Z679,Z4416,Z679,Z679⟩,⟨(R Z1473 u21 21),(R Z6458 u99 99),(R Z1473 u21 21),(R Z1473 u21 21)⟩,⟨Z2382,(R Z7703 u99 99),Z2382,Z2382⟩,Z3270⟩,⟨⟨(R Z799 u8 8),(R Z4720 u56 56),(R Z799 u8 8),(R Z799 u8 8)⟩,⟨(R u27 Z1570 27),Z6767,(R u27 Z1570 27),(R u27 Z1570 27)⟩,(R (R Z2644 u99 99) u116 116),Z3470⟩⟩,⟨⟨⟨Z184,Z3830,Z184,Z184⟩,⟨(R u85 Z1130 85),(R Z5183 u56 56),(R u85 Z1130 85),(R u85 Z1130 85)⟩,⟨(R u101 Z1894 101),(R (R Z7074 u71 71) u104 104),(R u101 Z1894 101),(R u101 Z1894 101)⟩,(R u121 Z2934 121)⟩,⟨⟨(R u91 Z548 91),Z4180,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u82 Z1344 82),(R Z6070 u104 104),(R u82 Z1344 82),(R u82 Z1344 82)⟩,⟨(R u108 Z2262 108),(R Z7444 u99 99),(R u108 Z2262 108),(R u108 Z2262 108)⟩,Z3181⟩,⟨⟨Z706,(R Z4500 u56 56),Z706,Z706⟩,⟨Z1507,(R Z6536 u99 99),Z1507,Z1507⟩,⟨Z2431,(R Z7746 u104 104),Z2431,Z2431⟩,Z3299⟩,⟨⟨Z818,(R (R Z4780 u8 8) u56 56),Z818,Z818⟩,⟨Z1617,Z6829,Z1617,Z1617⟩,(R u37 Z2706 37),Z3574⟩⟩,⟨⟨⟨Z289,Z3879,Z289,Z289⟩,⟨(R Z1169 u21 21),(R Z5499 u56 56),(R Z1169 u21 21),(R Z1169 u21 21)⟩,⟨(R u37 Z1960 37),(R (R Z7143 u71 71) u99 99),(R u37 Z1960 37),(R u37 Z1960 37)⟩,(R u57 Z2955 57)⟩,⟨⟨(R u108 (R u74 Z595 74) 108),Z4248,(R u108 (R u74 Z595 74) 108),(R u108 (R u74 Z595 74) 108)⟩,⟨(R u91 Z1385 91),(R (R Z6134 u71 71) u99 99),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u101 Z2307 101),Z7478,(R u101 Z2307 101),(R u101 Z2307 101)⟩,Z3202⟩,⟨⟨Z728,Z4600,Z728,Z728⟩,⟨Z1528,(R Z6580 u99 99),Z1528,Z1528⟩,⟨(R Z2460 u44 44),(R Z7789 u99 99),(R Z2460 u44 44),(R Z2460 u44 44)⟩,Z3321⟩,⟨⟨(R u82 (R (R Z930 u66 66) u81 81) 82),(R (R Z4845 u8 8) u56 56),(R u82 (R (R Z930 u66 66) u81 81) 82),(R u82 (R (R Z930 u66 66) u81 81) 82)⟩,⟨Z1642,(R Z6860 u104 104),Z1642,Z1642⟩,Z2771,Z3616⟩⟩,⟨⟨⟨Z396,(R Z4016 u8 8),Z396,Z396⟩,⟨Z1230,(R Z5849 u56 56),Z1230,Z1230⟩,⟨Z2117,(R Z7344 u99 99),Z2117,Z2117⟩,(R u57 (R u27 Z3015 27) 57)⟩,⟨⟨Z640,Z4336,Z640,Z640⟩,⟨(R u27 Z1404 27),Z6286,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R Z2350 u38 38),(R Z7659 u99 99),(R Z2350 u38 38),(R Z2350 u38 38)⟩,Z3239⟩,⟨⟨(R Z771 u71 71),Z4664,(R Z771 u71 71),(R Z771 u71 71)⟩,⟨Z1545,(R Z6622 u104 104),Z1545,Z1545⟩,⟨Z2541,Z7836,Z2541,Z2541⟩,Z3386⟩,⟨⟨(R u52 Z999 52),(R Z4917 u56 56),(R u52 Z999 52),(R u52 Z999 52)⟩,⟨(R u37 (R u1 Z1678 1) 37),(R Z6937 u99 99),(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,Z2805,Z3694⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3722,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1021,(R Z5053 u56 56),Z1021,Z1021⟩,⟨(R u36 Z1726 36),(R Z6974 u104 104),(R u36 Z1726 36),(R u36 Z1726 36)⟩,(R Z2829 u56 56)⟩,⟨⟨(R Z405 u104 104),(R (R Z4033 u8 8) u56 56),(R Z405 u104 104),(R Z405 u104 104)⟩,⟨Z1236,(R Z5869 u56 56),Z1236,Z1236⟩,⟨(R (R Z2141 u10 10) u44 44),Z7356,(R (R Z2141 u10 10) u44 44),(R (R Z2141 u10 10) u44 44)⟩,Z3052⟩,⟨⟨Z650,(R Z4356 u56 56),Z650,Z650⟩,⟨(R u91 Z1425 91),(R Z6318 u104 104),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2367,(R Z7666 u104 104),Z2367,Z2367⟩,Z3251⟩,⟨⟨(R Z776 u71 71),Z4684,(R Z776 u71 71),(R Z776 u71 71)⟩,⟨Z1550,Z6654,Z1550,Z1550⟩,(R u82 Z2577 82),Z3434⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3799,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1115,Z5100,Z1115,Z1115⟩,⟨(R u52 (R u36 Z1834 36) 52),(R Z7011 u104 104),(R u52 (R u36 Z1834 36) 52),(R u52 (R u36 Z1834 36) 52)⟩,Z2900⟩,⟨⟨(R u74 (R Z506 u66 66) 74),Z4124,(R u74 (R Z506 u66 66) 74),(R u74 (R Z506 u66 66) 74)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R Z6032 u71 71),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R Z2194 u44 44),Z7387,(R Z2194 u44 44),(R Z2194 u44 44)⟩,(R u121 Z3150 121)⟩,⟨⟨Z687,Z4448,Z687,Z687⟩,⟨(R u85 Z1482 85),(R Z6497 u99 99),(R u85 Z1482 85),(R u85 Z1482 85)⟩,⟨Z2401,(R Z7710 u104 104),Z2401,Z2401⟩,Z3280⟩,⟨⟨Z807,(R Z4751 u8 8),Z807,Z807⟩,⟨(R u91 Z1585 91),Z6773,(R u91 Z1585 91),(R u91 Z1585 91)⟩,(R u52 Z2651 52),Z3540⟩⟩,⟨⟨⟨(R (R Z193 u66 66) u100 100),Z3858,(R (R Z193 u66 66) u100 100),(R (R Z193 u66 66) u100 100)⟩,⟨Z1135,Z5215,Z1135,Z1135⟩,⟨(R u101 Z1901 101),(R (R Z7119 u71 71) u99 99),(R u101 Z1901 101),(R u101 Z1901 101)⟩,(R u121 Z2941 121)⟩,⟨⟨(R u91 Z558 91),Z4204,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u74 Z1352 74),Z6082,(R u74 Z1352 74),(R u74 Z1352 74)⟩,⟨(R u108 Z2272 108),(R (R Z7453 u99 99) u104 104),(R u108 Z2272 108),(R u108 Z2272 108)⟩,Z3188⟩,⟨⟨Z711,Z4524,Z711,Z711⟩,⟨Z1513,Z6552,Z1513,Z1513⟩,⟨Z2437,Z7767,Z2437,Z2437⟩,Z3305⟩,⟨⟨Z823,(R Z4797 u8 8),Z823,Z823⟩,⟨Z1626,Z6842,Z1626,Z1626⟩,(R u101 Z2732 101),Z3591⟩⟩,⟨⟨⟨(R Z297 u69 69),Z3886,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R u85 Z1187 85),(R Z5689 u56 56),(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨(R u37 Z1971 37),(R (R Z7150 u71 71) u104 104),(R u37 Z1971 37),(R u37 Z1971 37)⟩,(R u121 Z2976 121)⟩,⟨⟨(R u74 Z605 74),Z4280,(R u74 Z605 74),(R u74 Z605 74)⟩,⟨(R u91 Z1391 91),(R (R Z6140 u71 71) u104 104),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u101 Z2317 101),(R Z7635 u104 104),(R u101 Z2317 101),(R u101 Z2317 101)⟩,Z3207⟩,⟨⟨Z738,Z4620,Z738,Z738⟩,⟨Z1533,(R Z6594 u99 99),Z1533,Z1533⟩,⟨(R u108 Z2467 108),(R Z7803 u104 104),(R u108 Z2467 108),(R u108 Z2467 108)⟩,Z3352⟩,⟨⟨Z936,(R Z4874 u8 8),Z936,Z936⟩,⟨Z1651,(R (R Z6893 u71 71) u104 104),Z1651,Z1651⟩,(R (R Z2779 u38 38) u56 56),Z3635⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3747,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1032,Z5066,Z1032,Z1032⟩,⟨(R (R Z1762 u66 66) u100 100),Z6986,(R (R Z1762 u66 66) u100 100),(R (R Z1762 u66 66) u100 100)⟩,Z2837⟩,⟨⟨(R u74 (R u65 Z434 65) 74),(R Z4044 u8 8),(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,⟨Z1240,Z5966,Z1240,Z1240⟩,⟨(R u74 Z2152 74),(R (R Z7362 u99 99) u104 104),(R u74 Z2152 74),(R u74 Z2152 74)⟩,(R Z3100 u116 116)⟩,⟨⟨(R Z668 u69 69),Z4376,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u91 Z1429 91),Z6338,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2375,Z7694,Z2375,Z2375⟩,Z3260⟩,⟨⟨Z781,Z4700,Z781,Z781⟩,⟨(R u27 Z1554 27),Z6702,(R u27 Z1554 27),(R u27 Z1554 27)⟩,(R u82 Z2587 82),Z3443⟩⟩,⟨⟨⟨(R (R Z139 u71 71) u99 99),Z3816,(R (R Z139 u71 71) u99 99),(R (R Z139 u71 71) u99 99)⟩,⟨(R u85 Z1123 85),Z5165,(R u85 Z1123 85),(R u85 Z1123 85)⟩,⟨(R u37 Z1881 37),Z7026,(R u37 Z1881 37),(R u37 Z1881 37)⟩,(R (R Z2911 u104 104) u116 116)⟩,⟨⟨(R u74 (R Z511 u66 66) 74),Z4144,(R u74 (R Z511 u66 66) 74),(R u74 (R Z511 u66 66) 74)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z6058,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R Z2222 u99 99),(R Z7426 u104 104),(R Z2222 u99 99),(R Z2222 u99 99)⟩,Z3166⟩,⟨⟨Z699,Z4464,Z699,Z699⟩,⟨(R u85 Z1493 85),(R Z6503 u104 104),(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨Z2415,(R Z7736 u99 99),Z2415,Z2415⟩,Z3291⟩,⟨⟨Z811,(R Z4769 u8 8),Z811,Z811⟩,⟨(R u91 Z1592 91),Z6782,(R u91 Z1592 91),(R u91 Z1592 91)⟩,(R u52 (R u36 Z2661 36) 52),Z3551⟩⟩,⟨⟨⟨Z247,Z3863,Z247,Z247⟩,⟨(R u82 Z1139 82),(R Z5323 u56 56),(R u82 Z1139 82),(R u82 Z1139 82)⟩,⟨(R u101 Z1938 101),(R Z7131 u71 71),(R u101 Z1938 101),(R u101 Z1938 101)⟩,Z2946⟩,⟨⟨(R (R Z587 u10 10) u44 44),Z4224,(R (R Z587 u10 10) u44 44),(R (R Z587 u10 10) u44 44)⟩,⟨(R u27 Z1377 27),Z6094,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2276,(R Z7462 u104 104),Z2276,Z2276⟩,Z3195⟩,⟨⟨(R u74 Z715 74),(R Z4539 u56 56),(R u74 Z715 74),(R u74 Z715 74)⟩,⟨Z1519,Z6566,Z1519,Z1519⟩,⟨Z2444,(R (R Z7774 u99 99) u104 104),Z2444,Z2444⟩,Z3309⟩,⟨⟨Z827,(R Z4806 u8 8),Z827,Z827⟩,⟨Z1630,(R Z6850 u99 99),Z1630,Z1630⟩,(R u101 Z2740 101),Z3596⟩⟩,⟨⟨⟨(R Z322 u8 8),(R Z3984 u8 8),(R Z322 u8 8),(R Z322 u8 8)⟩,⟨Z1203,(R Z5748 u56 56),Z1203,Z1203⟩,⟨(R (R (R Z2009 u71 71) u99 99) u104 104),(R Z7298 u99 99),(R (R (R Z2009 u71 71) u99 99) u104 104),(R (R (R Z2009 u71 71) u99 99) u104 104)⟩,(R u121 Z2980 121)⟩,⟨⟨(R u108 Z609 108),(R Z4300 u56 56),(R u108 Z609 108),(R u108 Z609 108)⟩,⟨(R u27 Z1396 27),(R Z6160 u71 71),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2332,Z7647,Z2332,Z2332⟩,Z3211⟩,⟨⟨Z751,Z4640,Z751,Z751⟩,⟨Z1538,(R Z6608 u104 104),Z1538,Z1538⟩,⟨(R u108 Z2474 108),(R Z7809 u104 104),(R u108 Z2474 108),(R u108 Z2474 108)⟩,Z3375⟩,⟨⟨(R u91 Z967 91),(R (R Z4890 u8 8) u56 56),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1655,(R Z6923 u99 99),Z1655,Z1655⟩,Z2795,Z3661⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3754,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u85 (R (R Z1091 u69 69) u81 81) 85),Z5072,(R u85 (R (R Z1091 u69 69) u81 81) 85),(R u85 (R (R Z1091 u69 69) u81 81) 85)⟩,⟨(R u36 Z1819 36),Z6998,(R u36 Z1819 36),(R u36 Z1819 36)⟩,Z2842⟩,⟨⟨(R u65 Z447 65),Z4080,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1244,Z5990,Z1244,Z1244⟩,⟨(R u108 (R u74 Z2158 74) 108),(R Z7368 u99 99),(R u108 (R u74 Z2158 74) 108),(R u108 (R u74 Z2158 74) 108)⟩,(R u57 Z3117 57)⟩,⟨⟨Z673,Z4400,Z673,Z673⟩,⟨(R Z1468 u21 21),Z6454,(R Z1468 u21 21),(R Z1468 u21 21)⟩,⟨Z2379,(R Z7699 u99 99),Z2379,Z2379⟩,Z3265⟩,⟨⟨Z789,(R Z4713 u56 56),Z789,Z789⟩,⟨(R u27 Z1564 27),(R (R Z6739 u71 71) u99 99),(R u27 Z1564 27),(R u27 Z1564 27)⟩,(R u52 Z2600 52),Z3460⟩⟩,⟨⟨⟨Z172,Z3823,Z172,Z172⟩,⟨(R u85 (R u82 Z1127 82) 85),Z5177,(R u85 (R u82 Z1127 82) 85),(R u85 (R u82 Z1127 82) 85)⟩,⟨(R u101 Z1890 101),(R Z7071 u71 71),(R u101 Z1890 101),(R u101 Z1890 101)⟩,(R u121 Z2931 121)⟩,⟨⟨(R u91 Z541 91),Z4168,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R Z1330 u10 10),(R Z6066 u99 99),(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨(R u108 Z2256 108),(R Z7436 u104 104),(R u108 Z2256 108),(R u108 Z2256 108)⟩,Z3175⟩,⟨⟨(R u74 Z703 74),Z4484,(R u74 Z703 74),(R u74 Z703 74)⟩,⟨Z1502,(R Z6533 u99 99),Z1502,Z1502⟩,⟨Z2427,(R Z7742 u104 104),Z2427,Z2427⟩,Z3296⟩,⟨⟨Z815,(R Z4776 u8 8),Z815,Z815⟩,⟨Z1606,Z6819,Z1606,Z1606⟩,(R (R u52 Z2669 52) u56 56),Z3569⟩⟩,⟨⟨⟨(R Z272 u38 38),Z3874,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z1154,(R Z5413 u56 56),Z1154,Z1154⟩,⟨(R Z1957 u104 104),(R (R Z7139 u71 71) u99 99),(R Z1957 u104 104),(R Z1957 u104 104)⟩,(R u57 Z2951 57)⟩,⟨⟨(R (R Z591 u10 10) u44 44),(R Z4239 u56 56),(R (R Z591 u10 10) u44 44),(R (R Z591 u10 10) u44 44)⟩,⟨(R u91 Z1381 91),(R Z6126 u71 71),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u37 Z2285 37),(R Z7467 u104 104),(R u37 Z2285 37),(R u37 Z2285 37)⟩,Z3199⟩,⟨⟨Z724,Z4552,Z724,Z724⟩,⟨Z1525,(R (R Z6572 u99 99) u104 104),Z1525,Z1525⟩,⟨Z2451,(R Z7785 u99 99),Z2451,Z2451⟩,Z3314⟩,⟨⟨(R u82 Z922 82),(R (R Z4822 u8 8) u56 56),(R u82 Z922 82),(R u82 Z922 82)⟩,⟨Z1635,(R Z6855 u99 99),Z1635,Z1635⟩,Z2753,Z3613⟩⟩,⟨⟨⟨Z390,(R Z4000 u8 8),Z390,Z390⟩,⟨(R (R Z1225 u8 8) u56 56),(R Z5833 u56 56),(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,⟨(R u121 Z2093 121),(R Z7334 u99 99),(R u121 Z2093 121),(R u121 Z2093 121)⟩,(R u57 (R u27 Z3003 27) 57)⟩,⟨⟨Z621,Z4320,Z621,Z621⟩,⟨(R u27 Z1400 27),(R Z6258 u99 99),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2342,(R Z7655 u99 99),Z2342,Z2342⟩,Z3233⟩,⟨⟨Z760,(R Z4657 u56 56),Z760,Z760⟩,⟨Z1542,(R Z6618 u104 104),Z1542,Z1542⟩,⟨(R u121 Z2516 121),(R Z7816 u104 104),(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3382⟩,⟨⟨(R u91 Z982 91),(R (R Z4899 u8 8) u56 56),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u37 (R u1 Z1666 1) 37),Z6934,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,Z2802,Z3670⟩⟩⟩,⟨⟨⟨⟨Z88,Z3760,Z88,Z88⟩,⟨Z1095,Z5085,Z1095,Z1095⟩,⟨(R u36 Z1825 36),(R Z7006 u99 99),(R u36 Z1825 36),(R u36 Z1825 36)⟩,Z2858⟩,⟨⟨(R u74 Z497 74),Z4104,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨Z1248,(R Z5998 u104 104),Z1248,Z1248⟩,⟨(R u74 Z2163 74),(R Z7374 u104 104),(R u74 Z2163 74),(R u74 Z2163 74)⟩,(R u121 Z3137 121)⟩,⟨⟨Z680,Z4424,Z680,Z680⟩,⟨(R u85 Z1475 85),(R Z6459 u99 99),(R u85 Z1475 85),(R u85 Z1475 85)⟩,⟨Z2388,(R Z7704 u99 99),Z2388,Z2388⟩,Z3271⟩,⟨⟨(R Z801 u8 8),Z4724,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨(R u27 Z1571 27),Z6768,(R u27 Z1571 27),(R u27 Z1571 27)⟩,(R (R Z2645 u99 99) u116 116),Z3472⟩⟩,⟨⟨⟨(R Z188 u66 66),Z3835,(R Z188 u66 66),(R Z188 u66 66)⟩,⟨(R u85 Z1131 85),Z5184,(R u85 Z1131 85),(R u85 Z1131 85)⟩,⟨(R u101 Z1895 101),(R Z7108 u71 71),(R u101 Z1895 101),(R u101 Z1895 101)⟩,(R u121 Z2935 121)⟩,⟨⟨(R u91 Z550 91),Z4184,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u74 Z1345 74),(R Z6071 u104 104),(R u74 Z1345 74),(R u74 Z1345 74)⟩,⟨(R u108 Z2265 108),(R Z7445 u104 104),(R u108 Z2265 108),(R u108 Z2265 108)⟩,Z3182⟩,⟨⟨Z707,Z4504,Z707,Z707⟩,⟨Z1509,(R Z6538 u104 104),Z1509,Z1509⟩,⟨Z2432,(R Z7747 u104 104),Z2432,Z2432⟩,Z3301⟩,⟨⟨Z819,(R Z4782 u8 8),Z819,Z819⟩,⟨Z1618,(R Z6830 u99 99),Z1618,Z1618⟩,(R u37 Z2708 37),Z3575⟩⟩,⟨⟨⟨Z293,Z3880,Z293,Z293⟩,⟨(R Z1170 u21 21),(R Z5504 u56 56),(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨(R u37 Z1961 37),(R (R Z7144 u71 71) u99 99),(R u37 Z1961 37),(R u37 Z1961 37)⟩,(R u57 Z2956 57)⟩,⟨⟨Z596,Z4252,Z596,Z596⟩,⟨(R u91 Z1387 91),(R (R Z6135 u71 71) u99 99),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u101 Z2310 101),Z7480,(R u101 Z2310 101),(R u101 Z2310 101)⟩,Z3203⟩,⟨⟨Z729,Z4604,Z729,Z729⟩,⟨Z1529,(R Z6582 u99 99),Z1529,Z1529⟩,⟨(R Z2461 u44 44),(R Z7790 u99 99),(R Z2461 u44 44),(R Z2461 u44 44)⟩,Z3326⟩,⟨⟨(R u82 (R (R Z932 u66 66) u81 81) 82),(R Z4852 u8 8),(R u82 (R (R Z932 u66 66) u81 81) 82),(R u82 (R (R Z932 u66 66) u81 81) 82)⟩,⟨Z1646,(R Z6861 u104 104),Z1646,Z1646⟩,(R (R Z2774 u38 38) u56 56),Z3618⟩⟩,⟨⟨⟨(R (R Z401 u71 71) u104 104),(R Z4020 u8 8),(R (R Z401 u71 71) u104 104),(R (R Z401 u71 71) u104 104)⟩,⟨Z1232,(R Z5857 u56 56),Z1232,Z1232⟩,⟨Z2122,(R Z7345 u104 104),Z2122,Z2122⟩,(R u121 (R u91 Z3029 91) 121)⟩,⟨⟨Z642,Z4344,Z642,Z642⟩,⟨(R u91 Z1421 91),Z6304,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R Z2351 u38 38),(R Z7661 u104 104),(R Z2351 u38 38),(R Z2351 u38 38)⟩,Z3240⟩,⟨⟨(R Z772 u71 71),Z4668,(R Z772 u71 71),(R Z772 u71 71)⟩,⟨Z1546,(R Z6623 u104 104),Z1546,Z1546⟩,(R u52 Z2552 52),Z3388⟩,⟨⟨(R u52 Z1007 52),Z4919,(R u52 Z1007 52),(R u52 Z1007 52)⟩,⟨(R u101 (R u65 Z1692 65) 101),(R Z6938 u104 104),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,Z2806,Z3696⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29579 ok29579)
