import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1_H3_R1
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
private def s18308 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 109961632350236) (lf 57349) (lf 57349)) (node (lf 1482805) (lf 140750776959046) (lf 1482805) (lf 1482805)) (lf 1794259) (lf 9482770506747171569856)) (node (node (lf 112161729912964) (lf 9297915703657241051164) (lf 112161729912964) (lf 112161729912964)) (lf 139100906021037) (lf 68727060930667) (lf 3293509)) (node (node (lf 12550660243) (lf 76974940848136) (lf 12550660243) (lf 12550660243)) (lf 55531042054213) (lf 141303419347121) (lf 11274838056)) (node (node (lf 7315365933) (lf 1212436) (lf 7315365933) (lf 7315365933)) (lf 909391) (lf 141304224768237) (lf 954870335466537012))) (node (node (node (lf 1409359877) (lf 131952670539816) (lf 1409359877) (lf 1409359877)) (lf 1564839) (lf 1576329145255313438) (lf 3178765)) (node (node (lf 1220755) (lf 9298113868637915480104) (lf 1220755) (lf 1220755)) (lf 9298023808193998979228) (lf 132507057823917) (lf 3342673)) (node (node (lf 1302559) (lf 96766150443016) (lf 1302559) (lf 1302559)) (lf 8486430125394151096454) (lf 8121131109) (lf 16913031292)) (node (node (lf 129754184654988) (lf 129754184122416) (lf 129754184654988) (lf 129754184654988)) (lf 132505178579145) (lf 141304358985919) (lf 1144021520621748288))) (node (node (node (lf 1006706695) (lf 138550545711156) (lf 1006706695) (lf 1006706695)) (lf 16711622837) (lf 6778806341) (lf 3195173)) (node (node (lf 7822230220957885309074) (lf 9371972904725949218860) (lf 7822230220957885309074) (lf 7822230220957885309074)) (lf 12819226783) (lf 110620845065368920025317422) (lf 3195245)) (node (node (lf 6912548903) (lf 1146892) (lf 6912548903) (lf 6912548903)) (lf 13490495625) (lf 16443547829) (lf 878297595318222876)) (node (node (lf 131404458745999) (lf 129756331606096) (lf 131404458745999) (lf 131404458745999)) (lf 5704818709) (lf 70927023743041) (lf 1008923977362178134))) (node (node (node (lf 9740205152082650513412) (lf 125359358771296) (lf 9740205152082650513412) (lf 9740205152082650513412)) (lf 68723839311931) (lf 130857387704486) (lf 3408183)) (node (node (lf 1261021641035644936) (lf 9372026958916594040896) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 141300197728433) (lf 62129856946257) (lf 3424633)) (node (node (lf 101716705222793) (lf 7305577264003856629774) (lf 101716705222793) (lf 101716705222793)) (lf 1925339) (lf 16980599019) (lf 878304193461829676)) (node (node (lf 11216124835161333678124) (lf 130853695766576) (lf 11216124835161333678124) (lf 11216124835161333678124)) (lf 15101255833) (lf 141304358969585) (lf 1117024662070427760)))) (node (node (node (node (lf 1106053) (lf 131951865233436) (lf 1106053) (lf 1106053)) (node (lf 103366442524820) (lf 140751448047696) (lf 103366442524820) (lf 103366442524820)) (lf 8389402653) (lf 3195139)) (node (node (lf 1216014782356905990) (lf 8855464061865049227292) (lf 1216014782356905990) (lf 1216014782356905990)) (lf 106115557073053) (lf 68727060930605) (lf 3227975)) (node (node (lf 119859250970780) (lf 8781289765007005958152) (lf 119859250970780) (lf 119859250970780)) (lf 11953940565910645915652) (lf 1085498367919390896) (lf 13087703092)) (node (node (lf 7315267629) (lf 96766955749396) (lf 7315267629) (lf 7315267629)) (lf 16040730831) (lf 141304224719037) (lf 1116999922052169780))) (node (node (node (lf 106501) (lf 105564659515436) (lf 106501) (lf 106501)) (lf 4362543157) (lf 8657838161) (lf 3293453)) (node (node (lf 46730922074131) (lf 7379508371979579588652) (lf 46730922074131) (lf 46730922074131)) (lf 8523358271) (lf 9298240007368016167116) (lf 3244381)) (node (node (lf 12819095695) (lf 108860778528776) (lf 12819095695) (lf 12819095695)) (lf 44535120453701) (lf 8389566549) (lf 878297595049787416)) (node (node (lf 1433647) (lf 1540156) (lf 1433647) (lf 1433647)) (lf 1008921229322191048) (lf 140754603163838) (lf 1026930679290298440))) (node (node (node (lf 10134560903) (lf 109964048269376) (lf 10134560903) (lf 10134560903)) (lf 12416524441) (lf 134706081079493) (lf 3375401)) (node (node (lf 2080579607) (lf 9298276000423524368428) (lf 2080579607) (lf 2080579607)) (lf 1581121) (lf 140203907735727) (lf 3342701)) (node (node (lf 11342766215) (lf 7674638245168773726220) (lf 11342766215) (lf 11342766215)) (lf 876623) (lf 206716776947828) (lf 878296495940796446)) (node (node (lf 1071961176731410574) (lf 2097280) (lf 1071961176731410574) (lf 1071961176731410574)) (lf 16443416725) (lf 70926889590849) (lf 1026943873429831776))) (node (node (node (lf 900803497552822404) (lf 138553766936676) (lf 900803497552822404) (lf 900803497552822404)) (lf 35738221977645) (lf 1925227) (lf 3178813)) (node (node (lf 84122774184073) (lf 8412724220483030745172) (lf 84122774184073) (lf 84122774184073)) (lf 1153027620231151792) (lf 70926084186193) (lf 3539321)) (node (node (lf 101166882300040) (lf 1163278) (lf 101166882300040) (lf 101166882300040)) (lf 14027432077) (lf 17114816731) (lf 1026927928967725100)) (node (node (lf 132503030849709) (lf 114361826410556) (lf 132503030849709) (lf 132503030849709)) (lf 15101239497) (lf 141304358904001) (lf 1144050657881211000)))) (node (node (node (node (lf 1204359) (lf 92369580261406) (lf 1204359) (lf 1204359)) (lf 134153036538004) (lf 191323345518620) (lf 3326211)) (node (node (lf 95668115988614) (lf 8264916056523206393896) (lf 95668115988614) (lf 95668115988614)) (lf 139100905971885) (lf 13429788193594314407980) (lf 3260747)) (node (node (lf 1946329101) (lf 103363220307976) (lf 1946329101) (lf 1946329101)) (lf 8412670170696942895236) (lf 2056437) (lf 14228676692)) (node (node (lf 7315365933) (lf 114359142055956) (lf 7315365933) (lf 7315365933)) (lf 16040714383) (lf 1153060609606975676) (lf 1080971125435793466))) (node (node (node (lf 565253) (lf 131952938975276) (lf 565253) (lf 565253)) (lf 4362543129) (lf 7181492323) (lf 3244303)) (node (node (lf 46732801187861) (lf 9297996777246626889772) (lf 46732801187861) (lf 46732801187861)) (lf 8523341871) (lf 9298226494919463764140) (lf 3162463)) (node (node (lf 3557138473) (lf 140746616209416) (lf 3557138473) (lf 3557138473)) (lf 114912455614661) (lf 16980582645) (lf 954870333587488792)) (node (node (lf 4228243471) (lf 1605700) (lf 4228243471) (lf 4228243471)) (lf 1080987069898653896) (lf 70927023841401) (lf 1135017070347386952))) (node (node (node (lf 11208351879) (lf 138551351017536) (lf 11208351879) (lf 11208351879)) (lf 1531963) (lf 134155788370116) (lf 3244331)) (node (node (lf 10268893319) (lf 7896071253637961613364) (lf 10268893319) (lf 10268893319)) (lf 11806492703664705601592) (lf 9372026984762366017742) (lf 3309935)) (node (node (lf 15503581351) (lf 107761535320076) (lf 15503581351) (lf 15503581351)) (lf 1679555) (lf 16712114361) (lf 900827139132686376)) (node (node (lf 26941189365801) (lf 8707709976285125509168) (lf 26941189365801) (lf 26941189365801)) (lf 14430134471) (lf 70926621089889) (lf 1144037463741677664))) (node (node (node (lf 900812294652502148) (lf 138555109113976) (lf 900812294652502148) (lf 900812294652502148)) (lf 68723839311901) (lf 909419) (lf 3375425)) (node (node (lf 12416393365) (lf 9298194966416557129828) (lf 12416393365) (lf 12416393365)) (lf 581699) (lf 13577380161132323012656) (lf 3416479)) (node (node (lf 401453) (lf 108861181181966) (lf 401453) (lf 401453)) (lf 1695823) (lf 9372081034554964132026) (lf 954870335063883822)) (node (node (lf 132503030833321) (lf 108864805060676) (lf 132503030833321) (lf 132503030833321)) (lf 14295834777) (lf 141304224751809) (lf 94568200896536)))) (node (node (node (node (lf 1597587) (lf 102265856147496) (lf 1597587) (lf 1597587)) (lf 1396149973103722518) (lf 6510272543) (lf 3178761)) (node (node (lf 927837191354310790) (lf 7084387486198430908456) (lf 927837191354310790) (lf 927837191354310790)) (lf 9298023808194401697964) (lf 139104127639781) (lf 3211601)) (node (node (lf 12684861589) (lf 1114120) (lf 12684861589) (lf 12684861589)) (lf 98530627489893313900199942) (lf 2056403) (lf 15436636262)) (node (node (lf 130304812916909) (lf 107763951239216) (lf 130304812916909) (lf 130304812916909)) (lf 1513271052884099144) (lf 2089087) (lf 1008913531800387648))) (node (node (node (lf 10000375941) (lf 102266661453876) (lf 10000375941) (lf 10000375941)) (lf 8120639513) (lf 15772475619) (lf 3375385)) (node (node (lf 117110136316053) (lf 8412724198492798189612) (lf 117110136316053) (lf 117110136316053)) (lf 17114341567) (lf 62129856897071) (lf 3408231)) (node (node (lf 1315079681447624708) (lf 96766418878476) (lf 1315079681447624708) (lf 1315079681447624708)) (lf 114912455614601) (lf 16980549861) (lf 1116999920173121560)) (node (node (lf 105015240155279) (lf 1622086) (lf 105015240155279) (lf 105015240155279)) (lf 14430134419) (lf 70927023808625) (lf 1026937276360065108))) (node (node (node (lf 1122313) (lf 139651399532616) (lf 1122313) (lf 1122313)) (lf 137451705696443) (lf 1612349146651181094) (lf 3309873)) (node (node (lf 10671546503) (lf 9298185936127558189114) (lf 10671546503) (lf 10671546503)) (lf 106115691421873) (lf 9372026984762097385646) (lf 3539315)) (node (node (lf 3288670217) (lf 129751768203276) (lf 3288670217) (lf 3288670217)) (lf 1794255) (lf 8523849851) (lf 1080971124227833896)) (node (node (lf 35737416605737) (lf 8707755012281399296048) (lf 35737416605737) (lf 35737416605737)) (lf 14430150857) (lf 141304359002361) (lf 1135032463510175844))) (node (node (node (lf 147337511141389) (lf 6346436651858344083484) (lf 147337511141389) (lf 147337511141389)) (lf 106115557187741) (lf 16040943843) (lf 3178821)) (node (node (lf 12550660253) (lf 9298276037806919712880) (lf 12550660253) (lf 12550660253)) (lf 1630403) (lf 141303419363537) (lf 3473791)) (node (node (lf 499757) (lf 96766955749396) (lf 499757) (lf 499757)) (lf 5436465167) (lf 8658067517) (lf 1080971124630487086)) (node (node (lf 1080961229026328744) (lf 140750642741316) (lf 1080961229026328744) (lf 1080961229026328744)) (lf 16711753881) (lf 141303956250849) (lf 92369446043676))))) (node (node (node (node (node (lf 548869) (lf 116558702215196) (lf 548869) (lf 548869)) (node (lf 4094074901) (lf 9445795924111591833670) (lf 4094074901) (lf 4094074901)) (lf 2056411) (lf 9482770504547611443392)) (node (node (lf 112161730035853) (lf 7822230220953321111580) (lf 112161730035853) (lf 112161730035853)) (lf 106115557138605) (lf 68726792478821) (lf 3342661)) (node (node (lf 14698373279) (lf 7231754255613330292744) (lf 14698373279) (lf 14698373279)) (lf 11953940565910847266882) (lf 132507057660081) (lf 13087604776)) (node (node (lf 7315234829) (lf 129752305074196) (lf 7315234829) (lf 7315234829)) (lf 647183) (lf 141304224768189) (lf 1008913530995081268))) (node (node (node (lf 73733) (lf 136350717116456) (lf 73733) (lf 73733)) (lf 1564823) (lf 1843297) (lf 3195149)) (node (node (lf 1728659) (lf 9298167911833444024360) (lf 1728659) (lf 1728659)) (lf 4362592315) (lf 139104396091565) (lf 3359063)) (node (node (lf 2080563215) (lf 103363220307976) (lf 2080563215) (lf 2080563215)) (lf 8486466154191170060422) (lf 8121131093) (lf 17047249022)) (node (node (lf 1062952877965025420) (lf 130853695766576) (lf 1062952877965025420) (lf 1062952877965025420)) (lf 132506252353741) (lf 141304358887615) (lf 954873085252239432))) (node (node (node (lf 4764803079) (lf 139650057355316) (lf 4764803079) (lf 4764803079)) (lf 12953526441) (lf 64328745918533) (lf 3227941)) (node (node (lf 7822230218758660702340) (lf 9150666019036560490540) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 17114325167) (lf 110621361578709332567638062) (lf 3244397)) (node (node (lf 6912598055) (lf 129751768203276) (lf 6912598055) (lf 6912598055)) (lf 14027399305) (lf 16443416757) (lf 963877533110681628)) (node (node (lf 855780697969049742) (lf 130855843250256) (lf 855780697969049742) (lf 855780697969049742)) (lf 14295916741) (lf 70927023611969) (lf 1026938375871692886))) (node (node (node (lf 110512261111941) (lf 136354475212896) (lf 110512261111941) (lf 110512261111941)) (lf 33539064504365) (lf 127008761233574) (lf 3522871)) (node (node (lf 1261038683667218452) (lf 9298276011418640646208) (lf 1261038683667218452) (lf 1261038683667218452)) (lf 141300197695665) (lf 62129856946225) (lf 3449251)) (node (node (lf 101166882300070) (lf 81373390077966) (lf 101166882300070) (lf 101166882300070)) (lf 1053962173398220994) (lf 16980599003) (lf 954870334929666092)) (node (node (lf 11216124835161333661736) (lf 140749300564016) (lf 11216124835161333661736) (lf 11216124835161333661736)) (lf 16711868617) (lf 141304358969569) (lf 1135039060579942512)))) (node (node (node (node (lf 1204357) (lf 136349911810076) (lf 1204357) (lf 1204357)) (node (lf 134153036562613) (lf 130857722298476) (lf 134153036562613) (lf 134153036562613)) (lf 8389304349) (lf 3227907)) (node (node (lf 1216014783430647814) (lf 9298185919634883772444) (lf 1216014783430647814) (lf 1216014783430647814)) (lf 139101174472877) (lf 68726792429613) (lf 3162443)) (node (node (lf 119859250954386) (lf 81372987424776) (lf 119859250954386) (lf 119859250954386)) (lf 8412670172896167502018) (lf 1153054011731607728) (lf 13087752250)) (node (node (lf 59927477755949) (lf 107762072190996) (lf 59927477755949) (lf 59927477755949)) (lf 14027448463) (lf 141304224653501) (lf 1135014320561684532))) (node (node (node (lf 4630618117) (lf 109962706092076) (lf 4630618117) (lf 4630618117)) (lf 3825639449) (lf 17248821457) (lf 3326221)) (node (node (lf 29139004497941) (lf 8264952087519248678956) (lf 29139004497941) (lf 29139004497941)) (lf 4228341791) (lf 9298240007368016167084) (lf 3277149)) (node (node (lf 104464276177038) (lf 114358336749576) (lf 104464276177038) (lf 104464276177038)) (lf 40136939708425) (lf 8389566517) (lf 878300893584719896)) (node (node (lf 3288719375) (lf 129754989428796) (lf 3288719375) (lf 3288719375)) (lf 1080978823360118984) (lf 140754603065534) (lf 1035937878545055816))) (node (node (node (lf 11208302727) (lf 123158187999296) (lf 11208302727) (lf 11208302727)) (lf 16711622825) (lf 1099008066820260036) (lf 3457321)) (node (node (lf 5838675991) (lf 9372080991117006307372) (lf 5838675991) (lf 5838675991)) (lf 70922862567473) (lf 140203773485231) (lf 3162479)) (node (node (lf 15503532199) (lf 96766418878476) (lf 15503532199) (lf 15503532199)) (lf 876611) (lf 1693423836756607032) (lf 1008913529518686238)) (node (node (lf 8781505959783715618958) (lf 130857722298476) (lf 8781505959783715618958) (lf 8781505959783715618958)) (lf 1098995421161226388) (lf 70926889525345) (lf 1035951072684589152))) (node (node (node (lf 900812293645844612) (lf 136355548954736) (lf 900812293645844612) (lf 900812293645844612)) (lf 35738221977629) (lf 7449976939) (lf 3309885)) (node (node (lf 10268893333) (lf 8855464092651374805076) (lf 10268893333) (lf 10268893333)) (lf 1153027620231119024) (lf 70926084186161) (lf 3187075)) (node (node (lf 163834346455084) (lf 96766553096206) (lf 163834346455084) (lf 163834346455084)) (lf 15906480325) (lf 17114816699) (lf 1080971124496269356)) (node (node (lf 106114751783081) (lf 129754989428796) (lf 106114751783081) (lf 106114751783081)) (lf 16711950549) (lf 141304358772929) (lf 1144052856904466556)))) (node (node (node (node (lf 1335431) (lf 94569274638376) (lf 1335431) (lf 1335431)) (lf 516153) (lf 191323345420316) (lf 3514795)) (node (node (lf 113260302033030) (lf 8855211866882985787432) (lf 113260302033030) (lf 113260302033030)) (lf 139100905971869) (lf 13429788191944845590572) (lf 3293515)) (node (node (lf 4093878293) (lf 107761266884616) (lf 4093878293) (lf 4093878293)) (lf 8412670172895966150788) (lf 2007267) (lf 14362894422)) (node (node (lf 7315234829) (lf 129752305074196) (lf 7315234829) (lf 7315234829)) (lf 1712209) (lf 1153060609606910140) (lf 900827140743299136))) (node (node (node (lf 9463472261) (lf 136350985551916) (lf 9463472261) (lf 9463472261)) (lf 8120705081) (lf 15504023779) (lf 3293455)) (node (node (lf 99516071190675) (lf 8265006130714777223212) (lf 99516071190675) (lf 99516071190675)) (lf 12953575611) (lf 9298240007367613317292) (lf 3211615)) (node (node (lf 6778363945) (lf 78074720927756) (lf 6778363945) (lf 6778363945)) (lf 13490512069) (lf 16712114405) (lf 1008913529116033048)) (node (node (lf 7449468943) (lf 129755526299716) (lf 7449468943) (lf 7449468943)) (lf 5839167571) (lf 70927023841393) (lf 1144024269602144328))) (node (node (node (lf 13355835527) (lf 139650862661696) (lf 13355835527) (lf 13355835527)) (lf 1414197357364871227) (lf 1099008066820260036) (lf 3309867)) (node (node (lf 14429659287) (lf 9298023803242437673012) (lf 14429659287) (lf 14429659287)) (lf 11806492703664705601584) (lf 9372026984762366017710) (lf 3457393)) (node (node (lf 8486285992611741450374) (lf 108861046964236) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 1794253) (lf 17249018041) (lf 954870334661230632)) (node (node (lf 35737416622121) (lf 107763951239216) (lf 35737416622121) (lf 35737416622121)) (lf 14430036119) (lf 70926621089857) (lf 1035953271707844708))) (node (node (node (lf 1155085) (lf 139654620758136) (lf 1155085) (lf 1155085)) (lf 68723570810925) (lf 16040960235) (lf 3440961)) (node (node (lf 12416393353) (lf 9298240002412830916708) (lf 12416393353) (lf 12416393353)) (lf 680003) (lf 141303419363565) (lf 3359103)) (node (node (lf 4094042157) (lf 129751902421006) (lf 4094042157) (lf 4094042157)) (lf 5436465223) (lf 2072701) (lf 1008913530592428078)) (node (node (lf 132504104607917) (lf 114362363281476) (lf 132504104607917) (lf 132504104607917)) (lf 16711950537) (lf 141304224686305) (lf 105563317338136)))) (node (node (node (node (lf 1597603) (lf 105564391079976) (lf 1597603) (lf 1597603)) (lf 1564857) (lf 8523620383) (lf 3211529)) (node (node (lf 1543675923) (lf 8265006128515753967656) (lf 1543675923) (lf 1543675923)) (lf 9298023808194401697948) (lf 130307900350637) (lf 3244369)) (node (node (lf 12684861581) (lf 129751499767816) (lf 12684861581) (lf 12684861581)) (lf 98531217785703672605851654) (lf 137455329886418) (lf 16107044931)) (node (node (lf 130304007577741) (lf 108863462883376) (lf 130304007577741) (lf 130304007577741)) (lf 1513271053890756686) (lf 8658083951) (lf 1026927930309902400))) (node (node (node (lf 13221601413) (lf 105565196386356) (lf 13221601413) (lf 13221601413)) (lf 12953526453) (lf 15504007331) (lf 3490073)) (node (node (lf 117110136348821) (lf 9298167914032467279916) (lf 117110136348821) (lf 117110136348821)) (lf 12819325103) (lf 69826572574767) (lf 3424615)) (node (node (lf 1315106069726691332) (lf 103363488743436) (lf 1315106069726691332) (lf 1315106069726691332)) (lf 13490512009) (lf 16980549845) (lf 1135014318682636312)) (node (node (lf 131404458762415) (lf 130855172161606) (lf 131404458762415) (lf 131404458762415)) (lf 8043744303020015894674) (lf 70927023808609) (lf 1080980471888609364))) (node (node (node (lf 40134926082057) (lf 123159530176596) (lf 40134926082057) (lf 40134926082057)) (lf 1548349) (lf 131407143526599) (lf 3375413)) (node (node (lf 14429708439) (lf 9298185939426093072448) (lf 14429708439) (lf 14429708439)) (lf 141300197744829) (lf 9372022478413690945710) (lf 3252619)) (node (node (lf 3825541129) (lf 130851279847436) (lf 3825541129) (lf 3825541129)) (lf 1925327) (lf 8389615675) (lf 1135014319756378152)) (node (node (lf 62126769446957) (lf 114361021104176) (lf 62126769446957) (lf 62126769446957)) (lf 14430150809) (lf 141304359002353) (lf 1144039662764933220))) (node (node (node (lf 1206988891270258692) (lf 6641584557038233780252) (lf 1206988891270258692) (lf 1206988891270258692)) (lf 139101174472891) (lf 16846282987) (lf 3195205)) (node (node (lf 14698143901) (lf 9372063014101892137072) (lf 14698143901) (lf 14698143901)) (lf 1728707) (lf 141303419363505) (lf 13087473688)) (node (node (lf 368653) (lf 103364025614356) (lf 368653) (lf 368653)) (lf 647239) (lf 8389566573) (lf 878304193998700596)) (node (node (lf 1080969475564880044) (lf 114362497499206) (lf 1080969475564880044) (lf 1080969475564880044)) (lf 1008923978503880856) (lf 141303956250817) (lf 94568469331996))))) (node (node (node (node (node (lf 548871) (lf 123155772080156) (lf 548871) (lf 548871)) (node (lf 11363716799950966136852) (lf 129756331606096) (lf 11363716799950966136852) (lf 11363716799950966136852)) (lf 8389402709) (lf 9482761497348356702400)) (node (node (lf 918828892453707908) (lf 8412670146501176623132) (lf 918828892453707908) (lf 918828892453707908)) (lf 106115557138589) (lf 68727060930661) (lf 3162439)) (node (node (lf 102265185861778) (lf 76974940848136) (lf 102265185861778) (lf 102265185861778)) (lf 11953868501719538221060) (lf 141303419117745) (lf 13087637548)) (node (node (lf 4094042157) (lf 130851816718356) (lf 4094042157) (lf 4094042157)) (lf 7449731087) (lf 139105067180221) (lf 1026927929504596020))) (node (node (node (lf 4630585349) (lf 138549740404776) (lf 4630585349) (lf 4630585349)) (lf 1368215) (lf 794705) (lf 3244301)) (node (node (lf 1220629) (lf 6862999537914772619308) (lf 1220629) (lf 1220629)) (lf 4362592303) (lf 139104127590605) (lf 3178845)) (node (node (lf 4228112399) (lf 107761266884616) (lf 4228112399) (lf 4228112399)) (lf 8486466157489704943750) (lf 8121131061) (lf 878287699444989976)) (node (node (lf 129754989961356) (lf 107764756545596) (lf 129754989961356) (lf 129754989961356)) (lf 132506252353737) (lf 140754603163886) (lf 963880284506996808))) (node (node (node (lf 4764852231) (lf 105565599039546) (lf 4764852231) (lf 4764852231)) (lf 12953526425) (lf 7315693637) (lf 3309861)) (node (node (lf 7822230220957683957892) (lf 9298239971626505338924) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 17114325151) (lf 140203907735783) (lf 3260781)) (node (node (lf 11342766243) (lf 130851279847436) (lf 11342766243) (lf 11342766243)) (lf 936859236700815496) (lf 9298276040562678857908) (lf 1008913529384468508)) (node (node (lf 1071961176731410598) (lf 1933420) (lf 1071961176731410598) (lf 1071961176731410598)) (lf 16443416773) (lf 70926889590897) (lf 1080981571400237142))) (node (node (node (lf 110512261243017) (lf 138553498501216) (lf 110512261243017) (lf 110512261243017)) (lf 68723570860085) (lf 130857387475110) (lf 3359035)) (node (node (lf 10330428896601853558792) (lf 9372062987713613070400) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 869299194305118384) (lf 70926084202577) (lf 3473785)) (node (node (lf 96768366002312) (lf 107761669537806) (lf 96768366002312) (lf 96768366002312)) (lf 14027432133) (lf 16980598971) (lf 963877534184423468)) (node (node (lf 97318524526761) (lf 107764756545596) (lf 97318524526761) (lf 97318524526761)) (lf 14430052505) (lf 141304358969537) (lf 1144046259834699888)))) (node (node (node (node (lf 1335429) (lf 138548935098396) (lf 1335429) (lf 1335429)) (node (lf 1098981675520925844) (lf 140753461313646) (lf 1098981675520925844) (lf 1098981675520925844)) (lf 191323345518676) (lf 3252619)) (node (node (lf 9961593105864873598982) (lf 7084360459103108497438) (lf 9961593105864873598982) (lf 9961593105864873598982)) (lf 139101174472861) (lf 13429788193594314408036) (lf 3195211)) (node (node (lf 119859250970770) (lf 81372987424776) (lf 119859250970770) (lf 119859250970770)) (lf 7822338331541218279556) (lf 1007715) (lf 13087801408)) (node (node (lf 59926672416781) (lf 108861583835156) (lf 59926672416781) (lf 59926672416781)) (lf 16040714439) (lf 139104664527037) (lf 1144021519816441908))) (node (node (node (lf 172037) (lf 116559775957036) (lf 172037) (lf 172037)) (lf 8120639541) (lf 17181712592) (lf 3162383)) (node (node (lf 46731190542357) (lf 9297969755648862617644) (lf 46731190542357) (lf 46731190542357)) (lf 8523341883) (lf 8855504637150434525356) (lf 3293533)) (node (node (lf 15235080355) (lf 129751499767816) (lf 15235080355) (lf 15235080355)) (lf 44535120453641) (lf 7852564565) (lf 878307490654584856)) (node (node (lf 7449485359) (lf 108864805060676) (lf 7449485359) (lf 7449485359)) (lf 1080987069898670284) (lf 140204511707326) (lf 1080973874818842696))) (node (node (node (lf 13355786375) (lf 131954281152576) (lf 13355786375) (lf 13355786375)) (lf 16711622809) (lf 134156258156770) (lf 3162411)) (node (node (lf 5838725143) (lf 7084387492795500675124) (lf 5838725143) (lf 5838725143)) (lf 11806208975238779568176) (lf 140203773452463) (lf 3211631)) (node (node (lf 11745419427) (lf 8707655913298387664908) (lf 11745419427) (lf 11745419427)) (lf 181426532761666) (lf 206716307144760) (lf 1026927928028200990)) (node (node (lf 1071961176664227982) (lf 140753327095916) (lf 1071961176664227982) (lf 1071961176664227982)) (lf 1761367) (lf 70926889525313) (lf 1080987068958376032))) (node (node (node (lf 7379454317793297612932) (lf 138554572243056) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 68723839311925) (lf 8255283307) (lf 3326269)) (node (node (lf 10268893321) (lf 9298185950421209350228) (lf 10268893321) (lf 10268893321)) (lf 1153027620096901296) (lf 62129722499121) (lf 3219847)) (node (node (lf 163834346553388) (lf 103363622961166) (lf 163834346553388) (lf 163834346553388)) (lf 13758931085) (lf 16846250171) (lf 1116999921515298860)) (node (node (lf 132503030849705) (lf 130854501072956) (lf 132503030849705) (lf 132503030849705)) (lf 15101239449) (lf 141304224751857) (lf 85772107743256)))) (node (node (node (node (lf 1597575) (lf 95668786282536) (lf 1597575) (lf 1597575)) (lf 466967) (lf 1567320846488993820) (lf 3547567)) (node (node (lf 113261375774854) (lf 7084360464600666636328) (lf 113261375774854) (lf 113261375774854)) (lf 139100905906333) (lf 13429788193594314358828) (lf 3342667)) (node (node (lf 4093878285) (lf 108860778528776) (lf 4093878285) (lf 4093878285)) (lf 1630279) (lf 2007251) (lf 15033983072)) (node (node (lf 59927477723149) (lf 130851816718356) (lf 59927477723149) (lf 59927477723149)) (lf 12396716473473078771784) (lf 1139548161054703804) (lf 954870336271843392))) (node (node (node (lf 10000343173) (lf 138550008840236) (lf 10000343173) (lf 10000343173)) (lf 3825541145) (lf 15772459235) (lf 3326223)) (node (node (lf 99516339658901) (lf 9298023798844391161900) (lf 99516339658901) (lf 99516339658901)) (lf 12953575599) (lf 1957999) (lf 3318163)) (node (node (lf 6778429481) (lf 81373255860236) (lf 6778429481) (lf 6778429481)) (lf 110514274869385) (lf 16712114389) (lf 1026927927625547800)) (node (node (lf 97318524477583) (lf 130855037943876) (lf 97318524477583) (lf 97318524477583)) (lf 14430150867) (lf 70927023841377) (lf 963886881576763476))) (node (node (node (lf 13355901063) (lf 136352864600136) (lf 13355901063) (lf 13355901063)) (lf 12819341499) (lf 134156258156740) (lf 3326251)) (node (node (lf 10671546515) (lf 9371810779537410097204) (lf 10671546515) (lf 10671546515)) (lf 11806492703664705568816) (lf 8855513644349823500462) (lf 3482023)) (node (node (lf 1384489) (lf 114358605185036) (lf 1384489) (lf 1384489)) (lf 1925325) (lf 140754200461496) (lf 1008913530189774888)) (node (node (lf 62125695688745) (lf 8707746005082144538672) (lf 62125695688745) (lf 62125695688745)) (lf 118211594469526) (lf 70926620958785) (lf 1080989267981631588))) (node (node (node (lf 147336437276676) (lf 139654889193596) (lf 147336437276676) (lf 147336437276676)) (lf 95509714830349899516968988) (lf 15906726115) (lf 3522881)) (node (node (lf 828746454143238280) (lf 9298276031209849946212) (lf 828746454143238280) (lf 828746454143238280)) (lf 811075) (lf 132507192107217) (lf 3383707)) (node (node (lf 3288702989) (lf 130851414065166) (lf 3288702989) (lf 3288702989)) (lf 663631) (lf 8389615725) (lf 1026927929101942830)) (node (node (lf 132504104607913) (lf 129755526299716) (lf 132504104607913) (lf 132504104607913)) (lf 15101141145) (lf 141304224686273) (lf 138548666662936)))) (node (node (node (node (lf 873787397950718084) (lf 123156577386536) (lf 873787397950718084) (lf 873787397950718084)) (lf 1515687) (lf 8523538463) (lf 3227913)) (node (node (lf 1234031379352813587) (lf 9298023796645367906344) (lf 1234031379352813587) (lf 1234031379352813587)) (lf 9298023808194401632412) (lf 139104127639725) (lf 3260753)) (node (node (lf 103914386137229) (lf 130851011411976) (lf 103914386137229) (lf 103914386137229)) (lf 8486466157489772093634) (lf 2007157) (lf 16107724912)) (node (node (lf 130304812884109) (lf 114361021104176) (lf 130304812884109) (lf 130304812884109)) (lf 1513271053890756680) (lf 14093889002893577404478) (lf 1116999922857476160))) (node (node (node (lf 13221666949) (lf 109963242962996) (lf 13221666949) (lf 13221666949)) (lf 12416622761) (lf 8634112179769926238370) (lf 3522841)) (node (node (lf 6641530511650192507012) (lf 9371954890327439704108) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 12819325087) (lf 61030076833839) (lf 3539303)) (node (node (lf 1315106070263595012) (lf 107761535320076) (lf 1315106070263595012) (lf 1315106070263595012)) (lf 14027399365) (lf 16980549813) (lf 1144021517937393688)) (node (node (lf 131403519221903) (lf 140750776959046) (lf 131403519221903) (lf 131403519221903)) (lf 1744981) (lf 70927023808577) (lf 1135023667417153620))) (node (node (node (lf 9740061028098481635332) (lf 138552693194836) (lf 9740061028098481635332) (lf 9740061028098481635332)) (lf 35738222026805) (lf 131407143297191) (lf 3391797)) (node (node (lf 14429642887) (lf 9150666030031676768320) (lf 14429642887) (lf 14429642887)) (lf 141300197744817) (lf 1974385) (lf 3375481)) (node (node (lf 10920724719606218145800) (lf 140746884644876) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 1794243) (lf 8523833403) (lf 878297596391964716)) (node (node (lf 62126769446953) (lf 8707800048277673082928) (lf 62126769446953) (lf 62126769446953)) (lf 15101255881) (lf 141304359002337) (lf 1080990367493259366))) (node (node (node (lf 94568470126724) (lf 7822176177757792567324) (lf 94568470126724) (lf 94568470126724)) (lf 103916399665325) (lf 1126030764565946594) (lf 3227973)) (node (node (lf 14698127507) (lf 9372081028500401651824) (lf 14698127507) (lf 14698127507)) (lf 1859779) (lf 132507191877809) (lf 13087506460)) (node (node (lf 892973) (lf 107762072190996) (lf 892973) (lf 892973)) (lf 7449731143) (lf 8389500989) (lf 878307492533633076)) (node (node (lf 1080969475564880040) (lf 129755660517446) (lf 1080969475564880040) (lf 1080969475564880040)) (lf 1117010369560772760) (lf 141303419248833) (lf 98966515908636))))) (node (node (node (node (node (lf 1161964988953313284) (lf 125354795368476) (lf 1161964988953313284) (lf 1161964988953313284)) (node (lf 103916265447573) (lf 130855843250256) (lf 103916265447573) (lf 103916265447573)) (lf 6510256157) (lf 3162371)) (node (node (lf 1171471) (lf 8412724189696705167388) (lf 1171471) (lf 1171471)) (lf 139101174472885) (lf 62129722662957) (lf 3211591)) (node (node (lf 119857371906194) (lf 78074452492296) (lf 119857371906194) (lf 119857371906194)) (lf 11953940559313576148996) (lf 1153054011731837104) (lf 13087653934)) (node (node (lf 3288702989) (lf 140747421515796) (lf 3288702989) (lf 3288702989)) (lf 14027448519) (lf 141304224719085) (lf 1080971125033140276))) (node (node (node (lf 1409392645) (lf 139649252048936) (lf 1409392645) (lf 1409392645)) (lf 104465954029718) (lf 1056865) (lf 3260685)) (node (node (lf 29138736029715) (lf 7084360466799689891884) (lf 29138736029715) (lf 29138736029715)) (lf 4362592287) (lf 139104127590573) (lf 3195229)) (node (node (lf 10671546511) (lf 8781532959386884407304) (lf 10671546511) (lf 10671546511)) (lf 1646665) (lf 8389566565) (lf 878296495538143256)) (node (node (lf 1062952877965025420) (lf 108864268189756) (lf 1062952877965025420) (lf 1062952877965025420)) (lf 8855446076609906966728) (lf 1153061709118554302) (lf 1008916280780783688))) (node (node (node (lf 9597689991) (lf 138550948364346) (lf 9597689991) (lf 9597689991)) (lf 16711688377) (lf 130307497681093) (lf 3326245)) (node (node (lf 7822230220957885309060) (lf 9372026947921477763116) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 9371810785588751483038) (lf 132507192058031) (lf 3309933)) (node (node (lf 11745435815) (lf 140746884644876) (lf 11745435815) (lf 11745435815)) (lf 647235) (lf 2039929) (lf 1116999920441557020)) (node (node (lf 1071953480082833550) (lf 1949806) (lf 1071953480082833550) (lf 1071953480082833550)) (lf 14295802005) (lf 70926889590881) (lf 1135024766928781398))) (node (node (node (lf 756688309476966532) (lf 139653010145376) (lf 756688309476966532) (lf 756688309476966532)) (lf 68723570860077) (lf 1071983720075411622) (lf 3522875)) (node (node (lf 1261038683667202056) (lf 9372081002112122585152) (lf 1261038683667202056) (lf 1261038683667202056)) (lf 1153027620231151800) (lf 62129856716849) (lf 3506553)) (node (node (lf 101166412513416) (lf 108861181181966) (lf 101166412513416) (lf 101166412513416)) (lf 15906513101) (lf 17114816747) (lf 1008913530458210348)) (node (node (lf 106114751783085) (lf 108864268189756) (lf 106114751783085) (lf 106114751783085)) (lf 16711868569) (lf 141304358904033) (lf 1135043458626453624)))) (node (node (node (node (lf 1597573) (lf 139648446742556) (lf 1597573) (lf 1597573)) (lf 134152768102548) (lf 191321466372124) (lf 3318163)) (node (node (lf 96217938911367) (lf 7379472340983537303592) (lf 96217938911367) (lf 96217938911367)) (lf 103915996946589) (lf 13429734148749317144620) (lf 3244363)) (node (node (lf 1286173) (lf 96766150443016) (lf 1286173) (lf 1286173)) (lf 8412634141899923931268) (lf 1666398940121808978) (lf 13423370312)) (node (node (lf 4094009357) (lf 9445624759837960749076) (lf 4094009357) (lf 4094009357)) (lf 13893165199) (lf 1153060609606975724) (lf 878307492936286266))) (node (node (node (lf 4630683653) (lf 123156845821996) (lf 4630683653) (lf 4630683653)) (lf 4362543145) (lf 6913040483) (lf 3211535)) (node (node (lf 46732801155093) (lf 7084387488397454164012) (lf 46732801155093) (lf 46732801155093)) (lf 4228243487) (lf 9298240007368015970476) (lf 3342685)) (node (node (lf 15167963299) (lf 130851011411976) (lf 15167963299) (lf 15167963299)) (lf 44535120437257) (lf 7852564533) (lf 900827138058944536)) (node (node (lf 61026184060943) (lf 114362363281476) (lf 61026184060943) (lf 61026184060943)) (lf 1080987069898670280) (lf 2105473) (lf 1117002671837872200))) (node (node (node (lf 10134610055) (lf 136352327729216) (lf 10134610055) (lf 10134610055)) (lf 9150449853405299277976) (lf 129757741859012) (lf 3195179)) (node (node (lf 10671562903) (lf 9297996781644673400884) (lf 10671562903) (lf 10671562903)) (lf 96718788228421268288241712) (lf 140203773255855) (lf 3285391)) (node (node (lf 15503515811) (lf 103363488743436) (lf 15503515811) (lf 15503515811)) (lf 1695949) (lf 206716776947768) (lf 1080971123556745246)) (node (node (lf 1450033) (lf 103365904662576) (lf 1450033) (lf 1450033)) (lf 1540278906820018198) (lf 70926889394241) (lf 1135030264486920288))) (node (node (node (lf 900812294652502150) (lf 139654083887216) (lf 900812294652502150) (lf 900812294652502150)) (lf 68723839311917) (lf 893035) (lf 3350935)) (node (node (lf 10268876937) (lf 9298185957018279116896) (lf 10268876937) (lf 10268876937)) (lf 565315) (lf 70926083956785) (lf 3375485)) (node (node (lf 1417261) (lf 107761669537806) (lf 1417261) (lf 1417261)) (lf 15906480269) (lf 16846119099) (lf 878300895061114926)) (node (node (lf 132504104607919) (lf 140750105870396) (lf 132504104607919) (lf 132504104607919)) (lf 16711852233) (lf 141304224751841) (lf 92369177608216)))) (node (node (node (node (lf 1335443) (lf 98967321215016) (lf 1335443) (lf 1335443)) (lf 516119) (lf 8523620439) (lf 3383707)) (node (node (lf 113261375897743) (lf 8264952085320225423400) (lf 113261375897743) (lf 113261375897743)) (lf 7084401006900703232156) (lf 132507057873069) (lf 3178833)) (node (node (lf 10537312397) (lf 114358336749576) (lf 10537312397) (lf 10537312397)) (lf 56630687899719) (lf 2056419) (lf 15302418532)) (node (node (lf 103915728511117) (lf 140747421515796) (lf 103915728511117) (lf 103915728511117)) (lf 1513262256791076936) (lf 1153060609204256956) (lf 963877535526600768))) (node (node (node (lf 13221568645) (lf 139649520484396) (lf 13221568645) (lf 13221568645)) (lf 8120639529) (lf 15369789603) (lf 3391763)) (node (node (lf 99516071190661) (lf 9371900847131911159852) (lf 99516071190661) (lf 99516071190661)) (lf 12953575583) (lf 69826572574823) (lf 3359079)) (node (node (lf 6778429485) (lf 81373255860236) (lf 6778429485) (lf 6778429485)) (lf 14027399367) (lf 16712114357) (lf 1080971123154092056)) (node (node (lf 131403519221927) (lf 140750642741316) (lf 131403519221927) (lf 131403519221927)) (lf 14698602707) (lf 70927023841345) (lf 1008922877850550356))) (node (node (node (lf 13356032135) (lf 138551887888456) (lf 13356032135) (lf 13356032135)) (lf 16845873339) (lf 1892455) (lf 3178801)) (node (node (lf 14429642899) (lf 9298023806540972556346) (lf 14429642899) (lf 14429642899)) (lf 11806492703664571351088) (lf 9372026984762365821102) (lf 3391859)) (node (node (lf 2751782921) (lf 8707800028486463782924) (lf 2751782921) (lf 2751782921)) (lf 1695939) (lf 2056315) (lf 1026927928699289640)) (node (node (lf 62126769446959) (lf 108863462883376) (lf 62126769446959) (lf 62126769446959)) (lf 15101255893) (lf 70926084087873) (lf 1117018065000661092))) (node (node (node (lf 147337511018500) (lf 9371720692151699734552) (lf 147337511018500) (lf 147337511018500)) (lf 106115557187765) (lf 16846266603) (lf 3547567)) (node (node (lf 10671595667) (lf 9372081021903331885156) (lf 10671595667) (lf 10671595667)) (lf 1614019) (lf 132507192107185) (lf 3441023)) (node (node (lf 7315267629) (lf 140747018862606) (lf 7315267629) (lf 7315267629)) (lf 7449747535) (lf 8658067565) (lf 1035935128356700206)) (node (node (lf 8855301943827497320616) (lf 130855037943876) (lf 8855301943827497320616) (lf 8855301943827497320616)) (lf 16711950489) (lf 141304224555201) (lf 139648178307096)))) (node (node (node (node (lf 872488965) (lf 125355600674856) (lf 872488965) (lf 872488965)) (lf 1515671) (lf 1576312651909808158) (lf 3326217)) (node (node (lf 10134659219) (lf 8265096200508301541416) (lf 10134659219) (lf 10134659219)) (lf 9298010295745849426076) (lf 139104396091621) (lf 3293521)) (node (node (lf 103364630315148) (lf 140746616209416) (lf 103364630315148) (lf 103364630315148)) (lf 7896134315035445444742) (lf 8389599349) (lf 16644595832)) (node (node (lf 129754989985965) (lf 1441840) (lf 129754989985965) (lf 129754989985965)) (lf 123709085556937) (lf 141304358985967) (lf 1135014321366990912))) (node (node (node (lf 882786900221427845) (lf 123157382692916) (lf 882786900221427845) (lf 882786900221427845)) (lf 12416622745) (lf 1876069) (lf 3178789)) (node (node (lf 7822122132367603810436) (lf 9298185928430976794668) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 17114325179) (lf 69826438291503) (lf 3178861)) (node (node (lf 3154452519) (lf 114358605185036) (lf 3154452519) (lf 3154452519)) (lf 114912455598217) (lf 16443547861) (lf 756690503801831452)) (node (node (lf 131403384938639) (lf 1704016) (lf 131403384938639) (lf 131403384938639)) (lf 5704933445) (lf 70927023743073) (lf 1144030866671910996))) (node (node (node (lf 9740205143286557491204) (lf 139652204838996) (lf 9740205143286557491204) (lf 9740205143286557491204)) (lf 35738222026797) (lf 130857387704518) (lf 3359031)) (node (node (lf 1253401) (lf 9298239982621621616704) (lf 1253401) (lf 1253401)) (lf 106115557171377) (lf 70926084202605) (lf 3408249)) (node (node (lf 97318121824393) (lf 81373390077966) (lf 97318121824393) (lf 97318121824393)) (lf 1925315) (lf 17114833147) (lf 878300894926897196)) (node (node (lf 11216124826914795126824) (lf 129754184122416) (lf 11216124826914795126824) (lf 11216124826914795126824)) (lf 16711950551) (lf 141304359002305) (lf 1135033563021803622))) (node (node (node (lf 112160656171140) (lf 8264898035527627112476) (lf 112160656171140) (lf 112160656171140)) (lf 103916399599773) (lf 1941613) (lf 3260741)) (node (node (lf 14698373277) (lf 9372081032898448162936) (lf 14698373277) (lf 14698373277)) (lf 1613893) (lf 141303419347153) (lf 13087522846)) (node (node (lf 4094009357) (lf 114359142055956) (lf 4094009357) (lf 4094009357)) (lf 5302181903) (lf 114852675792889672658419772) (lf 900827139937992756)) (node (node (lf 1080969475564863656) (lf 130855172161606) (lf 1080969475564863656) (lf 1080969475564863656)) (lf 1117015867118911640) (lf 9482770506747171700928) (lf 105563585773596))))))
set_option maxRecDepth 524288 in
private def p18308 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xcd402680689633183c0b54b17887e2c561998a16962718b404444eb8aee13ac24a44838906104a588c01100d12c3e1868b0d8a7e1132585c34106192c261ed831e960f06ac583862f01152c1e327846f035605aa308c46f0c221a52582c34f00fd2c0e0b586550d2929961b68a64948b010452246b98b5a17fa348c6910d712c060d9816a95ff0444013807a95fb0f041844af38da2130256ec037009a0cd40354a5d803e01d2508c1bd01291bc60c68ab68ddb0e3418f46eb837a0e4404b46db8082022a36cc38f00a6026236bc56b057e0962365c15f02c2089a35ac38f00a6024a358c04714b91836015860c8d270bbc579467787222b72182c2ef06090c26177830886070bbc181430785de0c1a18dc2f106350c6617883188cdf0a8c50846678cee199a31ec6770c79184633786108cdb19bc33646558cde1952323c66f0c8d18d633786348cc31bb433040078dda001a320c6ed0c811a4637886d6813b1bc404e466b8d6a19aa305c6db0c151a2636d86888c131bac30446078dd6181a347c6eb0d951a3637586b08a1f1b64287434d8d220d32345c68f06991986346834c8c6f1a4c1a646098d160d3210cc6610431027631b809c800f182400346118c22001a305c60b000d181e3038006945f0dfc5174afb806e0c3a552c2f7154912ee15884ba864b0be4192431d85f20c721ddc2fb07750c3617b830c86470be4191431f85f20c7a21ec2fd08790c2e17b830a86270bdc189431185ee0c42187c2f7061d2bb61c88aec95f30e2c55c45ed8bda1b4a50bc2f7142d2bde1c6836295eb06d411346d18d6a1b42579c02b032611143064af18092012c113461f8d86123a038c66f0c3d01be037800900e12bbe2be84109567010c5594aed80a206fc04a4aeb8a721652574c127044d198e10c86770cc52b9e17b836506191b3e30d86238dda188a1a3c02f068e0f0420983050d571aac367867e95cb100c12c4ae38ad216a2570c57d09212b4e4c983c113e91936569864c95bf011c01a806695bb168c0e084d695b70da41d646e390a6212c2dd884e8d771b8c35d43b5876a146a36bc6d70a1d2b6601c81170142031256bc40f15ab1a9c34c46c18d821bb434c4ad38dd619e2568c14703892b3e023803300d52b3623d84790a352b2e050810a9593159412c4ac785fa146a562c03300fd2b0e12282e49583109c2084abf94b21afa55ec047012918ae337862a8caf193437586568d4f1bb43534abb8d8a294c2084ab9808e024a55bc01f00ed078e1ce81e3156b196434f4ab3803e01822c1c5830b12146a558caad00ed2abe36386ac955b288c24846598d6a196254bc02b152d02161b78084955705045074aa9804e01ec511848e8d8f1ad43634aa786da021232fc2bf0cbd09f613e820a954b00dc1a08310897715642d984bb0b392a8e05a823f04192a8627c83ac8d2b1a541a64a9f8cf61a6254ec077072e29f6315866f0d41187636d861c8de729f43794a9b857217a417546f58dea1bca54cca9500ed19ee376867a952f01d41828a958c5619bc3414a9381de01a2548c0af0409199637a8664951f276c4eb832913a52a360a584629517088c07a4a89819a0ecc1e74a7994f20812543c5a904460f520e6c2c30992051c0e646d384961b4a542c2c309a92a0e11081629503092c2aa4a7f8daa039253ec6f50db9192e11b864a94f7128c2c946738ce61b8637186e08dcb14e42c846d58c261b9a325c15d0a9a192c36a86e494f3197436f4a778a72127c22585170b1d19d629e85908c2b185433a4a7580ce0d12539c53314de08742aa4a718a6e09042aa46398b2e18e2537c43308c51976378865c8cbf15ac2d446178c2e197c10c46b78dea1ada536c05b121928ce0718219146618e2535c151098e1192369c5310aa919c636a86d28c77150410742cd8ce20b32309c6130c7529a62b5851a8d4705ec0be894c8b2f1bd435141c98abe169a0e3c1c7044207222c9c5970a22164a47dc5390b2a23e628b844c88ab0a9416a8219146619c2227c14f08761182176c44f0a261152174c2ed04360ba246ec8dd11f216dc47d4a678142041a532c03b00fd298e01c807e85bb0b8c16e82268d871b0c33ec6db0cf9285e01d8a1686430be4190416980760db4040416582ca08740b44a6182a2297e219846094bb024c04a806b00d2036c16082491435296e1b4838705f2014c00e807f01ee024a52cc6eb0c99183603b86250c1a19f41834a57882229563138a538d9e1aaa528c2ef088a0c1a329c2ef088a00c4183460f8c1e194a527c47306c5293628183ac949700c41778307027a292634086458d6a1912523c4f508e612b2327c6ed0c9d29160d7808a948718b431f4a27944e193a50fc029143e01da520c03102b20cac51fc04300c128f623881ad02d528ee0358069147309240b146858dd61a1251bc4e3091d28d6237848e8cb7086432d8a338dea197a512c01b001a2892518c64d0dd61882517c045011528b61b384f514570e241d54a1d858a157c50e4a2981160d240b5462d8dd618b2513c6ed0c5d28961b2830e94471b1c35a862894430da40404a1f82761894321c6db0c850ec61c58094875f0ebc1a783b0943b17742d44a1b8296089a50cc3910131285e1b6830e942b0a9c16a44cd899a05442334a1382961182508c22904ba0b3a507c42f08b1) (ReplayFast.packedGroup 6 0x19cc1164bb98a3e2ee2631c2c317692de600f804116f20182630c23d0c75317e15b82e6841b0904106404586fe011262ec5010b1612ba62dc005011531660c1807a98af1c5400e4c55866e0eba549c0351525314e124822698a30a241744c4f80522d92626c11714c5302e616862d1815312e0d581de98930e3c02986b5063e311e09083cd083d311611f82089887002c0854ad595aa104260bc6db027e0104044801f00be03241578c16988306f45e14c3f97520e5261ec0ef00dd004e009844f064130ee026832098470e1c6114c398406210210cc37900820e6410c8060986f011c1d84c3580662882619c053076130c611e8208985f027c07480c2985b06ac0454c2b884a0dd41cd4c2986ea0e62188c03706212ab62be846b1559309e1c8805308b60c825a8c37709c20e6a022c0450c5a1a145a8808a984b0dbc0ce808286730d0c0198387177e0ce2585c03306da2c2a5f1c025065e0c1255ccabd15722f8a611c33707510c6e021831a9843063403b46ab860a1aac2064c1f88560eba5ddc65b15212c861b2833106190ce61b4833907511abe2088b210d5d0c0e33e8302842b162c25540e784562eea070c0e7042a03825b8c3691589015602a8b70983b030460dc5370482082a60ac36d061926ae60a89aa9833281419489fc982f08d4519431380760c4a34ec69d072d305616589a095ef0be457b4c1380a60e3c18f4c11848a0b9a602c32f072d2a2e1bb84e7073127461228a8b05cd22c612f883a86330dfc18c418f831e01ea457c5230a9522b616285aa914f27444a648a5914a22d4456825d1161229645288af04ca229a452c26104da229205cc0b91809303e0158076981b0de40454c0b8d2e0e62604c4f3176d2db60158b6c81af035c00e4c0788b60c92602c543041d27460c3818f13a1035606a801c980711144ac445583a604fc22a4483873200bc2414c018a4a08b254cc02b15320c125ffc37307312ff60118bfb80820182306c2ef0c192fe6310807697ef0e2427c83a697eb11ac1bb860897e713b41cd4bf1831a138c2484bef82222f3c330ca55081d0eee1ba86608147028c1dd4bed808a0c6a5f5c2c103892fa61b4807e97cf0da41d540d981b2033c0344be580d201ac0a38a3897c701a4035814717012f8601984b297bf0e2c1d44bdd8b361082556caad00f50c66022831897b715f4209466d8cda1aba5ecc30517af1aac2074bd594fa0e6a5e9c20701792f46237816c979f009c0888074979b010c18c4483953e0c12184c2ef00560f0408880750c42189431386090cfa294c2418308970f01a403580cf0d952c160198b05157912ce1b78b86895712ac1aa84b29797131c0a884609793016c3254563803a053411345618ac2158c1b14649807a0ccc32442b1856216725e3c329072d2f1614282e69787014c1c78094978315642ce4a918a5208c41368a90977f013418f83e100d11b564e285771391038e29180e30daa152a168c2a905a12ef61b28afa95470a4c5514bbb815e038a5dcc5c90466152c33982d0976f11cc2574bb58abe16a25d9c367074d2ec6014819300ed2aae212839489cb10a427283948d231a4455542bd857a299a5d7c54b0ce60b3a1a6c34d175b294c2064b57896612b42b08b569757045c5324b1396261a5a350c6350d412ea630486968c8f191c364421980e21a8204ec007013a086250fc17b143d2e9e2128396818f11cc27b81bd07222bb406384ac94a329f403b464d806219345284ba58a82082a579caf30c6d29265248306974715cc2584adf81de2b7a524ca4902752e860aa81f8973f11bc0bb848f173b1b1c31b4b9b806211141844b9988de18225cbc04506fe02225cac3d3063d2e4e2378660970b0f1c5c24ab995720b0455e4b9188de05dc0b54b8f88de05aa564c10b1592041a5c6c33b17170e3c02683210d620c7a116c22d0a952e2634686a4857b0af40854b39805e2ce25c3c19b0101111e2018401088e112428d4b8586660c325c1c14f087604ba51bc44508d628da5c0c0f301da089a5bfc3810c112bd60498af501292df65ae807a96f706fc0e0822695eb0b0457a4b798c36188c52e46678cce143a5bbc47102d52dd61c8809295d304a45744b73807a19261b583c70619057630b864902b903ae07880eb044d2dae17c8b6a96e3015c1134ac9857a2b225b7c04100bd2db65ae80749453109c206460b835628a2053c1710272029c3054b6b88e62bda5b4c36f0336020a5b3ca9515f92d960c3807696b72d6c5174b638486058a5b0c0bd0a8602fa508c39114212d7e03b8b5d952a0c1a5adc62f0c4601da5acc47716af11d428d4b55817a02fc2a1820a96a715041084b51863606a422b84d4969f05ec580c47116012d36238866096970bdc1b58362818f29bc26a40c1818e002c0604b498802146a5a3c2bb15912d160c38a410d9e2ada54bc11107822a5a5a1c62d16652d061c88ab8963700dc58d4b3f868201a259ec6cb00cd2cee5188a3c96730f041824b37833605a259ac62100f515ae30286030abe16b215fc2bf0ad616b2599c1ab145d2cc62ec8590965f0e140d986da965b0d3c1ad84ac965728c40b54b29878e0c4a593c47309ee12b2522c38514892c9621f84ac964711dc23a83c3078a146a590c62b00e92c7e18c83050d0a19e258ec53b0b212afe55f816a9637)) (q (ReplayFast.packedGroup 6 0x2b0260dcc1b07fd08560cc82149a0311c46804a3381920abc5194d2b835205aa694cb27165e271a693c69313890e761ce830699df115c67741bb8572135a0dbc1b70375349608c8a669a0300ac6804d2385c207fa690c505183d30f61a18c3c837706ec1134bed945e12e45f64cfb8ca61a043078cfa88730bf421c83629a3f0cdc1d348638b321b8c2de85c310c531fe2228cd718fe04ea59accbf022a2cd268ec4630a2e16a268dc32b14012a5657f8a9515f934665bf86789a2f0e0c304434d87020d3268ac59310d10c8e0268322869b15dc23582ef084e2dfc1a686bf0602343a689c5190b1d344650d890c9a1f11ac26f848c9a1b137c23585770921342e1ac835307553426327816a96df2adc3678b6e96bf10fc5af4d07830600ac03b862106f20bbc5cc4d0588d613842484d0388d613842474d01836633fe5958076971f01dc314860f171d2ab608a8aac89a706ec2d184d299fb0d5c1a883ac99f706a466b4cf987822f6a559c32b1565181e303805e99ef0c9c54b41898312267a67ac4ed138933ce379859c89830ddc2604cd186520cbc4944189831227140158c210c5211146684c9582ea2bce01580770c463252565c23b044d0c961f28324957f188c34c8c289573014c1c783211786054455c4aaf88d62bca260c46b0981125655784948d6306b42388b028393177c0e441898d622afc565818913b51b0e18386c30925027e04f801c940b11ac5bf4189925606245024cf188d60df43044189888a06240ac8ca695971ac45654cd589c211ac2228cd4987f109461f4acb9596267a677c1a909a533b622e83249597271456584ed18512b2e56589c499d72ce44c04ce985220302673c46f02ee124266cc2ef197d2b2e1ba8cd88c0f02a430346ef822e2b2a129c2530ddd2ea62378ba899cb046c03e4abf957e26fa670c46b09c633825ffccd10d0119363268cd6957f2ffc4e28abf133d296652c8b90957f13b455f8033160a2af41a78ccf0101338e15b828905c914be29789a899c300c422281890c3d337e11e828f0411337608e807c81d300d4074809f017d2ffe5ff895899b704640854cc9819e089a5ffc94b1992254c1b984ed17fe336634c82ef17252e360198b8c99af11bc0be816a99ab05f430f4abf83522afa664c33b071e332251bc471146d33460c486c708de334451a4cd383162b8251ac177146933463078645027607540b54beb8652254a55fc18908de2afc5f54ccf8236067a665c0a1022e02fa5f5c4450312123a55cc6b517d62f0a51bc1ad09811ac6358838f0722330417f82ef151e2814503846f15721afc51b4ab996fe281a358c6b1064e332c4aa8ab9199b27ec195892a99970c9c19783291252254c55cc04700662ae2358c32700a60c7c1908ccb12aa1ac40b282ff05da28144ed892b088a056440f4ccb864e0cbc48c8cc980a60c8418f86b11281331e0dc8097056e07ea662ca5500f5330e17c83450e1d321e1a98361095d2f5e0288af492f70454088897a97170f045eb8b3894a303540374a1b990e2ce21ccca510731113e088898081ab2f0c0dc86b5071e011c0b080d500c60c8418f80db143503560b08bc3037206d435a838f05f22bbc0238b8b19620c9422780d499830ca44dc4ca1869e328265fc47116fd32f6049812715e92ffe194839896930ca45ff4a9f88062d221ceca9f073932ee0158b6499730d4c1b084b0996f2f5403a4cb5869e0d6c2584cb38a22145c2284cb181b6089a657c29901f20a82656c1f903f6090c0b340d5808e1b2c03180d499570b7c0ff4ca9871632a264ccc99060d32a61a18c8a994f00c45244aad832a2ab222ac22f08a91ac601986b08c1705c430540e38472038a5dfc33b177d18de1ba863689cb0ddc2724bc584762f1254bc2ef152d2bf60178afc991b0dbc6464c7d86ca31f2617c035185d2fb61bf8bec980f0e346034ca586d2020a5c2c03d1709187e30f830698d70a1c6354c1580763052189c36d062502e611f80b8954714f45514ca38a662a02650c35b095d05b6238816c993f21cc42985c910e9327611d82ea97bb109c5ee4c9b8b52135a5e9c0f117a5326633e8c978d3630ca64ac69918652a1654284d099270be405080130039284e2198a1296cf00ac5b38bce954f00ec5534c91866a2bea5dec33f1779323e1b9832d063528de0c48a36991b06740404c8b86ce140c1d54c89823e1fea643ca9515fd32165c0806c99070ca43294c818d32193c0d58b9098ff190c3284a4d86ce2932619c375174d2b1e17d8ac694b70da4040838b066e014c6198a5b0d6a0eac190814d058207a426381c49487290c09d4c7d870e0cc41d54c7b867a285a5d0c1a9174131e61eb831c98ef13f45154c7585e20dec304447b89aa134c162847b0b5131ce21f830a965300f4594469d881e0dd4529869c8d0700dc19a830c80e319e4341867d0c5a01c434d808b00c207541cc4c7182b205c402080230c16018230dc10d0142047a305c6190c5a186c327860a97eb13f419f836514552bbe0238a1089b30a045a344d389b20d6c269452f884a2fd43528aee899f028408244cb8996133c1b142058a5e0812637c1430972283a457c2370a950b3e11c88ae845b0b3c292822c98db14ac1024c6b8476199629e820a84a719941294c6982fa250a633c55b04a5319616185aa845b) (ReplayFast.packedGroup 6 0x62250fc155143d2aae30e8c968caf195c0ef4a4b884a2fba519c32916d928c60208c2c943700cc646493f944e335a41dc83b108a09944284687878e3052079c0af108100b601680f28c8b04ac08240858072045c042452f8afa30e222ac32f04690e562be886486fb0bc45c94325837a0e4423984f709a905fe0bf8b3484af0c94190416d8142095c66d409f871e0ccc029803d1925026e2a0851a80ef06d4178809b00ee00e404f84b302da245c488891b030215f422a8d0482db01dc04d8bab00ee026c01c84b302da27141968039013e0df41ca857d032234121cacaab13490df627086c70d3e30a204dc1b51232260403b809b0a5e008c19682f106fa05a41ca89b306de020c08d816908e2269410181790c6e0eec322869909ba30a21cac09b065a0bc4518437d865a0df4178816f08e210941dd8b030d0e1a6464784b9072914be0da8919013601dc178832d155626c45328169021e065c297466982f220aa31fc19702d1184608d8c2488ab32fc35f413985c6181204dc07706fa0bc40da897f122e010c010816d08e229940b4810f02de066c0cb89c113d2080c2be8cf11606184435f863f0cd2026c686813908aa09d232ac573082901de49f89bf00ee0e660bd894080ef2504196802306fa01dc1cc86290c42183c3428c8f09722dda128c32d13e505b64f98a4b143600e404f89e902f211c41be82f10142045c53183530d2a042c32a825102d9286e50d832b05e212d44bf8b39146619e2525c9f312aa00c417884b502f628cc5fc4a1b836a245a322c6450c1e04e45d08b769327028466d494586d2313249fc1b5123122e62bb8d0e9157065c08d8ca48d030c9c624418f8052063a0dac681036a011c45541b5808e06d40dc88a9806e0d0445448ab812200dc0948341170d22a65c080688d83064c4a8468180c626c2329c75f026a1da209ec8ab112204d445c40f3840604f2074c199195503563608d02813f065c66e406380620354031809f15de03a40aa8a0b088a194c340864501db05f409d40d581aa011c07640e995be0352031c0630ca6336433c406381aa2b7c031803102aa035404f82ef15de22a431f8679060a0ef407486cb0372045c58240e9985e03a4100811d027205e44f540ed864e2a4a06ac0630066011c57780ed01e60c9c03580d50c9a24fc503464d865227fa079c0f30c9a03cc076806300662bbc1a7808102de065c4ca84451496080c4f640f381da027c5778a0a81db018c019804701da0c9c03580f3127f30d40f28c3681e7018c019804701da0c9c03580d502aa027c60c80f303522512079c0ed00c600cc0238327143601aa076c06301da30d461b81e506862b3a076c0ed155603cc326ccfb157903ce235844500c600cc018834f010205bc0cb86c30afa27a2076c0ed036a018c01981b9008e2e040798067043e0794040834f197903ce5c08b3c81db018c04f8b05021e27044c98031084a0f045ec406395de018c4ad80ed186e06a4326893f01e60c9c0378155128b00c40be8c7e81e72be4067838b01e6251249fc09f00c62562326c0ed186e06a404f80630c9903b6031895500c603b406a8a51013e2bd2076c93f064e01bc07980ed00c629441c789448c9b19344ac493f80c624fc04f806315eb2564555c03119a925160238af4813f2514023809f157a024c0dc8adf024e1b2a04fc94505fe011c56f815f155606e404f4aab928a2f1c56f4a1b9556024204fc03502c207940f6809e928b25141938a1b0716322a50dc945165a2af40da81b916be2e0450d4b5f97c2018c5284b2d928a2f84031838f14a32fac4aa494580c62f8449a8aef00c62f844a282ef146311c468c8b3894370cec52841f9988a01ba031ca310d2627146548b5f02f607e40dc81b503522dbc51882ff008e2bbc660816100c607b40f28a1b19d6027e1ab8b2d194214e42288437013e089a675cae9012533060fc81a914622bbc56f8a1b943634043284bd58332330250dca1b17a907e60bd8bc715be011c04881f9155705840af8ae883f328c402380951a2207e44df84dd06e22aac34c867b19d534465188d27033200ac4bd807b0c4a340633e8cea998314046914bd596ee26125e3c15f02c2011c574809096df05ec0238a93130228c450d4b5f9462349a579c281021528c61938a310716322c0238a93138a2a664c0817b088a2a52518c32715e606d40dc8a3115312bce5e18a99998226fa518cb8114a109e65188cd683ff0434083827904fe07fa519ccbf138511f6289847c93232f5403b48a9997e282a404c8090ffe17044074235846a22a454c817b143600ac03b86250cfa0c1c21f8af313220d9c5198d110686340463b8994953308d454b8962915308d43498a971325223e447813511510d6e1b98bc6846b00ac0bd8d27046a2d7c5b7850306ce00d454c83bd01de30f41a1816119162a4c415835b00220664254866501852dbe57989be846b05ec0158b5f12d2349c0bd80a5046a2464519c50306ce00ac5b78ab70c421894316861d146634a40cc8d311372347e1c38d1e9a6310ac4d48d2f139134a61b38d28846b05ec01580770c461a6411a8c33125508d60bd8969014a00ac03b86250c3a18843168b6f17f60e0c11a4a3380562fec1bf8235846a010436d8089027e28ca5abc199095616345ab4d2f805604546628d2d8af2))) (q (q (ReplayFast.packedGroup 6 0xbf422842d98ae22b1a143c1f515060baa141c5b1104d02e636e80b884170ad40f782ea817308dc2a640b7857216a2059c20b04ee0a1405c80b3016e0a0a05cc0b9047e18ea084c2b90bca0baa05cc0b9021202dc1058285016609dc141c23f099e264c6688ae906b20d742b1410984160a1414182870ff608fc07a81091006082c142828705b60adc16c86450916122420588688c8b200c11f80f504160a141418885154a20b4143864485b3082c142827705b206d40058cd085b7200c11f80f504160a141418885154a0424416828710fa221c0e782db0c8b191449e42db891612242bb82db08172944475840b11110b6e16d8946910f08fc1058803105a03d41428283110a24e4142827705b2002c08246a382ee1a8a084c82d0212082c1418285047e03d44a18885806601f2416c20b05060a14143817b0ff720d43fd840b10590b6616c86cb0095220619586929007082c142828707ea200a43ec285050e200a434c8e91109101e20388690812101443e44079142228c203888090d3227c43f485b86ba0072322c85d10d20c0442b420f82ea1a8a084c23f04160a1c13b82850506083c3228cb9196a12ac085810900220adc09581b505d6025427981c48c8b082c11f80f5050e0a0c13b8cb91325083e1058283050a3094443820f016e334a107c20b050608fc1438cb904ee083c4c980f4841f221c110823f15e201ac0778221047e2bc442d81b504160a0c1428287095607bc27b888704ee083c19d851308be054c00b864490b7082c1438283050a08fc05c885a8ac701442b1485b89560884528880285570aac129480390b6200a669c44f0ff2201c09987fa8ac708842b14c1786a20d7c25845638ac60252443c0b904160a0c142823f050e12ac11081f514a2221c4014a518bfa0baa445c17b14a1221e1058287050612ac0fa8221047e0bac2fe885a910b222c4428405110d075638e870703aa1c0a5d9c80d101e16c4405420b988a082a5bac4251339082e1058b75056e334a476c36f095123a64748407081223b2474c8e9081623ba5bcc4251765216e087885b16f1227e44f840b11452dd611f8c1705c9070e0e18b750389336e02b838d19d9311605a8c4499ab14141d64cd3899e311265ec0771229305e62280b50166082c11f8c171596133c0858cd319a1300e6018950966b27ac59a89e884a332c465e825113e1334e1ac8bd699a30adc3224ccd893e112a60bc2b7099d2a9655280f4841708fc1598c170415330620584090f6d32f6658892490b7102c204885a982f144412c480396f22014202880296f3203442e840710c90246028809082930f9419083d4828b05240a24a97804a0e0c5bc8a9700ea189430e86210c5a305a640c4c90389314e2bb8ac096bb00945ae8ab6943b11cc57681bd064a29bc04b84d7143a12a25ecc38b14992ece1bc8c8117e52e061c8804715da01a40358b2d01a2314a18cc3790cf219f431686850d362e5c18c8419072d05160a2801c96db14842a545678ace1692554cd2b09ad29e627f8d1e94b70f045f74a4f884e2fba50cc4f51765072e0a381ca91f30e4452746f9867a0eaa379c28d0b250176011805c886f144447c412f886e04ba350c445138919c63798c0089e3167427886710df1191e1c18041160d03b6076864714690d6e5cb86a106b5284e1b5868291fb00e452d48d5867e28b206ac0d516a123462358193155123361b38b6c8aff0e0c184404b80de01ac0258b808ab7070450c42538ab6094c2bf488d847a199216bc14717b10b4e11e822684270b5c10982d284e72354468841d1119099e1398267119923861c583a68a4b149453c8c00919f097c1378269119d237646f88dd11fa23821edc17d13d50c8e0268335006e2c6c03583db14260c8a51fc02302b228fa491c159124530de1b28c3691bf166446f4b6d87122db2658ccd1199932ae0b88a3c99530da463b42bd81420af25bbc36f16ed08562808214960f05dc5834bf78ace0d8a589c42b17ed2c2619d8a9289830de40208b1318090d3e27084c086233244188834f16112ff60ac8bfc818f284402980c695430e245504ca1875e128450b4c97950a070a649c4d1150a2b8a63fc3d7182530e61a18c3897e311ac5f84c3989fe10ac5d943c7877a0c2a01ec03d078d30de19f83a8985f131c5304b3f806e2cfa605c5770afa27ba588c00b162119861e081110cc22bfa0c7c115031d302626482c30b4d2fae59681c491ff23f446e88e391fa23fa46fc8e311ba23f446f48e38b7217042d988e291ff173447f48fd8ba616f447e48df8b7216c446f48fd8b9223f25ecc2c119610f1e19e83c6823b047461243c7878e2b9a0b6c40302d92f1e1ed8b1a9743044c67c443188620eea303c0210c0d11362708c2a886b00dc57d830d0a7e10d42264b8f831a06ac5c741e18cb2078252fc00900ae297c1874b9389420eaa5c3c46b09c6334a5bbc19d0b1630225b7c33707552db627a83ac94af139c1bb839a8877007c03d414f829e10ec23146b194ae01e2348c1710d6110be217869081a3033c068809296bf16c44284b3d90c6219a23ac47508792cd627489ee965b02541608092889f113c4a04b0587160eb2001c00317252c0e029838f064128de22b8a3695f32a2c57ac6990c9e28f2031c06304692bbe0208c0a95bf0f045254abd836a) (ReplayFast.packedGroup 6 0x2b4c4ca874b0e8a12c427b8ce2845327242da815d04520b3459287b6859b05742cc83eb017e0fdc1f58781001e005409b81350ec61d4c0f9806902c908a62ac89c90b6a334c18082290f4d02fe1af835d001e00641fb8537158e15c41598277178a02fc06e422999a60c0429383f714e20f7c397877f0f4a0ecc11484410a1d08a631e80e682bb16640648cd313921e641f58795194e0fcc3cd83010f25032666989c9059203242cc85b70f3217241f983eb194e1ec43de83010fb103260648720819729c43ec8cd306021ef429a8a8119f503264e485cf0f3e032406587e90fd630242888a810599032e064879f19a60fac65380cb07e6132411740cb994e27242e68cd30f423462064c79f19a6032411483eb0916032c1f98ca7045d032e4e485cd19a60f7c4568cdd0aae0fdc1f98ca7096a032c3d687510f461ea43d284c50a520ecc21787aa8197057418087750eae1cd406587c282bb1dc43a987310f6a032e0e9805b01960572245ccd319460fcc1178cdd0a222a02117c7b30fb60c043df42299392173c66982fd05f21fa43b98519054a1f041668ca314e22a0454687c90f0614d43e582290f6e050c18087a707f21ccc0658bba81931e7c4e485cf045e1dcc3a580c9059b0b3465387c8859b1d5453881350f05032615289c90b9e334c17e82f9194629c45408a8d0f921e0c29a87cb04521edc0a183010f4e0fe40648732845f1e7c1648cd305fa0be411783f31a2205bc1378ca7182e0fac1668a71151a0fdc30b848b13d60a643a781370efd185e3dc87750e9a1f4c3c28735054a050c11480c99522032432d42cd845e34440b7879f194e305c13783f30592334c53883eb059a122c4f582990c2e1d3e180865f0f7d185e3a881310efd0b363ab81310f0908be3cf89c90b9a0bf417d8c6d0ef21d3c1f582a50f76348c3ea8ca30a661d641fb8a69045e04fc0e987370f22098430b82cc9a4727242e68cd3060234661f987ac9a231e7c1f9870f07d6334c382871106021c5c2508d029a1f09fc36b4cdd858a16a23d0c7d506021eea3cfccdd13911e663f487a10f3e16d43cc4d0d8a6233123f5c7eb0fc6175c3e747eb8b9a173c3e647e78a7a33122e4c7e70b9216f43f54d0586ba006432f810a88a715042294d0385fa0bdc29984529a0314c42af858e83770d7c1ab82b50375317e08b811905ce317c159861a818b003c00c80bd07da0312360c6c113e933fe1a8835719fa0fcc1d54cd185fa0be46684cfb8eb61f6409a878a99f30bdc1764cf18a760f2a329c653026204cc3c24ced8282192a3f4c7e90fd6170c3e747e98b9e16dc3e844c9858613242d547e78fd216dc3f34ceb934a0b2c4cc4cdd8b921c7a669c2f713613346262845e99930bf417c87d3151a1d5a662c55f158d330e1af835712f6090c10584da996b0d141fa8066994f0bf417b853308a131ce1fc806698d331a438e4c6d98da17042e687ea98db1f942db87e298d31c7c2e28720988b33142084b5b82ea00ac0d58b5a97db0dfc00044678c5a1a145f6414b8296119a612c719096e1c8a610c351001e020403f84b318a12fe62a182108f1f1df4132878e8ebf097c12e875e97b731143844bad8e1a1c8413687088b0b0d7c1a881990b092c1e17b82f904a2330a53fc4170e25187e222861e8473032c11c8a7f0a9506460c98191129d10d61aa8434959300645644af182a229bc26848a98442168c230415f87062c1a025c04b02c2057c57888a8809700dc1a0804a85830924160497b848607d454d4525847202ac292468b92f61a2c0898934971f15942ca4b6f82ee24e2345c97b12750c0e181868a969f0adc15a80968c2f03241538616965f17c41e740e78196039a575c5f314f522362538aea8ce70a4444642d584660b543398b6c964b14d41e74ae7845631b20a8c4d102a2135a513c36b0619053e0a7846305fa00720aec2a5027e08bc0ae416b867a0d945ef4001831a06ac5c7846f000205ac5138c2c8d4700dc573420f841e1a8c4ac42c1828e0b024c8c37913212b8619d845b187529f66108a7d17e5129627b8bb6843f087c10d812a893312642528362954b07746534a8386be0d440ce85858b0a12ba2c0c5810b0e2b1a2c2c5850b1a2b1a524c67f14a6044c5ed4a298aee28a2507c32f004a29220a4c143097e283a069c0d3029129461528bb8948f0d9418546a987820bbc20786a50d52182433e8469164a2bf251ec4df0929287600481e9012912562bb849518a51a76212869c935f0ef4639407180820de4012832f00e1264e14482e6927f05ec63440d981b204aa47fc02b11fd11761b38a4680af015c22e832091ff01145fc46578cae32aa474c37705de1a42473c4eb0aee109c5d686c4914711bc0c08ae08c730e24281836717b206f45e18a1c8aab05d451e4217815a17245dc821701c50f3e123855485830b04664420d852619d206ec5370419035e06e80d681cb032c1d980af079e18e4072431b86560c6a450c38716dd227e23583850d2922761aa807e913306cc44ac02902f633fa444c3431951221e46f88ff11cd21f65a78a27165d21a619b8b02908f0cc4581482d912a2264132889c90071c8c3fdc5bd0e3d19165138c0c8c7731d435f456390820974423454f835624fc5994519858a036c2d4851907a9133e21489ae8817171c2a742db85ee)) (q (ReplayFast.packedGroup 6 0xbdc2d6814b0e32152436e86b718de32cc38b414b85fa0be40a541cd8e0e1c740eb82a506be0bf41ab82f90e3e07340f2ca8d09a90736119851f00da16bc15f81e50e15034e069872081c70194036801b001e005400c860518ae14d429340d38e0e1c34032871d03ae01b41ab8015012a01944b484c90262006c0078015003226740698b7518ad034e17c899b05ee2664194870f063216bc21185e307d20fd41ad871f0e221bec0918b3901c50196390806d00ca10ac06940e1815e08e2069c35100ca0d5c1d483430262059205cc52b0a3e1e22032c0b9039a03842cc806d0036003c00a801900ca180462b83ef0a4d019607081cd0e1a0aa405c80650df60bdc17c834500b201b42d7813106be0d442fc83dd07d21c7c38987110a3e0b3c10b82390dba1bf405280af0dea1c245e08cdf18c212d425885088173038417e82f9151a16641af82f7001e00541ab82f90e321c3c583806901a60b0426d8707097e02e44fb40d385f600541ab86ff01a6107438941cd81c2156403685af05fa0be4546801b001e005400c82430bf617f438c871f18ae147c2a486dd0dea106c0e686ff0e0e0b5c53f41cd897e0ac2070c06d099a0382032c2f705f201941a240e189161c8c03682f705f217842f381cd0a1e0d1403280590036003c00a80190e3e1c3462b87070df608cc528840b04b609b437387090c2608f410480a501c1143e0e6806d0bc2003c00a8b0700d21c7c386870714a2096c138826d17b61bf2245c13106ae005404a814709161c8a266c5e90e45036e17d82f901b60f5225cc35106ae0be419383ab19610b8e17b82f90a1d07961308bae826304c4390806d028207940f6c4c9160d0796098872100da050426481b502620be417e8a8d0e4201b40a0871d06be0d4417b800f03da07943828081095e12244fa8959183208d20f6c7190e3a0d7c17b800f06ae0be438384d5097227dc503864d046a256c25982ed1416121438b414186a20bdc007801506ae0be4280850503da07c404a870501021b04176888b0e2e08d460141318e4201b4098871f027e2c1c2828cfe827f003c00a813e82631c84098806d0e06073c2a3851f03ce18142ff842b02822c1c02c864a83cf1c0c0e782fd05f213ec282845f160e1c6402c8cec826301b40f381310e3d079e00780150bf633fc583813f98e601aa098c06d05c60b842d78703039e147c45786dd0dea04c40f981e70e3a1c1c09f84bb0c961c8c02c85eb19fa2c1a098c7030e0a04c40998709174a1c5a0a0c2fd05f204fc0a08707099a1c62293c4050e21146613682610ef5143e1a284c9885633f2262c57d1275122e1618c808883066462e421784e2085a1fcc38b19a909be1b38a7884cf09bc13341538b82054a1d9c02b060d0c5e1c68ae085b30a545754109848e0422166c38914310a1e01c8cca845717dc379420b8a622cba0e8c33f0d45015e1c6805683930ae40e4406d8ae601b2053c643014d054e26e88e2817f32840b440b98c9a281a055c72100db272405f806d0036003c00a80190e3e171c62b406d81560fd40368723019202e4055897b074a0bdc007801505f229d2055c0ab0173272405f8c68815703240558243050d02ae05f80c904521c0c3878cd10572334c00d8015015609141f0820b1536054c0e78227019e1c7c28f83ed045607442cb80b883a3192c19587130dfe2a2438840ab99a21c7c28f8237059a04fc16c8a9b05d208ec37d8bc90a9a074436f865d04b61c243828ae7051202ac37e42d9839e2f2437d42cd8a3e0b340e781ef0e521ddc0a08bc8859b08dc28f8a9b05d208ec12d82cd0ede1ca42a681310dbe1d7432e828915ce02ac3a042cd9536087415c8c80817f334c05f83eb02bb329c1f980e58e2e1c3c1808710817f032459289c9017e039453887830b961e1a072c0c9048e272403680bf01ca042415c82e70b0a0b3466087451326057468181370f910b362e584050f7502fe064806d017e0b343e8885907de10143df42cd848e2a6c4bd870f05720bdc007801505f20fe403383cf068a144427e85a6817f03241238ca7064e0b3418b8ca7019201b4669835f06ba08bc3c68535017e0b6218bc0c906a2003c54d81f3182e020449f8704859b0c9c0648247194e01b466982cd077a0c041178a9b12f607cc3ab81310ed10b36064806d059a08041938ca7048e334c29a822f153625ec0f986530ea50b361e780c8845704fc0a08776845301b4391415d8ece172c3b540e58fca172c3e840c981921c32065c1430e0d01b60368721139216c438f40bf84760acc13b82e680db16644e4815d00da032c1f58229017e0b343c58cd305f20f7c1f983f70f8e1ec439d830104561f646518a730eb603943ef40bf87d602fa166c9c90b6601b406583eb0452334c17c878707be0fcc1fb87c50f5a1cdc3d0822b194629cc3ac87dd01cb016c18b80e484531ef42d987ba8197032c2d985b50f99032e3f185bf0f9d01b603680cb07e60f8c3e784170f8d032e653806d01961ec2036cca702ba16644e485b504521f241f580bf07ee329c3c283f307d6003c00c80c307d61ee439a80af0f520be41ef87c300da332418b898c80db003c00a815500da29b2114c9c90b6a329c0ae824706be0d4417b800f003208a41fc83f307de1ccc1f18a710f6e1f043c180c3015e166c20e8cc10aee) (ReplayFast.packedGroup 6 0x57417d80b31392019417e8583139e1604055875f037614c46818b8f03921d820ddc15d05f601b44e4806505fa160c4e7875f0b02180c6628539037607243b481c3054e0b520e4c26904721e1c243878483871d8407c874883771e24134876c834f02cc4e480650bb604c2059c06d034e1c340598714834f019429880c883170a5453d40c981921c520aec70503b61c720a8c9cf0e0a097c385414f831627120a5c065029314f4384413182621c5205cc06d0e1902ae055801b0032003c00a8c57017201946628130819301b438680650b8603166628722817301b438680650b1214c44e480b38baa1c7a055c06506ba2b22036c065016614ec662872301921c54036806505ee0bec059853b079631ac062406d80ca003c00a835700320a340a5814900da08ac0558c2101722f1460882e70186090c03383e919162c1a036c06d0e290526036814900c9052e0368065051a0ba40a4c5f70e2902e6146835d05660adc30d406d81920194146806d0e46177c2af8b1d0e2102ce0368710815701942fb828d0456308408f409b85fa0be405c845e80db019403682b901362ed2036c09b13920194391806d0e3a16e4055406d80ca0bf417b806d0a723332036c3bd013602cc38a8cd300da055417b800f002a0be407283a5196904fe0ae8cd28167272403285bb0157082c38f409b80ca006c00780150032177c2fb813e80db0ef403282fd05ee006c007801500321c0c04d81c90e4601b438e80ab0b5e17dc2f88c570e3e148c2a486dd0d6e02cc38b85390b02112a059c14b0e3201940e48723002a0d5c0a4870703d60ad40e580b3012502ae03289c90b721b4c38f406d80ca072439181f50bea17b403689c919a61c7c07285bb0e2a0e94285409b8e06019417e82f901362a342fa8cc2813702e40dd80650bbe2ed2036c49f0a0d0196032800f002a01b4033806b07e21c44390840500ca01b4007801500ce01ac1fa871480db02ac04d801b001e005400c806d0bf2178409f413181921c8a036c09b0e42006c007801500321c7c0a7870d00da1bf4098840918ad04c613885e70e460aa45dc406d80ca1c0c036809b0e420544383814f0e1a16bc38f851f046e152c36e86f5026200541ab81a70e2a179c39185590552167425a81c304c21c2c07c8093038d070e38a85e70e4616bc28f82370a961ba430a82d0834f0194381806d0e42053c38681d90e0a108c30081a71a1e1c3438f870b05462ee20d3c25b04c21b5c385414f8136006c00780150032053a0a8c01b001e005400c81d30e1a053e2f485fd027f1c8c06dcc570193106c05986fe80db026c098872100da2c1c27f82f705da1c5c4ef844513a502ce20b80db0e25026e0598b0701360324032800f002a01ac033813f038502ce04d84c90191026e04d80b304ee00641ae8285021502ce04d823b02620ba4172822301660542070c02b16f9026e070872100da053c0d380650136003c00a81ed00ce091409881cd05ca0ad40ea41cd851207320d3c065001e00540f6806706a201fc077844f0df9053e21f813106a20bdc00782f9039a05bc0a7807f03ca274c0d384c9151e18320f2c1311295053e0a781cd026210fc0878cf91506252c0b7806502620bdc4e9800f002a00ac03d86250cfa0ecc193806b097107361af8351095e33e20d3cd050451053e098814f034e05420e1c3f50c09069e09889cf05f22eb45618221037627845378ac30572085a0a8c06506a2003c00a835700ce0b8c1d58b06829f0ba406440e180ca1c0c38481350e2d02e61af800f002a0d5c00c82f902a2053c268409b8e061c740ee870c80cb02e404d847f0e42019409881c3034e03820e1c0b9013611fc0988351001e067c04040b9854a070c05c8299013611fc1ad41c380ca1c8404d847f02620b3c070c71d09121c12069c2fd05ee114a05cc23d05ad026e032835f06a20794254809b017208f45d240b986a201941af81e50e4201b415284a9194e17fc04d86d7057e026c09889cf0e4201941af835103ca12a465380b9054a034c03685ff058612bc0b7843f0b5e051c17e82f7001e0bec00a81c315a2082406d859f0a3605945f2853f00b20c9c0e680e1154a279204dc0d300ca1c8403682a506be0d440f284a9194e17fc16184af0b5e051c098801504b6070c56880db0b3e092404d82090e3e1c2437d85250df9026e17e82fb013509266878163051e02e412d806d0b5e0bf417d82490a36059429f805901c21c2c151825281c31cb43be879d0f2e03843ca41e5854a0d4400782b105ae08f41ad808103ca0a821adc131059e068408d829a83cb043c03282a505ae08f40f281310e1a0bdc17c871d0e0a1c240ed813713b227544a68a3313b90b5e06981470262058a167c351001e09fc03f81a0856304c40cf82b0857f14643c742b186a2003c04082390e090a96069814702622d8a11cc9eb030a229a10bcc250e3908260a380150582070a0f2c72100da019426441cd8fc21f1439b878701c21eea071ccf31801034e032835706be034c26b814b0e421c8c383871d0e3216cc25d86f70d761b846378717194e1c7c60087090a820b6a069c06501a60ae406480e30bc61c840e6870c81c7034c17e82fb057203242d0851b01c61c82069c0650e4201b406985e50e0e1c7438f820906be0bf41ab82f903c9082628f806d0b5e)))) (q (q (q (ReplayFast.packedGroup 6 0x80c04d832715f6305447d853f0422210204dc9810406026a073c077005a037e0b481971351032601984b31389026e1a08b0b013620f2016c9b900ee299408d80df00ee05a40b7836d0196267c5d589a906822bec21f8b330c5e1904016898080ef26e44d880cb01be032403b80e6815b0d4c0564077865201da073c329006612cc018812b01cd04de0cb811b110903264cf80c9019504c6363869f185504ae194831881cf2ce418280e51305032607380c91371041e1e0840e819303246198b430d2d039e02f896712ca0ca461986990cf62ce44af8031060a03961de80ef050d037e02f896881930ca44d8405f80be037c0da83930192284400484b312361bac0de891501ca24440cb8ce481cb11bc090837305e20e442be8425077631d435986bf0d4a108445184110b321374087889d09ad037e0738a650236037c06580e702d203940cf40e781be032c019839301ce32340c489b3135a2664276846f05e20dcc5c08327187d039e4cf89b901be032c1c982f106e603940c489b3134a13b42378b9d114503960078b4106de23e407d8ac481c7109420840df9372271c4cf847105e232ac3078636819b193c65540cb80be246204dc3c5042101de18c8c8280bf26e402f832d01c630ca02fc05f138a26e403b809b12d212d419680cd1865026e03b809b019626e203bc07712d2271c43e894081970dcc196832508ae323c344869b174d02de01186990d2e1a6c33d861d0c0e0c12030c1790195017e04d805f166e271202fc9c50046026c4dc832d03360dbc02f84a5164e11cc27b853908a210cc1928969016e30ca02fc09b03360e4c02c8345004626e40218373065a01dc4b489c7136203945a4839709ca119c21189c90c3219e4030805f060e0c140aa80df087e04cc1de888f042a306a072c37305e21a5c3168685145e323c25e860880ef026c03b89c6819b008c0218373065a0bc434c86970d3618b4342861d145e2e5c6478bcd00c2050c15780cd02b6198c35e843108b102de0078043065a1a5c34d804501ca18741ac84cb0abe01840aa81f70bbe02da072c0430c5a1a146068cef191d038e34c837306f9036e276846f187d034e00f80251279026e4dc899f065a2aac04d40cf89ce267a065c1b30c8a2c0203bc39300ee26e2064c1b5197a2472062c1ad02b205c432b40b985221992059cb0f15f502c629f83b4815b028401c86ef020e0af4095821f019e2d8413e80bc815716dc2de8870814b003c5718bf70b51026e1968a3e81030ef4523406d86ca0cf45894067870e0d94198831f14be0c72032c3371825006e0ac89d28033336434b400f801e019c00d871100ca14ec66280b90032200c4e4406787d604fa00dc3bd19a6006c007806707ee01b407240678036003c03383df010201b41de80b90032334c4e48717045e0c042de87ae8103006403282fb05f2157c543406d817200644e487fb00ca14e4062406780360ef4007813f07f9006e05c800f07e60f741fa801b046208cc39c401b80ca019c00d85390e2d006e05c801b0032272403282fd05ee01b42de8ccd0fad01b60328cc505b61f6a033c01b001e0194033806d016202bc39282d9026e1c9a036c067014a019403687890e7214f4056874705260842036c0b9003227242de80810032272405c85bd00d90206032872b0fce1cf2036c01900ca02b439186fd0e12157c106406780ca019c38f806d02923312036c019139202e42de872280cf1c7c29680b90036003c032854d0dbe1b9c32e8613026e081412d826b00ce1d0c16c876480cf006c00c806501ce29ec393401b8032272403680650e1a1c7400d85d31a1a1c7a00dc019139201b4386871d0b821c8a00cc00f00ca0bf417d85af0be6177405c801908ae006c11980670a7a1c743918c250552160428d85570b3a1bdc3708b6d01a5019e00780650bba1c8c00d801908ae02e400780650bba17cc2d782a900ce05740dd855d0e3a1c2461280e280cf006c2d780670e1219c405c82a9003608cc00c8457001e01942ee85f30b5e1c74612870b0b3a3004116850d0dba09a435b870508b21364065406781720aa400d85af0e1208cc12e822c8037003c03285ef0e3d006600780650bba17cc04d8718802b157c2988b30801f02ac064801500ca0d44007807f0102062c2ed87230036006406d401580360064007801518ae0d44040807f00ca33f40598709154619cc0338b06816701b4386871d0bae2724032800f06a2020403f8295028202cc2988130828301940078351010201fc14a81bb04ba070c4f4413180da1c3403282fd05f6273c28d825d0aca1c2a055c0c90155034e0698716819301940a08531019227242ec813081b7005406d414180360064007801518ae01b438681cf00ca0bf417b871f0baa272405987090a7a3314301850108961c5c0a0852103cd02ce036870d0e3e08cc2ea8c010dd2185450a866f0dfe1c2c07c86fd04d6084a055c06d0e1a02cc4e481a719fa02ac0328151052a052c4e789e90e3a070e276858113d5052e03280ab02a202cc4e481a7029616040dd8065052a1c2c2b280f9171e223437f85310e2e0a9c16a871e83770194385871d09b2075c383414b81662724032825d0296160403280ab02a20a542ca855f0261054605989c9034e019417e82fb02ba160c2c081bb0a7a2e3c0a841bb834e) (ReplayFast.packedGroup 6 0x4f4099808a82af043c174805d02b2022c5fc840681ff014c1c680ff153e309c60383e507b20a1a00dc42d05d2006c12e889b19d626da096c43f024b10941ce401581fa0dbc5b5800d09e610b406380b1071a00540298165046608dc07fc0a100722d8442d8b8304ad005607e836f16d60034279842d00a602c40638165153e309c60383e504660f641438236801b03f4063812508e60dbc00a800d087e03fc09685390a8214fc2578ad902de08fc05b412d81fe03f41b78b6b001a10fc0638125002a043c0588a9f086604b42538082825b0dbc1c6847302ca12bc0b7823f042a006c66d805707ba0f6420340ff818e03f41b78473001a10fc092801501fe14e42a0853f095e2b640b7815b016d03fe07e80530162031c1b78b6b071a11cc0068165087e049400a810f153e10cc6138c07150a135426883d907ca0f741e980a507c60a1c5bd8211049e177c257816f02b6061a006c125001a005205bc9e50226262a038c05d065e018c0898b3900e225b2031c0b712c5003623980fd11da043c1b78b6b018e02c400685870a7614f4031842d02ca0ba402e8159011710944d4889704d6226a02ec9cf0226262200ac38d08e603f41b78b6b0806031c058805d095a321c21f85390ae61b940b28a9f08662a1426a84d1002a177c07f8157011503fe0298c27037e301c1ec83e507a6018c1138211049d017623980fd06de2dac063847f016205bc10b812d087e0594253818908b62a7c28e85330a8214fc56c823f0036209402e80fb01fe208c4108811103207dc2e282aa80bb006c1ba873f004625bc4e9898b008201720c4c38d042a015c193823f0312274a11fca0f02b20272096c21701fa11cc1b78b6b018e02c4476812d153e161c29e8165085a08fc129825d899e26da129c83f103a04d4430423f82ca109404e81591039027604e896a825b0e3422d843d025a085210bc0fd06de2dac06380b108e608cc10b84a7001a161c29d842d00c605942128237003621fa11bc32f084a2e2c43f81591311003654f845b087a003403f421781fa0dbc5b5823302de11cc06380b111da059421f815b042e2a7c2a0853f13ca274c56c81591316080c43d423381f61ad210bc053184e301c1ec83dd030f006c203415b941e05644cf40c781fa02c40ad8b69071a11cc27b819b018e043c1b784ad0426045c489890706f21094354890c82b703f45b4810f01fa0dbc5b5838d08e613dc0cd8c87095a14e4063857302b6022e2398213153e10cc26a81a912de0de4020808b0c5e1a9c071415b86de11cc27b819b095a10fc5b58c8702af008c19783070cfe294c2b980e2825f0b145da412586660dac1c6847304262d2c254830f0616002429d83210247116c54f40fd937e03f4058891881fb10941ba894101fa00a401680b102460594092832f12d226c44cf80410c9205644c0870100b904960148a9d030e267a091c45513620dac1c68473066619244c08a4b04260f1a07ec941005a048c0588029188210941ba8921189e061c31080fd1539048e0168941188210945e181a902460c9c212837518921acc3118c4f133d048e014817b156e2a743148349163102de5558bfc813b0cbc17780230082109461984c10d321a6c05b8123024a19ec30e8be317f60efc0ad81570139041e1938c3281fb1a3434040b1816226fa072c33b0dd902c611f823308e608dc1b78af7071a013419d831718761bb402b842517c2267c0198a1b135202c461586990d4e039408982171301039608380e5081d02c61db84030a360dbc26e84ef1392161c25480b10a8204bc56c801d130203f410183c10226220a072c0e51301092655a8c2a847f08dc11989b108e60dbc57b8447192108ee0268b08842f00d45c18216846f08dc1198941071a013419d8c3b1706109452d8981047300d410b4237846626c4026833b0dda0dac5e3868284670814118c02d13f508be2128ad7185508b60b88c4a84570cd458d8add00ae28e20f3ccb303ce16a457842298256058a0a0c113059615e4560866d0281088e011805d82b230b4305805d0c61070e239836b0425029e16581c318590176053805c817302e42544217814200720c2c0450309085664b84d48427111c064420b88562a82104c923139d08160d389be83ef07dc41241f98a76039c2c841f7902e099440c41f5807632320f6c92b02b2276a0f3c22114de2a120f2c17515f1075623881d483c32fac04a41db887e0eca0ecc57d0d61074e52981d283af15cc353840c83ab2dfc03b41d38caa12a20e6c64f0aa9072627481c88397045469641c9885226420e1c633035607820ddc42515aa30aa0d3c3150059065e08989ea83172e6433c418998e225ba0c2c679167105760da894a82ab06244b940cd819a18ba0a8c5b710dd052e06289f68293046c4f5414597522fca0a1c11b14c9031e1b7819b018d031627380c482830614101857904e9018e1438ad9047e1992016c9b9005a25040318373138a2ec431582f108de1a52031c0cb00c60d0401b8b73144e0ef401689411496260209fc4e9085232da007c00f0931035e00780d68257003c0a240e7801e1582064c00f06c50076007801c80ef1a5c6154063936201dc031899f0652325204dcc3103f1018e1948063019501de4a0802d819600cc01684b300ee05a40cb836d01922eac073857d1302)) (q (ReplayFast.packedGroup 6 0x83c0d0815902ca224a0abc393039e055a095c1cf041e06840ac812a82ab00ec0aa41b3839e06ca0f2c0190042073c0718393001a06ca0aac33318260f441b5838f027e0c3a0a5c37709ce08bc0f241178e360eea071c01913ea00640108393001a052a06dc0e3189d006648c801901b6045c1bc832f19ea2bba06dc32f00320554177837501b5055608b80190726073c0aa4117822e0e4c00681fc822f23a408b422f864e28dc58141fd83fa24ba0c4c4250312295a0fec1fd0726072a0fec019065e0bbc1bb81fd1515045e00c8918815b19e457e407d8072045c62680ad00f9084e08a8a968033008400c832f0726003401282ff0266326200cc0210032271a0fecb4d0d31078e0bd8b2b181d00661bb8425003230120ebc1e30b6616e446441bb83062ac20a2c4c7028906ce1998ab8804300844cf41578a120512083c4dd0289037e2bd827c8043008448c409f88e22262030c62d0366316c65f4021936200840168061013e0ccc083409f93620084030802d013e055c1998c13079a1ad4090842501be2d420c0c56d04ed055e2128377071e0ccc60983d1138a0dac0cc813f02ae0c2c26e83bd16460e6c25881d70d31055e1b5813f16ad027e0ab84e1013e1a2c22686990c46297426281ba82af027c345811f02ae271206fc6970d1a037a0abc333071e0dac60983d1027e0c2c1eb8425100904fe1b58449027d027e25a809e828709642b6815680c325a4016818100c21384117406182862cdc03089ea832b1a2c08f880c8303250443e8968827f2d64109406180820182010c021138d041e581805306da00ec03f8b8304de1ad2010c021188200b2071c42506ea1884311868d0d32041c0ec40df86ea109420f4021804226c2048c195012102262bb86ae80430a0c4e3802d01be25a40108941003e01041bc818113020d4c5d881930c42189c31181c90c5a294c34c86db011206a40908a67021e038a010c02106f225040888bcf027e188431386230c5a294c34c86db0352038e4e4819309f6094c61580e3135212141708a1f03f9037e06f8283938e044e1c9800d1389037e06f802d02260db40c0cb851301044e0168113030215f42378333142e10fc24986c514a6038a03bc62d00ed09f62ba8c6705ea0bcc33342778ade0322138cb990c423162137c0f7003906b60d6897484db29245cd426b888a0bb4479426985a60a6a133cb990d7e339a132c59302da163a131ccf10a76344a128c1a7131e14bc501403180620942130c42506522e2a12fcadf132909760d389f0828b05144cf40e5809a039212bc42514b62622129c425012109462228bff1735036615e80d8847f296435f4145828a2712102c2ef040a2912001ca7d00061a6211bc445103d08be1998c15077a2994087822e84670a340824145937e13b438d8375084a05120eccc13188e1b62095c1651025024608a81d8802f0d04532803b008e2b3c59f8a3917ca04ac07b80908017005c00542198666285c60a8b03042f10cc586421588860efc236842e840b18d444f41f786d632441918a1283eb0fac1f98c1483c723142d888c283ab0fac1f9830a839b159c2d285690191072e00689c6831f07343664189839a1a620c3c2ef03a904b62bc812c82b7063c52a81ca82af2b94064415381c227e20a8c3591925035e0ac892e8017002c06b414189f6134a09ec42b04dd04d61128bd682671a844d8412d822a1aba092c8bd116616dc45d40d78772035a04ec09d10ad035e06b83d4824729c41e7801a810b109c042411d809a0cec02b8c8481ff1b8c4318b3d0baa21ca07ec86b10de16c4436405580aa2e5411340c7909a054443640b78ffe202c2de880e80c7018c05b85d30b8221ca05bc86b0b7a21ba055cc9f01562d7c42740b1904a0a0c41140a7858a029204ec8550b622162045c1290ab502162128a0880e301c413188b080e320e4134884480c7213442785b910a5017e41d856304c209b441c401b8036229413388d304c6235a02ec8df110e23740a985c511c9006e16488cf114900364df80b1040a017449480b101fa003400d805d03ea2ddc1b78425033a04742398921126213bc61586990d4e19ec492890d15fa0f0421f8ba30819017601680fd001a2ddc058842d00360594212801b033a267c0ac81711121006e1b78b6b071a2ddc0ce847309ee1294649858d02450036006801b040a02c4494401b80ba003407e80b1040a279c02f806306ea008c1b7816902de006c21f89710082275c0ac8a431859006e0118b290626285c1de832718661a7434d801b022618745fd896080c709444eb8c7112e1017e102800d13ce03f40cd80b1166e09441a2866880bb003402f80fc801b02c40068918802b1ff440381350ff1003600680fd002a05a42508b148037056402e4015801a13cc26e80fd06de2dac06380b1002a006c0388063016d01c6045816f010a01c2045c32f004602740ac821912ee25b421482cb03c5006e26e801b00c627e44f289d30282262a031c08502de25bc4fc89e513a60de402080a68037137400d8085065e008c092843f197202742b9806307820d1c241401b82ca1374251832f004602740ac8825043225b42bc8976802b02c4063800d02ca13cc26e80fd06de2dac201802300360cbc00a810f01fe04b4197842d05d2059426e802302ae128c33a8425073a) (ReplayFast.packedGroup 6 0x30e4239815506ce028408c80c917a62d8405e8151153e10cc05c8186805f2504043807d003326c44c0804d005e00644a0809b05de267c02083830445026e0068367071205542398ca903360cdc10581e7030d011647f804502de19e40ed8186805f00bc4c0404d803233dc006836702aa11cc0b8842307822d9c5e78111087e074c313402f80320034017815706860cdc48a402f803200341c4815508e6055c1938184803326c44e289810afe0e0c0178019004a25041e0804d0082057c4cf404d86d20e2427e8ca9075a0bb422283270846052c355848107d223aa017c0cf07060bbc22280d480330134492804d125a00bc0268019122a242c1bf8308805f013400c8929005e01342a7890e805f026c026890506d213f41c483ad19520c9c215802e813700b4026c9b11302012c02680190136072206fc4f9183d026e0438235064e271427e83af0846060c330404d938a012c4a0804d06d20d0c5898a2b09ba267c0e582ef06fe1b5413340858aa60ffa026c889128100664d88019138900a63508a9480332a6400c8029123100c61e0803080530ce44a04019805a035c02682ed0676015c00c8029010a044a014c2ed00320cec0148057009a02160198a3a80531114014401981b6111400c80e507a60e3419d8c3b00ae0c5c026803301362efc03483e7026e037c08b80850b2615f447740298052041c07141e58a2a344a0ddc46f037507660af8938805f246c485891f08de00bc222817d0aee1b0a0e5c339137107264e289b917da267a0e3c00d06ce05542398187052a12a20d9c00d0712055423981e68363066c65240d9823200d468580d91a4906b62508812834f2d4c10885430625063e17f826a82a30d840a8418b91aa003209ac21d026904c60988bb68147100405141898c7200320c3c45d001905c6166800c82bb23340064157945a00320aac4f50019052e1778302828b039c2c7414186ca0e1c1988b2107520c3c10b8c7882630d9c0064003800607b208ec00309e1045e00189e88227000c4ab40ed8006270a06dc0031381035e00189f2819f000c4bf40618006276a025c003137d00b600189168053000c4a4401992aa000e1c9804b001a271c01481890052012c1c9800d0006033c00c8047036a069c4eb833b071e004c11c8256803300644b4402986ee00a417786910052012c001802d06de2f840308ac5171a043c4eb8261189a2622016c00302ba00b2030c04b0032000c0168be112d500b600c89328053000c03080290059033e0018061036a036a014cb8d00510186076801980c20e4c00181a70096003400c809f13fe08ec12f4019809600641c9800d013e27da030c0610096000c4a08be1019e035a030c061030e035a030c39306f2012c006801900c226d206bc3930396012e4e2800300960e4c55e80d712d103b600c896e81bf13ec16e88a90c05036e00c89d281af035c683804a81af012c4a083930006035c55e899f16f225a206bc0d7000604dc4d440d780060e4c55e80cb00fa260206ac18b15f9032e1e0826c8167314c4f7404b803226c2016c01912a100a612e8019805a0064001822b0032044c0148003036a25a2014c04b00060e4c00c800d005a00a40c98bb1039218a4307846f13920cd402686ed071a00dc27d80b3086a2aa2059c5a301370f4c365811c8097012c31f894080ef0a54579404b80060e4c00c800d006e25041b683410d0e285c04d80b311f601dc18b843313d6012c0a0842d010a21942bc825080ef000c1a08a17087e05a40b7836d158a043c1c98019001a00dc05988fb0866012c0a0842d010a0e544f78b350929005e0da8016803300b400181f7138a00644e34021976218a430786c70c42064c237889517a22e6424981b101bd006623f8021084a0062010c16f02d224fa00cc00301aa10fc58d804d066a0c42001c0030032035c4924003884a0dd400c802100ee032c0018bf28197036c06540e3835608fc51a40db8666035c03b8019004213b44828a17087e038a06bc019004201dc07680db01ae00644a840db80ee006401080db01ae069c076895281b704c406d80d70032008403b86471265036e06d8019004201dc2768117157e1bc208bc0db01ae01dc00c802109da0ccc5818375084a30a422b86990d3e1a5c368868d03b206a41a7895b098e11bc08b40db81b604c603b8019004203b637886230d3213b461540db864e2c0c22b80d70032008403b84ed039e11fc1c98375084a30ac34f86970da21a340ec81a9069e05144ad40d7805a01dc00c80210c8e035c06d801912dd038e0988a3481b70064010807709da05640118b1701d9035e00c802100ee13b45e181a918561a643278b90818b016c3f64077834e01dc49481a700ee27f41c9800d034e01dc4ff8019018a008203bc14b01b601dc1c9800d01c6006401081551212035c124822c82ab0e4c00680e3003200840b88af51855018661580610d2d036e06d814b80ee24b206dc0db02aa01dc00c892481b701dc4968393001a006401081b301b5038e00c802109ce24ba06dc393001a00640108903124e063c0a5407781c6036c00c802112e60de467a80771461038e00c8021039e036c1c9800d038e05640b28815035606b206dc1e501c60864071815703ca00640108cf503fa0ccc58184c701b625620abc1e50032055c01041fd839e))) (q (q (ReplayFast.packedGroup 6 0x2f609a858b033211041708bd5198e11dc0b3824b0d7102e61c580c8815b050c09482bb012d01fe1b4811b00fd027e215816a813714c42c74091984630bc1eb8a46811f089402781e0811b166c26f886710b20e94437408988560fe2043c38b17cd02063678cba805b0d9437c40218096005e1c58000801b049445a85c31195000e000836f00060e2c63d833d172605a2001c001002e00b459b806106de000c594843f001a01140b980210ca232ac07640038002005c59b804504b6069c0b28003102e080c067407d811e078407b814d003901e616180a480eb25140d88a4d1916043c211832713022e2c4d8404980020e2c1b7819b0a06293425684af08561b92022c611135101060ac81de80770464060402f8aa604e200dc2e903f2006a015c18d00e900060008968804f0d9c582400587162b6a000c001009601241b4802b004e0104017800500760c3c1868067087e0f5c68f84dd01c6267a002c027005601140028919133e08144d8402f800a00bc03c891913720cac4d84079809200ec025836900820c3c21f8027005601e4022402f8082009c0158045009601241b4802f00760c3c21f807980fa267a020c027005601140258327067a00be4d88ce1133d009e015804900962514013833d130226c445580cb1351009e024804b005611fc0228d21005e009c4d8803b0281009e024804b128a11ac23f82ef05fe1a84013402f8092012c4a2846b005e0bbc2228d17015a2602017c04900960da423589b91362272463a8078805727140178049009600ac1c38337133e140c5f3402b937200ac017899f008a012c0248945166e06c40118981021e26c4020838506560f0459c8b1f0cf22e2c316868518ea106418d84bd011900be022802b019a2912015c0051231009e68b86bf0cf222e44db8afd130d001600089c7000a2714024803300960d0c61a8001033a2f8401389b1017e2ef40e8842b03ea0ba425084a707da2c440378229043616ac02e89c8804f01240258385000a0ce417f8027009227145f08691133d009e17782f113590016024804b000a0d0c21f8a1708fe04ca002c04900960d0c19c800106d200ac013842b183e0ea426e8371000a00bc5cf89a2805f012c0248c3502de11ac247863b13710016024804b16e2043c61a816f05de0d2c1788005135a123c017899b03a21afc36281af077a18b43478a53011a130c20d840e805701240258b71021e30d40b789c700560bc451e89bc805711ac5bf86bf005501f627180e280f31a9435f88b9135e28a2024c049128101d603c8a2317e101365c48bdc8093027c022c001138d00be00089ba805722e44e4402786863482010c1590046190c09d401982ea007c59d8b64800300ac0398019009600f4227802b0032012c1c4806d007a0cf41b2800102ae0ea421189c5004e007c36a86ae80030064025802b004201b401e8bbd03a2062c21f83bd000227345278982800300044c3897902ea239a000c38317de109c00089e2804300ac025801906ca0cf41c484fd074e108c5fa806d007a0084017801f00ea189c529840f077a291c0e189c4805f0e24485809b01022fba010c38300320d941c484fd074e108c5fa8091004e007c03a862714a6103c1de8a47087e0082013c90b123e009c044402b8032012c036803d067a00ac0228049182a0f0c00c810f154e05bc60a83bd16e2285c01d8389027e00bc04d80b900fa0e0c026402f821e0064553816f087e00ba03ec197130501360208c8d130606ac51882230c5e0d2c684402f809a247c32389e280570114024804b00320cf40368c150786285c1c48087005600bc48f89e3008204fc0af89cc805f0064025833d00fa00ba05cc13f1341026e0e1891a80fb006419e8a17087e314c35686c7133e05dc275404d91ce267a015c33d142e10fc60a803b00da00f41c48b7103162f9c61b8c35005613741eb83ed02de3144588806f18c208a421b821b043e16a44e48495130627ac4d5820304e5012600c804b00da011419e80491202055c02081d9128501264a38939177a07440c5843f077a250c5b788e6808b0064025833d19522502015c11b16e100664d88019009600ac19b802f82ae2712015c02f00560bbc1c180451352045413840458706096c2228020803301144f8802f008a00640aa89f500922fb427e89d28093035c022c01902aa13740178049009a13e44fe802b008a2802026c23100930064025802f09ba055427e84f916b6277c4f1802b008b15dc0dd401993620114024802f009a00341b3801902ae0574105832707ea0fa403e800d06ce11cc0d981870952071c674407d922a084c4d34045809200bc022832702ad0116006838908e60112026c049005e006404d800d068605c421183670712322c00c80ef006a30e423989b7009a032467589a502a215e403e409b801a0d0c1c48c8b1872267c04d8175137a34bc02689a6813700341c4834319162d6c4cf4049805e072401780491362021c11a89b906562462024c02f00e6006401a80ef0136012c1a18d0b1a4230f45498b1102c201245aa81b7034a317c0fd409b8032021c025834301b101f6006847302aa0d9c0508403013602e4087816f08221ab433582750402030c1e48b1d00fa2a7a05cc155030e1b94098409b880602845b08a9f0b2201f621984a8809b03bc01a800d0712) (ReplayFast.packedGroup 6 0x232a011c007053a327414f401f8302040c21c851a803b0004003833d06ca0e2c1d5809f0a0e0036000833d148e05ac006838b06ca0eac187800907620f0c1e28a2514d611d405f851a802b001c0d04013800200dc023836503a22f7c1f68068801b00041f48c7e800f012c000838b001e001c07281b5001a0da44a288ab002a02942c9801301ea274412680ab139100560448000802700041c5800d06d222ac056805d001e001c0728135039e02946058593002631ec00f8327066e00741d6804d07e6119400a8445031e23c446c88f511ee12dc156855d0b72047200ac00101ca0e2c0068369000e003c455801318f6007c193801d009a017405289c9002a27da00ec001001a0e2c1b4805d036a1374071801d01f602e4234817d1232008c30f89b0803f00040068007071622ac2c9805d18160da4056894518ee2f9c26e80e3021e007407d80b908d20244108801f02de07cc24886c514a6017c059401f82fa20d200ec0010716024c04b800903d22882009c0010716251409a82ed16a605ac0b4802d03ea07cc0f8824f044d0036000800d003e01941f083d70716003c09a80e5044e31045e18869005e0174003806708c2298428985170b1e004c01d8c0b034a064409988be802700040178007003e21a4620838b026a118428985170b1e0cdc0098067001a01941f086b500a60174021844f003900ee103803a8087302c0ca401d80020e2c007813501ca089c0da891905be00fc00e80f7020209a403a401f801a00bc02e80e50086013402783f307d60fdc1258241003e00ec051810f00f6108c046807712a22e2c49b407b800200bc006804301ca013402783f307d60fdc1258241003e00ec051810f00ba06d448c807b011b108c1b2802d03aa137421f808c814700040da8919089e01d640080c50ff1007e0008043009e09042a8800d07ee0fac017842300ba001c1c581b51232302c2c9819501423074061810f0012024c07c81a50246253c1ed801e809f0004006804f07460e9426e80e5005e0134211805d000e0e2c03a803d089e023421f830f148e00241de809503521b5420a86ad0c1e335a046c46f011a15dc55d848c811b257450688d1132d01d6003813300ba00bc03a85770086001c04682ed0145023602e802f00ea013c072804d0b56023453b80aa811b017401780750aee039402685ab011a236c47b85bd11e90236000805d005e01d4006804f07460e9426e80430716003c00381e5028a0f5429d83fd01e2113c0be8494809f0394017804d0b56010c02e8007005a013c03a8577011a018c051c2df1a29023603182df0b2603f424384df13ee256c69789ec80eb00040da8919140227e4440895c809f00b4176404380020e2c007813501ca089a006c00100ea1374072802f008616ac0b5805d000e013c4348bc308ae2f2c0d481e903de144c28b858f128226c41778193001a0334506400d8aee0032027c00100ba05ac0178043036a2464027807b9362346c195834d13fd013e027800080ef1a4c4d8407580020ebc193804f82d6001c06b89408087000427e8c41008500be000838b001e039409a8505085600bc027405d800e2712021c00107160eb41aa80e5026a06f426b8d1d01b100be000842b071614141d68353001e001c0728135142206f4008822705ba00bc0fd80770085013e11382dd0aa615aa026c001071604d427e8c41037a025c23d84630a2e11e464d402d80020e2c016404987e60172021c1a503f50056000838b075a108c046400f8002013c0938092800f00041c583670a0602f4003819919162f6409a81b507ba0fa4051801502ce0b7c11e8b57195e003c07d8103052d0056000838b026a140c05e800701d22ba2003c001017a049c09080e50716322c5ec850306ce062409a81b5123222841ee83e9067a10ac1fa83f30146033c56580ed002a11a45ac8007009232b40d4804300020e2c645833d00e9012624d849d0a89010e026802502f62cac03d400780020e2c1b38189039a06d448c89f113f227944fb802305e2010c1bd815b0b3605e45ee89510d6625140cd8007131621dc05488b6802b000405e8bd90716322c1f483f5036a04d40728367067a10ac0c48127017e033c56580ed044e090c09083270846246405c804901f6008c00a895113f204b44f24015802a01364ae894f12b615e4026401582f6038421f8014817f00041b38403017d033e000838b06ce06245ec842b039a140c64583f300c6033a026c381009a2b02076c10f0362030434540cf80022f6421589c8817b0004072838b06ce024c00880bd015a04140868361080600041c5810f01260024259801119160c9c5ec850306ce0fa419e842b07ea0fcc08f80c3041a2f1425784a9019e05bc21f815312b902f600080ed07160d9c28180bd139103b6000838b06ce06242818093017a0734008809701da066464384ab03fe328c0f5805c81db00041c583670312140c04980bd039a322c5ec801101da041e1f9806281db09ec11940bd800206240da80bc81cb00041c581b90252025a00fc01f1889038e000836917d2287404140d9800206f427e84d481af349c4d8402b938e00ac4a040d580e60164095402180420ea2067c0a500b901f61c5809307622ba40df807c819b0e0455740918a2211f2033cc7d17860d9403383310122211a05fc4770171)) (q (ReplayFast.packedGroup 6 0xbc04880170146004400e80cc802b020c00a80908037005c00d400f8002024402580170b5e003c1b4808f010e298c00f80b5017600840ab849714e2032401183fd076e0f52010c083001d007e025800f06d200842d78017003600040508091010e01a453d805f007202ac1fb83eb0185003e02580010122005c2d7800f0022007c01a83f701b2009c1d740358096024401a8059014d00d6000804b002e003c2d78011003e024426e8941004e03641f58a710002012c050800b005e0304061810f001210ec01686290352196402040278a62128c132401f8b5e012c0008091002e007a007c04b0002024400b85af001e007e00d807d06ce03842d4816d009d003e04885af001e007403184a300290076145805e801f012c000800b002e16bc04e80ab0126007405180eb001e02c2005c0b300690006048802700d2012c00b85af00ea00040058091004e01a42d780ab00f6113c5d94019816601ba007c05b01a100060058091004e01a402580170b5e004401d804700aa036405683f707e60fac13f828f0002019c04482c700860184052800d1282006403285b710ba03cc3fa40018096005c034800f0006089c028801f00de00fc000406590861fdc057885e80ab00ec2d7804b002e0152023c03b0096005c2d7804700ab01f40708078808f012c00b803b0b5e004400580d907ee0fcc02a806f003e011a02ac04b0b5e005c008800b0122009c034810f0076250402a8a7105350156025801704aa01e40888018807702440138069089e0904125821b043a16bc02580170022002c048802700d2015404580d907e600bc04b83a30132055424b80c900ca03ec01d409989ba092c126806f009616bc4a0800301a6271436a81ba812f038c063408b8b5e012c00b8091004e01a403ac01b00b30d9c00a40558b5e0a6c32f80ac8023091c02e400b804e02441408295051601a402580170b5e036c04c800b089e2022005c5af0096005c06d835306ce027c001826307460e8407f80a50136145c005808b049a0162005c07507f60154008800b005a2f2c04b409f8096005c021806d016600dc62180b88133012c00b80e70b5e0244013828b01b601ac251809b052a02dc034844e80d7012c04c80a8804f024402580170b5e017c035802714f6164c1b380db0133041c053406b8096005c2d7806b01320da400d409980d616bc048804b002e006c1b3804e80d716bc02f806b0d16047c056406b8b5e017c025809f01ba0294041804b00d600bc1b48017008a0b2c04c81591059027e2d7809e80d700cc03540c7818e20940ee885081c7031c2e685b310a5009e53d80270b25038616280610075036e631812f0075036606c885310a216d442540d981b221d42e7886681b316dc2e18864815b203c3ff85b7101901a60ce808280ab043c085403580aa00d403440a5803e092c02340918096024441b80a5105217042db85c30b7a20c441a882f106617b41fb83a501b1029604888370096005c2d7805d0146091412380d9106616e42dd8831074a20ba048c04b002e16bc00d804b002e16bc0488831074202b441480a500ba091406c40ad8096024441883a3105e0d9c2ea85cf015902460258367012220a42e985cd015b20cc05688348123012c00b85af0122029402e8245106603642e8839f105d03663f888131056016c03740d7851a017a06ac0831281034601780a302b21fba067c003136103360ac80b080bb024c02e40a38126028a026c04d1281020e025804d809a2714001807f007a00bc0ac82ed046e26c2026c053009a2884019802f02b200f4409406b816601aa03fc03300fd014e04180db02ee014a041c02f02ee24fc0b7802f06d2020c0b98148818b02cc0104079801e01e411340bf843a086c032406d802e010c03640bd808600d401b806d017301ac160806880b3016407a403f80b200fa01ec059007901a6034891880d701ac48c406f80de2462059c343123101560778918806700cc48c4035806a2462021c0431231001e00380a88027004c02a40ad8bb23402054c0170759029e00b83aa80d3010c034406b808601aa047c08f0095029615c80a38486017204fc05f015501f64568c65007501260aa8130800f005c02483aa80030004003807c813302b4000409790d20002043c0870001009e0138000800b00140004095800e2b42049cb4f000102460038108811f23f4000408d91c20002045c0d100010226596800080f7001c628407995da000203bc677000101b604a800080cf04a4000405180a20002032c007038901860e0800080bf001c174405d800e0baa029c00700c1013e00381a2809b001c0cf4047800e058a021c047000100f600381648077025c000403781260002016c3b10001004e1c78000801b1fcc424805b1035000e0098919001a25040038a6502d2000c6674013867e004a006c007133e00b40068159000e05d402c80d502ca06b2017c007133d0066003897900322612011c001000e023a00fc00100a2051c1d8401d800e087411082ea803700040538079012d00360038001067a2ef400e8365007a31ec523830f00120f141e1806d001a083c0d0802f071605145128acd017200040038acd02ca022c54f8c27087a29ac04c801f01f6008c5fc868b0036082443c402f80020e2c0a283a707d6022c05289c903ae271446388c1090a) (q (ReplayFast.packedGroup 4 0xc069817f139500264d489c5000a25040ba8115156e12d43138a530afa2e842098981077a0024193832b011a26e41aa805700ee03ac0428012801300144a08175156e189c529862116ba002462a89b880131a14004837b063631d408a857d042a104a006c4dd09fe13e44d48019001a271200cc14f000626cc4da8b870d9218ac55b80d4801b00944e38aad0099002e02589a9001a0064039804f001626a4006804b00320454039814f1911006600c8083001624d200cc0831286000c065893c801b0034025801580020d9c008c0a709fe2722007c0010086012c00b806d06ce00dc05384ff128e00cc05c400d8166012a004c0811565001e02280828003012c00b800102de001c029836700920034021806d01120254004801907ee0312004c04b001a0024036400d805e16bc025800100a60d9c00d8007002e003405180110199003601785af0096000402983670036001c05580d907e60fdc01e8159001a20942db88268013001c000816f0096005c2d7805306ce012400d80bf00ba02aa003c0010732012c00b800100a60d9c073816f0b5e288465280450012035c106825b005a2d1c03840018122012c2d7801506ce006c0008007094601aa003c0010b5e012c00a83670036003c00383a501b100062d7804b002a0d9c00d80010016) (ReplayFast.packedGroup 3 0x96001412d8001000e2502000c003136200240008337005e2d144dc4001805e000400a800b138e037c4e4400b82ea303c31082ef140a2712004c00100120d9c0598010801300bc004817500da06a400b8003001626cc05980bd12fa09e457f400b816600240178175002e002c05e80291305002e004806d035211bc0f14009800a01fc00b8003005e24f4059800f017a250c0188934800b00bc025800508560022002c001000a2722004c00113910016005800d0012001406789411976189430e813d148226e2004c003136226a400680051282045400480130afa00aa009c00d001200144a089a905de))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18308 : (runProg 6 (evenMask 217) (s18308,get4 s18308 0) p18308).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1_H3_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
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
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1372 := (m.upC 26 0 [30, 10] (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
  have Z1387 := (m.upC 26 1 [30, 18] (by decide))
  have Z1388 := (m.upC 26 1 [30, 10] (by decide))
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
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
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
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
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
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
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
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
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4127 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z6333 := (m.poolC false [15, 51] [24] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 51] [24] 1 0 (by decide))
  have Z6335 := (m.poolC false [15, 51] [58] 0 0 (by decide))
  have Z6336 := (m.poolC false [15, 51] [58] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  intro h8 h16 h21 h38 h46 h47 h52 h72 h77 h80 h82 h85 h108 h116
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := posOk (f:=f) (i:=77) ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mpr h77)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u13 := (R u77 Z618 77)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u45 := (R u47 (R u46 (R u37 Z2278 37) 46) 47)
  have u110 := (R u46 Z2329 46)
  have u111 := (R u47 Z2382 47)
  have u57 := Z2912
  have u121 := Z2913
  have u25 := (R (R (R (R Z6333 u16 16) u52 52) u80 80) u116 116)
  have u89 := (R (R (R (R Z6334 u16 16) u52 52) u80 80) u116 116)
  have u59 := (R (R (R (R Z6335 u16 16) u52 52) u80 80) u116 116)
  have u123 := (R (R (R (R Z6336 u16 16) u52 52) u80 80) u116 116)
  have u18 := (R (R (R (R (R Z7407 u16 16) u52 52) u80 80) u82 82) u116 116)
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have u69 := (R u101 (R u77 (R u65 Z238 65) 77) 101)
  have u17 := (R u21 (R u18 (R u1 Z836 1) 18) 21)
  have good : Claims4 f s18308 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4758 u8 8) u72 72),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1307,(R (R Z7793 u52 52) u116 116),Z1307,Z1307⟩,(R u101 (R u77 Z2320 77) 101),Z3313⟩,⟨⟨(R (R Z296 u69 69) u72 72),Z5086,(R (R Z296 u69 69) u72 72),(R (R Z296 u69 69) u72 72)⟩,Z1535,Z2755,Z3639⟩,⟨⟨(R u77 Z656 77),(R (R Z6716 u16 16) u80 80),(R u77 Z656 77),(R u77 Z656 77)⟩,Z1726,Z2900,(R (R Z3987 u8 8) u72 72)⟩,⟨⟨(R u21 Z1104 21),(R (R (R (R Z7198 u16 16) u52 52) u80 80) u116 116),(R u21 Z1104 21),(R u21 Z1104 21)⟩,(R u47 (R u37 Z1972 37) 47),Z3186,Z4436⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4795 u8 8) u72 72),(R u1 Z37 1),(R u1 Z37 1)⟩,(R u91 Z1387 91),(R u47 (R Z2406 u45 45) 47),Z3372⟩,⟨⟨(R u77 (R u65 Z437 65) 77),Z5388,(R u77 (R u65 Z437 65) 77),(R u77 (R u65 Z437 65) 77)⟩,Z1552,Z2792,Z3696⟩,⟨⟨Z724,(R (R Z6825 u52 52) u116 116),Z724,Z724⟩,Z1814,(R u57 Z2948 57),(R (R Z4044 u8 8) u72 72)⟩,⟨⟨(R (R Z1144 u82 82) u85 85),(R (R Z7431 u16 16) u80 80),(R (R Z1144 u82 82) u85 85),(R (R Z1144 u82 82) u85 85)⟩,Z2049,Z3241,Z4552⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4836 u8 8) u72 72),(R u1 Z89 1),(R u1 Z89 1)⟩,(R u91 Z1424 91),(R u18 Z2551 18),Z3489⟩,⟨⟨Z508,Z5498,Z508,Z508⟩,(R u91 Z1596 91),Z2829,Z3811⟩,⟨⟨(R u27 Z945 27),(R (R (R (R Z6942 u16 16) u52 52) u80 80) u116 116),(R u27 Z945 27),(R u27 Z945 27)⟩,(R u108 Z1859 108),(R u121 Z2981 121),Z4136⟩,⟨⟨Z1194,(R (R Z7465 u16 16) u80 80),Z1194,Z1194⟩,(R u46 Z2135 46),Z3273,Z4624⟩⟩,⟨⟨⟨(R Z164 u8 8),(R (R Z4883 u8 8) u72 72),(R Z164 u8 8),(R Z164 u8 8)⟩,Z1504,(R (R Z2642 u116 116) u123 123),Z3574⟩,⟨⟨(R (R Z587 u16 16) u44 44),Z5749,(R (R Z587 u16 16) u44 44),(R (R Z587 u16 16) u44 44)⟩,Z1647,Z2862,Z3860⟩,⟨⟨Z1032,Z7044,Z1032,Z1032⟩,(R u101 Z1901 101),(R u121 Z3136 121),Z4324⟩,⟨⟨(R Z1225 u8 8),(R (R Z7683 u52 52) u116 116),(R Z1225 u8 8),(R Z1225 u8 8)⟩,(R u108 Z2256 108),Z3295,Z4712⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4764 u8 8) u72 72),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R Z1354 u82 82) u89 89),(R (R Z7814 u52 52) u116 116),(R (R Z1354 u82 82) u89 89),(R (R Z1354 u82 82) u89 89)⟩,(R u46 Z2345 46),Z3319⟩,⟨⟨(R (R Z322 u5 5) u8 8),Z5179,(R (R Z322 u5 5) u8 8),(R (R Z322 u5 5) u8 8)⟩,Z1540,Z2768,Z3645⟩,⟨⟨(R u77 (R Z668 u69 69) 77),Z6746,(R u77 (R Z668 u69 69) 77),(R u77 (R Z668 u69 69) 77)⟩,(R Z1737 u38 38),(R Z2908 u116 116),(R (R Z4000 u8 8) u72 72)⟩,⟨⟨(R u18 Z1108 18),(R (R Z7234 u52 52) u116 116),(R u18 Z1108 18),(R u18 Z1108 18)⟩,(R u101 Z1987 101),Z3197,Z4460⟩⟩,⟨⟨⟨(R u18 (R u1 Z41 1) 18),(R (R Z4802 u8 8) u72 72),(R u18 (R u1 Z41 1) 18),(R u18 (R u1 Z41 1) 18)⟩,(R u27 Z1395 27),(R u46 Z2449 46),Z3378⟩,⟨⟨Z463,Z5433,Z463,Z463⟩,(R u27 Z1560 27),Z2800,Z3745⟩,⟨⟨(R u77 Z764 77),(R (R Z6852 u52 52) u116 116),(R u77 Z764 77),(R u77 Z764 77)⟩,Z1819,(R u57 Z2952 57),Z4068⟩,⟨⟨Z1148,(R (R (R (R Z7440 u16 16) u52 52) u80 80) u116 116),Z1148,Z1148⟩,(R Z2059 u72 72),(R (R Z3260 u111 111) u123 123),Z4568⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4849 u8 8) u72 72),(R u65 Z116 65),(R u65 Z116 65)⟩,(R u91 Z1428 91),Z2584,Z3508⟩,⟨⟨(R u27 Z518 27),Z5506,(R u27 Z518 27),(R u27 Z518 27)⟩,Z1606,Z2841,Z3817⟩,⟨⟨(R u91 Z970 91),Z6974,(R u91 Z970 91),(R u91 Z970 91)⟩,(R u37 Z1880 37),(R (R (R Z3073 u44 44) u52 52) u59 59),Z4196⟩,⟨⟨(R Z1198 u85 85),(R (R (R (R Z7485 u16 16) u52 52) u80 80) u116 116),(R Z1198 u85 85),(R Z1198 u85 85)⟩,(R u108 Z2159 108),Z3277,Z4652⟩⟩,⟨⟨⟨(R Z189 u72 72),(R (R Z4892 u8 8) u72 72),(R Z189 u72 72),(R Z189 u72 72)⟩,Z1511,Z2700,Z3598⟩,⟨⟨Z593,Z5796,Z593,Z593⟩,(R Z1656 u80 80),Z2873,Z3864⟩,⟨⟨(R (R Z1041 u82 82) u116 116),(R (R (R (R Z7078 u16 16) u52 52) u80 80) u116 116),(R (R Z1041 u82 82) u116 116),(R (R Z1041 u82 82) u116 116)⟩,(R u101 Z1935 101),(R u121 Z3143 121),Z4348⟩,⟨⟨Z1231,(R (R Z7708 u52 52) u116 116),Z1231,Z1231⟩,(R u108 Z2260 108),Z3299,Z4728⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4768 u8 8) u72 72),(R u65 Z25 65),(R u65 Z25 65)⟩,(R (R Z1358 u82 82) u89 89),(R u46 (R (R Z2353 u38 38) u45 45) 46),Z3327⟩,⟨⟨(R (R Z347 u69 69) u72 72),Z5320,(R (R Z347 u69 69) u72 72),(R (R Z347 u69 69) u72 72)⟩,Z1544,(R Z2777 u38 38),Z3666⟩,⟨⟨(R u46 Z689 46),(R (R Z6782 u16 16) u80 80),(R u46 Z689 46),(R u46 Z689 46)⟩,Z1762,(R u121 Z2931 121),(R (R Z4016 u8 8) u72 72)⟩,⟨⟨(R u18 Z1113 18),(R (R Z7268 u52 52) u116 116),(R u18 Z1113 18),(R u18 Z1113 18)⟩,(R u101 Z2000 101),(R Z3207 u110 110),Z4500⟩⟩,⟨⟨⟨(R u18 (R u1 Z45 1) 18),(R (R Z4809 u8 8) u72 72),(R u18 (R u1 Z45 1) 18),(R u18 (R u1 Z45 1) 18)⟩,(R u27 Z1400 27),(R u57 Z2499 57),Z3385⟩,⟨⟨Z478,Z5452,Z478,Z478⟩,(R u27 Z1571 27),Z2804,Z3750⟩,⟨⟨(R u18 Z894 18),(R (R Z6880 u52 52) u116 116),(R u18 Z894 18),(R u18 Z894 18)⟩,Z1845,(R u121 Z2973 121),Z4088⟩,⟨⟨(R u21 Z1162 21),(R (R (R (R Z7449 u16 16) u52 52) u80 80) u116 116),(R u21 Z1162 21),(R u21 Z1162 21)⟩,(R Z2063 u72 72),Z3265,Z4584⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4857 u8 8) u72 72),(R u65 Z126 65),(R u65 Z126 65)⟩,Z1447,(R (R Z2591 u82 82) u116 116),Z3521⟩,⟨⟨(R u91 Z546 91),Z5600,(R u91 Z546 91),(R u91 Z546 91)⟩,(R Z1629 u16 16),Z2853,Z3824⟩,⟨⟨(R u91 Z980 91),(R (R Z6997 u52 52) u116 116),(R u91 Z980 91),(R u91 Z980 91)⟩,(R u101 Z1890 101),(R u108 Z3094 108),Z4276⟩,⟨⟨Z1202,Z7640,Z1202,Z1202⟩,(R u108 Z2198 108),Z3281,Z4672⟩⟩,⟨⟨⟨(R Z193 u72 72),(R (R Z4901 u8 8) u72 72),(R Z193 u72 72),(R Z193 u72 72)⟩,Z1516,(R u37 (R u21 Z2716 21) 37),Z3614⟩,⟨⟨(R u108 Z607 108),Z5855,(R u108 Z607 108),(R u108 Z607 108)⟩,(R u37 (R u1 Z1672 1) 37),(R Z2884 u52 52),Z3875⟩,⟨⟨(R u21 (R u18 Z1096 18) 21),(R (R Z7141 u52 52) u116 116),(R u21 (R u18 Z1096 18) 21),(R u21 (R u18 Z1096 18) 21)⟩,Z1958,Z3155,Z4388⟩,⟨⟨Z1240,(R (R Z7737 u52 52) u116 116),Z1240,Z1240⟩,(R u108 Z2264 108),Z3303,(R (R Z4736 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z4787 u8 8) u72 72),(R u65 Z32 65),(R u65 Z32 65)⟩,(R (R u27 (R Z1377 u25 25) 27) u59 59),(R u47 Z2389 47),Z3351⟩,⟨⟨(R Z352 u69 69),Z5352,(R Z352 u69 69),(R Z352 u69 69)⟩,Z1548,Z2784,Z3690⟩,⟨⟨(R u77 Z703 77),(R (R (R (R Z6789 u16 16) u52 52) u80 80) u116 116),(R u77 Z703 77),(R u77 Z703 77)⟩,Z1787,(R u121 Z2940 121),(R (R Z4032 u8 8) u72 72)⟩,⟨⟨Z1136,(R (R Z7424 u16 16) u80 80),Z1136,Z1136⟩,(R (R Z2034 u8 8) u38 38),Z3211,Z4528⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4826 u8 8) u72 72),(R u65 Z66 65),(R u65 Z66 65)⟩,(R u27 Z1404 27),(R u121 Z2525 121),Z3432⟩,⟨⟨Z501,Z5488,Z501,Z501⟩,(R u91 Z1586 91),Z2813,Z3786⟩,⟨⟨(R u18 (R Z904 u17 17) 18),(R (R Z6934 u16 16) u80 80),(R u18 (R Z904 u17 17) 18),(R u18 (R Z904 u17 17) 18)⟩,Z1851,(R u121 Z2977 121),Z4112⟩,⟨⟨Z1182,(R (R (R (R Z7457 u16 16) u52 52) u80 80) u116 116),Z1182,Z1182⟩,(R u121 Z2106 121),Z3269,Z4600⟩⟩,⟨⟨⟨Z141,(R (R Z4867 u8 8) u72 72),Z141,Z141⟩,(R (R Z1495 u85 85) u89 89),(R (R Z2616 u52 52) u59 59),Z3550⟩,⟨⟨(R u91 Z555 91),Z5696,(R u91 Z555 91),(R u91 Z555 91)⟩,Z1634,Z2857,Z3841⟩,⟨⟨(R u18 Z1001 18),(R (R Z7031 u52 52) u116 116),(R u18 Z1001 18),(R u18 Z1001 18)⟩,(R u101 Z1895 101),(R u57 Z3106 57),Z4300⟩,⟨⟨Z1212,Z7657,Z1212,Z1212⟩,(R u108 Z2251 108),Z3291,Z4688⟩⟩,⟨⟨⟨(R (R (R Z271 u5 5) u8 8) u38 38),Z5073,(R (R (R Z271 u5 5) u8 8) u38 38),(R (R (R Z271 u5 5) u8 8) u38 38)⟩,Z1529,(R u101 Z2738 101),Z3632⟩,⟨⟨(R u77 Z647 77),Z5869,(R u77 Z647 77),(R u77 Z647 77)⟩,(R u101 (R u65 Z1698 65) 101),Z2893,Z3884⟩,⟨⟨(R u21 (R u18 Z1100 18) 21),(R (R Z7190 u16 16) u80 80),(R u21 (R u18 Z1100 18) 21),(R u21 (R u18 Z1100 18) 21)⟩,(R u37 Z1962 37),(R u46 Z3174 46),Z4408⟩,⟨⟨(R Z1250 u72 72),(R (R Z7765 u52 52) u116 116),(R Z1250 u72 72),(R Z1250 u72 72)⟩,(R u108 Z2269 108),Z3307,(R (R Z4752 u8 8) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4759 u8 8) u72 72),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u18 Z1324 18),Z7795,(R u18 Z1324 18),(R u18 Z1324 18)⟩,(R u101 (R u77 Z2322 77) 101),Z3315⟩,⟨⟨(R (R Z297 u69 69) u72 72),Z5118,(R (R Z297 u69 69) u72 72),(R (R Z297 u69 69) u72 72)⟩,Z1537,Z2758,Z3641⟩,⟨⟨(R u77 Z660 77),Z6721,(R u77 Z660 77),(R u77 Z660 77)⟩,(R Z1733 u38 38),Z2901,(R (R Z3988 u8 8) u72 72)⟩,⟨⟨(R u21 Z1105 21),(R (R Z7199 u16 16) u80 80),(R u21 Z1105 21),(R u21 Z1105 21)⟩,(R u47 (R u37 Z1973 37) 47),Z3188,Z4444⟩⟩,⟨⟨⟨(R u18 (R u1 Z38 1) 18),(R (R Z4796 u8 8) u72 72),(R u18 (R u1 Z38 1) 18),(R u18 (R u1 Z38 1) 18)⟩,(R u91 Z1388 91),Z2435,Z3373⟩,⟨⟨(R u77 (R u65 Z450 65) 77),Z5401,(R u77 (R u65 Z450 65) 77),(R u77 (R u65 Z450 65) 77)⟩,(R u27 Z1554 27),Z2794,Z3716⟩,⟨⟨(R u47 Z742 47),(R (R Z6835 u52 52) u116 116),(R u47 Z742 47),(R u47 Z742 47)⟩,Z1815,(R u57 Z2949 57),(R (R Z4048 u8 8) u72 72)⟩,⟨⟨(R Z1145 u85 85),(R (R Z7432 u16 16) u80 80),(R Z1145 u85 85),(R Z1145 u85 85)⟩,Z2051,Z3246,Z4556⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4837 u8 8) u72 72),(R u1 Z92 1),(R u1 Z92 1)⟩,(R u91 Z1425 91),Z2558,Z3491⟩,⟨⟨Z509,Z5503,Z509,Z509⟩,(R u91 Z1597 91),Z2830,Z3813⟩,⟨⟨(R u27 Z954 27),(R (R Z6943 u16 16) u80 80),(R u27 Z954 27),(R u27 Z954 27)⟩,(R u108 Z1862 108),(R u121 Z2982 121),Z4160⟩,⟨⟨(R Z1195 u85 85),(R (R Z7466 u16 16) u80 80),(R Z1195 u85 85),(R Z1195 u85 85)⟩,(R u108 Z2145 108),Z3274,Z4628⟩⟩,⟨⟨⟨Z183,(R (R Z4886 u8 8) u72 72),Z183,Z183⟩,Z1505,(R (R Z2644 u116 116) u123 123),Z3579⟩,⟨⟨(R (R Z588 u16 16) u44 44),Z5750,(R (R Z588 u16 16) u44 44),(R (R Z588 u16 16) u44 44)⟩,Z1650,Z2863,Z3861⟩,⟨⟨(R (R Z1037 u82 82) u116 116),(R (R Z7049 u52 52) u116 116),(R (R Z1037 u82 82) u116 116),(R (R Z1037 u82 82) u116 116)⟩,(R u101 (R Z1904 u69 69) 101),(R u121 Z3137 121),Z4336⟩,⟨⟨(R Z1227 u8 8),(R (R Z7684 u52 52) u116 116),(R Z1227 u8 8),(R Z1227 u8 8)⟩,(R u108 Z2257 108),Z3296,Z4716⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4765 u8 8) u72 72),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z1355 u82 82) u89 89),(R (R Z7849 u52 52) u116 116),(R (R Z1355 u82 82) u89 89),(R (R Z1355 u82 82) u89 89)⟩,(R u46 Z2348 46),Z3321⟩,⟨⟨(R (R Z323 u5 5) u8 8),Z5181,(R (R Z323 u5 5) u8 8),(R (R Z323 u5 5) u8 8)⟩,Z1541,Z2771,Z3661⟩,⟨⟨(R u77 (R Z669 u69 69) 77),(R (R Z6749 u16 16) u80 80),(R u77 (R Z669 u69 69) 77),(R u77 (R Z669 u69 69) 77)⟩,Z1759,(R Z2910 u116 116),(R (R Z4004 u8 8) u72 72)⟩,⟨⟨Z1110,(R (R Z7253 u52 52) u116 116),Z1110,Z1110⟩,(R u101 Z1988 101),Z3199,Z4464⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4803 u8 8) u72 72),(R u1 Z42 1),(R u1 Z42 1)⟩,(R u27 Z1397 27),(R u108 Z2478 108),Z3380⟩,⟨⟨Z471,Z5436,Z471,Z471⟩,(R u27 Z1565 27),Z2801,Z3746⟩,⟨⟨(R (R Z775 u80 80) u111 111),(R (R Z6859 u52 52) u116 116),(R (R Z775 u80 80) u111 111),(R (R Z775 u80 80) u111 111)⟩,Z1822,(R u57 Z2953 57),Z4072⟩,⟨⟨(R u21 Z1151 21),(R (R Z7441 u16 16) u80 80),(R u21 Z1151 21),(R u21 Z1151 21)⟩,(R Z2060 u72 72),(R (R Z3262 u111 111) u123 123),Z4572⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4852 u8 8) u72 72),(R u65 Z117 65),(R u65 Z117 65)⟩,(R u91 Z1429 91),(R Z2588 u116 116),Z3512⟩,⟨⟨(R u27 Z522 27),Z5508,(R u27 Z522 27),(R u27 Z522 27)⟩,Z1621,Z2847,Z3818⟩,⟨⟨(R u91 Z971 91),(R (R Z6978 u52 52) u116 116),(R u91 Z971 91),(R u91 Z971 91)⟩,(R u37 Z1883 37),(R (R Z3074 u52 52) u59 59),Z4228⟩,⟨⟨Z1199,(R (R Z7486 u16 16) u80 80),Z1199,Z1199⟩,(R Z2168 u110 110),Z3278,Z4656⟩⟩,⟨⟨⟨(R Z190 u72 72),(R (R Z4898 u8 8) u72 72),(R Z190 u72 72),(R Z190 u72 72)⟩,Z1512,(R u37 Z2703 37),Z3603⟩,⟨⟨(R u108 Z595 108),Z5803,(R u108 Z595 108),(R u108 Z595 108)⟩,(R Z1657 u80 80),Z2874,Z3866⟩,⟨⟨(R u21 (R (R Z1065 u5 5) u17 17) 21),(R (R Z7114 u52 52) u116 116),(R u21 (R (R Z1065 u5 5) u17 17) 21),(R u21 (R (R Z1065 u5 5) u17 17) 21)⟩,(R u101 Z1937 101),(R u121 Z3144 121),Z4356⟩,⟨⟨Z1232,(R (R Z7727 u52 52) u116 116),Z1232,Z1232⟩,(R u108 Z2261 108),Z3300,Z4732⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4784 u8 8) u72 72),(R u65 Z26 65),(R u65 Z26 65)⟩,(R u27 Z1363 27),(R u46 (R (R Z2354 u38 38) u45 45) 46),Z3337⟩,⟨⟨(R (R Z348 u69 69) u72 72),Z5323,(R (R Z348 u69 69) u72 72),(R (R Z348 u69 69) u72 72)⟩,Z1545,(R Z2778 u38 38),Z3668⟩,⟨⟨(R u46 Z690 46),(R (R Z6783 u16 16) u80 80),(R u46 Z690 46),(R u46 Z690 46)⟩,Z1763,(R u121 Z2932 121),(R (R Z4020 u8 8) u72 72)⟩,⟨⟨(R u18 Z1114 18),(R (R Z7287 u52 52) u116 116),(R u18 Z1114 18),(R u18 Z1114 18)⟩,Z2011,(R Z3208 u110 110),Z4516⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4810 u8 8) u72 72),(R u65 Z62 65),(R u65 Z62 65)⟩,(R u27 Z1401 27),(R u121 Z2516 121),Z3388⟩,⟨⟨Z488,Z5457,Z488,Z488⟩,(R u91 Z1580 91),Z2805,Z3752⟩,⟨⟨(R u18 Z896 18),(R (R Z6897 u52 52) u116 116),(R u18 Z896 18),(R u18 Z896 18)⟩,(R u108 Z1846 108),(R u121 Z2974 121),Z4096⟩,⟨⟨(R u21 Z1164 21),(R (R Z7450 u16 16) u80 80),(R u21 Z1164 21),(R u21 Z1164 21)⟩,(R u57 Z2067 57),Z3266,Z4588⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4858 u8 8) u72 72),(R u65 Z127 65),(R u65 Z127 65)⟩,(R (R Z1470 u13 13) u25 25),(R Z2592 u82 82),Z3524⟩,⟨⟨(R u91 Z548 91),Z5606,(R u91 Z548 91),(R u91 Z548 91)⟩,(R Z1630 u16 16),Z2854,Z3829⟩,⟨⟨Z985,(R (R Z7005 u52 52) u116 116),Z985,Z985⟩,(R u101 Z1891 101),(R u108 Z3097 108),Z4280⟩,⟨⟨Z1206,(R (R Z7648 u52 52) u116 116),Z1206,Z1206⟩,(R u108 Z2205 108),Z3282,Z4676⟩⟩,⟨⟨⟨Z247,(R (R Z4902 u8 8) u72 72),Z247,Z247⟩,Z1518,(R u101 Z2729 101),Z3616⟩,⟨⟨(R u108 Z611 108),Z5858,(R u108 Z611 108),(R u108 Z611 108)⟩,(R u37 (R u1 Z1677 1) 37),Z2887,Z3880⟩,⟨⟨(R u21 Z1097 21),(R (R Z7167 u52 52) u116 116),(R u21 Z1097 21),(R u21 Z1097 21)⟩,(R u37 Z1959 37),Z3158,Z4396⟩,⟨⟨Z1242,(R (R Z7744 u52 52) u116 116),Z1242,Z1242⟩,(R u108 Z2266 108),Z3304,(R (R Z4740 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R Z4788 u8 8) u72 72),(R u65 Z33 65),(R u65 Z33 65)⟩,(R u91 Z1379 91),(R u47 Z2392 47),Z3352⟩,⟨⟨(R u1 Z408 1),Z5366,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1549,Z2786,Z3691⟩,⟨⟨(R u77 Z705 77),(R (R Z6790 u16 16) u80 80),(R u77 Z705 77),(R u77 Z705 77)⟩,Z1788,(R (R u121 (R Z2945 u89 89) 121) u123 123),(R (R Z4035 u8 8) u72 72)⟩,⟨⟨Z1137,(R (R Z7425 u16 16) u80 80),Z1137,Z1137⟩,(R (R Z2035 u8 8) u38 38),(R u47 Z3219 47),Z4532⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4827 u8 8) u72 72),(R u65 Z68 65),(R u65 Z68 65)⟩,(R u91 Z1421 91),(R u121 Z2529 121),Z3437⟩,⟨⟨Z504,Z5492,Z504,Z504⟩,(R u91 Z1590 91),Z2815,Z3787⟩,⟨⟨(R u18 (R Z906 u17 17) 18),(R (R Z6935 u16 16) u80 80),(R u18 (R Z906 u17 17) 18),(R u18 (R Z906 u17 17) 18)⟩,(R u108 Z1853 108),(R u121 Z2978 121),Z4116⟩,⟨⟨Z1183,(R (R Z7459 u16 16) u80 80),Z1183,Z1183⟩,Z2112,Z3270,Z4608⟩⟩,⟨⟨⟨Z161,(R (R Z4869 u8 8) u72 72),Z161,Z161⟩,Z1500,Z2632,Z3563⟩,⟨⟨(R u91 Z557 91),Z5741,(R u91 Z557 91),(R u91 Z557 91)⟩,Z1636,Z2858,Z3854⟩,⟨⟨(R u18 Z1003 18),(R (R Z7032 u52 52) u116 116),(R u18 Z1003 18),(R u18 Z1003 18)⟩,(R u101 Z1896 101),(R u57 Z3112 57),Z4308⟩,⟨⟨Z1216,(R (R Z7663 u52 52) u116 116),Z1216,Z1216⟩,(R u108 Z2253 108),Z3292,Z4692⟩⟩,⟨⟨⟨(R (R Z272 u5 5) u38 38),Z5075,(R (R Z272 u5 5) u38 38),(R (R Z272 u5 5) u38 38)⟩,Z1530,(R u101 Z2740 101),Z3633⟩,⟨⟨(R u77 Z648 77),Z5870,(R u77 Z648 77),(R u77 Z648 77)⟩,(R u101 (R u65 Z1703 65) 101),Z2894,(R (R Z3976 u8 8) u72 72)⟩,⟨⟨(R u21 (R u18 Z1101 18) 21),(R (R Z7191 u16 16) u80 80),(R u21 (R u18 Z1101 18) 21),(R u21 (R u18 Z1101 18) 21)⟩,(R u47 (R u37 Z1969 37) 47),(R u46 Z3175 46),Z4424⟩,⟨⟨(R Z1251 u72 72),(R (R Z7772 u52 52) u116 116),(R Z1251 u72 72),(R Z1251 u72 72)⟩,(R u108 Z2271 108),Z3308,(R (R Z4753 u8 8) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R (R Z4761 u8 8) u72 72),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R Z1330 u25 25),(R (R Z7812 u52 52) u116 116),(R Z1330 u25 25),(R Z1330 u25 25)⟩,(R u46 Z2341 46),Z3316⟩,⟨⟨(R Z298 u69 69),Z5159,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1538,Z2764,Z3642⟩,⟨⟨(R u77 (R Z665 u69 69) 77),(R (R Z6727 u52 52) u116 116),(R u77 (R Z665 u69 69) 77),(R u77 (R Z665 u69 69) 77)⟩,(R Z1734 u38 38),Z2905,(R (R Z3992 u8 8) u72 72)⟩,⟨⟨(R u18 Z1106 18),(R (R Z7200 u16 16) u80 80),(R u18 Z1106 18),(R u18 Z1106 18)⟩,(R u37 Z1974 37),Z3193,Z4448⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4797 u8 8) u72 72),(R u1 Z39 1),(R u1 Z39 1)⟩,(R u91 Z1390 91),(R u47 (R u46 Z2437 46) 47),Z3375⟩,⟨⟨Z459,Z5431,Z459,Z459⟩,(R u27 Z1558 27),Z2796,Z3742⟩,⟨⟨(R u47 Z744 47),(R (R Z6844 u52 52) u116 116),(R u47 Z744 47),(R u47 Z744 47)⟩,Z1817,(R u57 Z2950 57),Z4052⟩,⟨⟨(R (R Z1146 u82 82) u85 85),(R (R Z7434 u16 16) u80 80),(R (R Z1146 u82 82) u85 85),(R (R Z1146 u82 82) u85 85)⟩,Z2054,(R (R Z3258 u111 111) u123 123),Z4560⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z4838 u8 8) u72 72),(R u1 Z101 1),(R u1 Z101 1)⟩,(R u91 Z1426 91),(R u18 Z2560 18),Z3495⟩,⟨⟨Z510,Z5504,Z510,Z510⟩,(R u91 Z1598 91),Z2837,Z3814⟩,⟨⟨(R u91 Z964 91),(R (R Z6944 u16 16) u80 80),(R u91 Z964 91),(R u91 Z964 91)⟩,(R Z1867 u116 116),Z2998,Z4164⟩,⟨⟨(R Z1196 u85 85),(R (R (R (R Z7483 u16 16) u52 52) u80 80) u116 116),(R Z1196 u85 85),(R Z1196 u85 85)⟩,(R u108 Z2157 108),Z3275,Z4636⟩⟩,⟨⟨⟨Z187,(R (R Z4887 u8 8) u72 72),Z187,Z187⟩,Z1507,(R (R Z2645 u116 116) u123 123),Z3589⟩,⟨⟨(R Z589 u44 44),Z5751,(R Z589 u44 44),(R Z589 u44 44)⟩,(R Z1653 u80 80),Z2867,Z3862⟩,⟨⟨(R (R Z1038 u82 82) u116 116),(R (R Z7072 u16 16) u80 80),(R (R Z1038 u82 82) u116 116),(R (R Z1038 u82 82) u116 116)⟩,(R u101 Z1932 101),(R u121 Z3138 121),Z4340⟩,⟨⟨Z1228,(R (R Z7693 u52 52) u116 116),Z1228,Z1228⟩,(R u108 Z2258 108),Z3297,Z4720⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4766 u8 8) u72 72),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1356 u89 89),(R (R Z7851 u52 52) u116 116),(R Z1356 u89 89),(R Z1356 u89 89)⟩,(R u46 (R (R Z2350 u38 38) u45 45) 46),Z3322⟩,⟨⟨(R Z326 u5 5),Z5236,(R Z326 u5 5),(R Z326 u5 5)⟩,Z1542,(R Z2774 u38 38),Z3663⟩,⟨⟨(R u77 (R Z670 u69 69) 77),(R (R Z6760 u52 52) u116 116),(R u77 (R Z670 u69 69) 77),(R u77 (R Z670 u69 69) 77)⟩,Z1760,(R u57 Z2923 57),(R (R Z4008 u8 8) u72 72)⟩,⟨⟨Z1111,(R (R Z7261 u52 52) u116 116),Z1111,Z1111⟩,(R u101 Z1996 101),Z3202,Z4468⟩⟩,⟨⟨⟨(R u18 (R u1 Z43 1) 18),(R (R Z4804 u8 8) u72 72),(R u18 (R u1 Z43 1) 18),(R u18 (R u1 Z43 1) 18)⟩,(R u27 Z1398 27),(R (R (R Z2485 u80 80) u110 110) u111 111),Z3382⟩,⟨⟨Z472,Z5441,Z472,Z472⟩,(R u27 Z1566 27),Z2802,Z3747⟩,⟨⟨(R u65 Z872 65),(R (R Z6878 u52 52) u116 116),(R u65 Z872 65),(R u65 Z872 65)⟩,Z1825,(R u57 Z2954 57),Z4080⟩,⟨⟨(R u21 Z1152 21),(R (R Z7444 u16 16) u80 80),(R u21 Z1152 21),(R u21 Z1152 21)⟩,(R Z2061 u72 72),(R (R Z3263 u111 111) u123 123),Z4576⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4855 u8 8) u72 72),(R u65 Z118 65),(R u65 Z118 65)⟩,(R u91 Z1430 91),(R (R Z2589 u82 82) u116 116),Z3517⟩,⟨⟨(R u27 Z531 27),Z5587,(R u27 Z531 27),(R u27 Z531 27)⟩,(R Z1627 u16 16),Z2850,Z3820⟩,⟨⟨(R u91 Z973 91),Z6979,(R u91 Z973 91),(R u91 Z973 91)⟩,(R (R (R u37 (R Z1888 u5 5) 37) u38 38) u45 45),(R (R (R Z3076 u44 44) u52 52) u59 59),Z4232⟩,⟨⟨(R Z1200 u85 85),(R (R Z7487 u16 16) u80 80),(R Z1200 u85 85),(R Z1200 u85 85)⟩,Z2170,Z3279,Z4660⟩⟩,⟨⟨⟨Z191,(R (R Z4899 u8 8) u72 72),Z191,Z191⟩,Z1513,(R u37 Z2708 37),Z3604⟩,⟨⟨(R u108 Z600 108),Z5805,(R u108 Z600 108),(R u108 Z600 108)⟩,(R Z1658 u80 80),Z2875,Z3868⟩,⟨⟨(R u21 (R (R Z1067 u5 5) u17 17) 21),(R (R Z7124 u52 52) u116 116),(R u21 (R (R Z1067 u5 5) u17 17) 21),(R u21 (R (R Z1067 u5 5) u17 17) 21)⟩,(R u101 Z1938 101),(R u121 Z3149 121),Z4360⟩,⟨⟨Z1234,(R (R Z7728 u52 52) u116 116),Z1234,Z1234⟩,(R u108 Z2262 108),Z3301,(R (R Z4733 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4785 u8 8) u72 72),(R u65 Z27 65),(R u65 Z27 65)⟩,(R u27 Z1365 27),(R u46 (R Z2355 u38 38) 46),Z3339⟩,⟨⟨(R (R Z349 u69 69) u72 72),Z5341,(R (R Z349 u69 69) u72 72),(R (R Z349 u69 69) u72 72)⟩,Z1546,(R Z2779 u38 38),Z3670⟩,⟨⟨(R u46 Z691 46),(R (R Z6784 u16 16) u80 80),(R u46 Z691 46),(R u46 Z691 46)⟩,Z1765,(R u121 Z2933 121),(R (R Z4024 u8 8) u72 72)⟩,⟨⟨Z1115,(R (R Z7288 u52 52) u116 116),Z1115,Z1115⟩,(R Z2032 u38 38),(R Z3209 u110 110),Z4520⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4811 u8 8) u72 72),(R u65 Z63 65),(R u65 Z63 65)⟩,(R u27 Z1402 27),(R u121 Z2519 121),Z3390⟩,⟨⟨Z497,Z5462,Z497,Z497⟩,(R u91 Z1584 91),Z2806,Z3756⟩,⟨⟨(R u18 Z898 18),(R (R Z6902 u16 16) u80 80),(R u18 Z898 18),(R u18 Z898 18)⟩,Z1848,(R u121 Z2975 121),Z4100⟩,⟨⟨Z1180,(R (R Z7451 u16 16) u80 80),Z1180,Z1180⟩,(R u121 Z2093 121),Z3267,Z4592⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4865 u8 8) u72 72),(R u65 Z129 65),(R u65 Z129 65)⟩,(R u77 Z1476 77),(R (R Z2593 u82 82) u116 116),Z3525⟩,⟨⟨(R u91 Z550 91),Z5607,(R u91 Z550 91),(R u91 Z550 91)⟩,(R Z1631 u16 16),Z2855,Z3830⟩,⟨⟨Z989,(R (R Z7012 u52 52) u116 116),Z989,Z989⟩,(R u101 Z1892 101),(R (R Z3100 u116 116) u123 123),Z4288⟩,⟨⟨Z1208,Z7649,Z1208,Z1208⟩,(R (R Z2222 u111 111) u123 123),Z3283,Z4680⟩⟩,⟨⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),(R (R Z4903 u8 8) u72 72),(R (R (R Z269 u5 5) u8 8) u38 38),(R (R (R Z269 u5 5) u8 8) u38 38)⟩,Z1526,(R u101 Z2732 101),Z3619⟩,⟨⟨(R Z612 u80 80),Z5860,(R Z612 u80 80),(R Z612 u80 80)⟩,(R u37 (R u1 Z1678 1) 37),Z2888,Z3881⟩,⟨⟨(R u21 Z1098 21),(R (R Z7168 u52 52) u116 116),(R u21 Z1098 21),(R u21 Z1098 21)⟩,(R u47 (R u37 Z1960 37) 47),(R u46 Z3166 46),Z4400⟩,⟨⟨Z1245,(R (R Z7763 u52 52) u116 116),Z1245,Z1245⟩,(R u108 Z2267 108),Z3305,(R (R Z4749 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R (R Z4792 u8 8) u72 72),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u91 Z1380 91),(R u47 Z2401 47),Z3353⟩,⟨⟨(R (R Z429 u13 13) u25 25),Z5371,(R (R Z429 u13 13) u25 25),(R (R Z429 u13 13) u25 25)⟩,Z1550,Z2788,Z3692⟩,⟨⟨Z714,(R (R Z6791 u16 16) u80 80),Z714,Z714⟩,Z1812,Z2946,(R (R Z4036 u8 8) u72 72)⟩,⟨⟨Z1141,(R (R Z7426 u16 16) u80 80),Z1141,Z1141⟩,(R (R Z2037 u8 8) u38 38),(R Z3233 u59 59),Z4544⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4828 u8 8) u72 72),(R u65 Z70 65),(R u65 Z70 65)⟩,(R u91 Z1422 91),Z2537,Z3439⟩,⟨⟨Z506,Z5493,Z506,Z506⟩,(R u91 Z1591 91),Z2819,Z3792⟩,⟨⟨(R u18 (R Z908 u17 17) 18),(R (R Z6936 u16 16) u80 80),(R u18 (R Z908 u17 17) 18),(R u18 (R Z908 u17 17) 18)⟩,(R u108 Z1855 108),(R u121 Z2979 121),Z4120⟩,⟨⟨Z1184,(R (R Z7460 u16 16) u80 80),Z1184,Z1184⟩,Z2117,Z3271,Z4616⟩⟩,⟨⟨⟨(R Z162 u8 8),(R (R Z4874 u8 8) u72 72),(R Z162 u8 8),(R Z162 u8 8)⟩,Z1501,Z2639,Z3564⟩,⟨⟨(R u91 Z558 91),Z5747,(R u91 Z558 91),(R u91 Z558 91)⟩,Z1641,Z2859,Z3858⟩,⟨⟨(R Z1014 u52 52),(R (R Z7033 u52 52) u116 116),(R Z1014 u52 52),(R Z1014 u52 52)⟩,(R u101 Z1898 101),(R u57 Z3118 57),Z4316⟩,⟨⟨Z1219,Z7664,Z1219,Z1219⟩,(R u108 Z2254 108),Z3293,Z4696⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u72 72),Z5079,(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,Z1531,(R Z2748 u85 85),Z3635⟩,⟨⟨(R u77 Z651 77),Z5871,(R u77 Z651 77),(R u77 Z651 77)⟩,(R u101 (R u65 Z1704 65) 101),Z2895,(R (R Z3980 u8 8) u72 72)⟩,⟨⟨(R u21 (R u18 Z1102 18) 21),(R (R Z7192 u16 16) u80 80),(R u21 (R u18 Z1102 18) 21),(R u21 (R u18 Z1102 18) 21)⟩,(R u37 Z1970 37),(R u46 Z3178 46),Z4428⟩,⟨⟨(R Z1252 u72 72),(R (R Z7791 u52 52) u116 116),(R Z1252 u72 72),(R Z1252 u72 72)⟩,(R u108 Z2273 108),Z3310,(R (R Z4755 u8 8) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u17 17),(R (R Z4762 u8 8) u72 72),(R (R (R u1 Z18 1) u5 5) u17 17),(R (R (R u1 Z18 1) u5 5) u17 17)⟩,⟨Z1345,(R (R Z7813 u52 52) u116 116),Z1345,Z1345⟩,(R u46 Z2342 46),Z3317⟩,⟨⟨Z300,Z5172,Z300,Z300⟩,Z1539,Z2766,Z3644⟩,⟨⟨(R u77 (R Z666 u69 69) 77),(R (R Z6744 u52 52) u116 116),(R u77 (R Z666 u69 69) 77),(R u77 (R Z666 u69 69) 77)⟩,(R Z1735 u38 38),(R Z2907 u116 116),(R (R Z3996 u8 8) u72 72)⟩,⟨⟨(R u18 Z1107 18),(R (R Z7201 u16 16) u80 80),(R u18 Z1107 18),(R u18 Z1107 18)⟩,(R u101 Z1985 101),Z3195,Z4456⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4798 u8 8) u72 72),(R u1 Z40 1),(R u1 Z40 1)⟩,(R (R u91 (R Z1393 u89 89) 91) u123 123),(R u47 (R u46 Z2438 46) 47),Z3376⟩,⟨⟨Z462,Z5432,Z462,Z462⟩,(R u27 Z1559 27),Z2797,Z3743⟩,⟨⟨(R u77 Z761 77),Z6846,(R u77 Z761 77),(R u77 Z761 77)⟩,Z1818,(R u57 Z2951 57),Z4064⟩,⟨⟨(R Z1147 u82 82),(R (R Z7435 u16 16) u80 80),(R Z1147 u82 82),(R Z1147 u82 82)⟩,Z2058,(R Z3259 u123 123),Z4564⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4847 u8 8) u72 72),(R u65 Z115 65),(R u65 Z115 65)⟩,(R u91 Z1427 91),Z2573,Z3496⟩,⟨⟨Z511,Z5505,Z511,Z511⟩,Z1603,Z2839,Z3816⟩,⟨⟨(R u91 Z967 91),(R (R Z6945 u16 16) u80 80),(R u91 Z967 91),(R u91 Z967 91)⟩,(R u37 Z1878 37),Z3052,Z4180⟩,⟨⟨(R Z1197 u85 85),(R (R (R (R Z7484 u16 16) u52 52) u80 80) u116 116),(R Z1197 u85 85),(R Z1197 u85 85)⟩,(R u108 Z2158 108),Z3276,Z4644⟩⟩,⟨⟨⟨(R Z188 u72 72),(R (R Z4888 u8 8) u72 72),(R Z188 u72 72),(R Z188 u72 72)⟩,Z1509,(R Z2646 u123 123),Z3596⟩,⟨⟨(R (R Z591 u16 16) u44 44),Z5752,(R (R Z591 u16 16) u44 44),(R (R Z591 u16 16) u44 44)⟩,(R Z1655 u80 80),Z2869,Z3863⟩,⟨⟨(R (R Z1039 u82 82) u116 116),(R (R Z7073 u16 16) u80 80),(R (R Z1039 u82 82) u116 116),(R (R Z1039 u82 82) u116 116)⟩,(R u101 Z1934 101),(R u121 Z3142 121),Z4344⟩,⟨⟨Z1229,(R (R Z7701 u52 52) u116 116),Z1229,Z1229⟩,(R u108 Z2259 108),Z3298,Z4724⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4767 u8 8) u72 72),(R u65 Z23 65),(R u65 Z23 65)⟩,(R (R Z1357 u82 82) u89 89),(R u46 (R (R Z2351 u38 38) u45 45) 46),Z3326⟩,⟨⟨Z343,Z5317,Z343,Z343⟩,Z1543,(R Z2776 u38 38),Z3665⟩,⟨⟨Z671,(R (R Z6781 u16 16) u80 80),Z671,Z671⟩,Z1761,(R (R u57 (R Z2929 u25 25) 57) u59 59),(R (R Z4012 u8 8) u72 72)⟩,⟨⟨(R u18 Z1112 18),Z7264,(R u18 Z1112 18),(R u18 Z1112 18)⟩,(R u101 Z1997 101),(R Z3205 u110 110),Z4472⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4806 u8 8) u72 72),(R u1 Z44 1),(R u1 Z44 1)⟩,(R u27 Z1399 27),(R u57 Z2490 57),Z3384⟩,⟨⟨Z475,Z5443,Z475,Z475⟩,(R u27 Z1570 27),Z2803,Z3749⟩,⟨⟨(R (R (R Z878 u82 82) u85 85) u89 89),(R (R Z6879 u52 52) u116 116),(R (R (R Z878 u82 82) u85 85) u89 89),(R (R (R Z878 u82 82) u85 85) u89 89)⟩,Z1831,(R u57 Z2955 57),Z4084⟩,⟨⟨Z1158,(R (R Z7445 u16 16) u80 80),Z1158,Z1158⟩,(R Z2062 u72 72),Z3264,Z4580⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4856 u8 8) u72 72),(R u65 Z125 65),(R u65 Z125 65)⟩,Z1446,(R (R Z2590 u82 82) u116 116),Z3519⟩,⟨⟨(R u91 Z544 91),Z5596,(R u91 Z544 91),(R u91 Z544 91)⟩,Z1628,Z2852,Z3823⟩,⟨⟨(R u91 Z977 91),(R (R Z6988 u52 52) u116 116),(R u91 Z977 91),(R u91 Z977 91)⟩,(R u101 Z1889 101),(R (R (R Z3077 u44 44) u52 52) u59 59),Z4240⟩,⟨⟨Z1201,(R (R Z7639 u52 52) u116 116),Z1201,Z1201⟩,(R (R Z2194 u44 44) u59 59),Z3280,Z4668⟩⟩,⟨⟨⟨(R Z192 u72 72),(R (R Z4900 u8 8) u72 72),(R Z192 u72 72),(R Z192 u72 72)⟩,Z1515,(R u37 (R u21 Z2710 21) 37),Z3613⟩,⟨⟨(R u108 Z606 108),Z5841,(R u108 Z606 108),(R u108 Z606 108)⟩,(R u37 (R u1 Z1666 1) 37),Z2879,Z3873⟩,⟨⟨Z1095,(R (R Z7133 u52 52) u116 116),Z1095,Z1095⟩,(R u101 Z1941 101),(R u121 Z3150 121),Z4372⟩,⟨⟨Z1236,(R (R Z7729 u52 52) u116 116),Z1236,Z1236⟩,(R u108 Z2263 108),Z3302,(R (R Z4735 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z4786 u8 8) u72 72),(R u65 Z31 65),(R u65 Z31 65)⟩,(R u27 Z1372 27),(R u47 Z2388 47),Z3341⟩,⟨⟨(R (R Z350 u69 69) u72 72),Z5345,(R (R Z350 u69 69) u72 72),(R (R Z350 u69 69) u72 72)⟩,Z1547,Z2783,Z3689⟩,⟨⟨(R u77 Z702 77),(R (R Z6785 u16 16) u80 80),(R u77 Z702 77),(R u77 Z702 77)⟩,Z1773,(R u121 Z2939 121),(R (R Z4028 u8 8) u72 72)⟩,⟨⟨Z1135,(R (R Z7289 u52 52) u116 116),Z1135,Z1135⟩,(R (R Z2033 u8 8) u38 38),(R Z3210 u110 110),Z4524⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4812 u8 8) u72 72),(R u65 Z65 65),(R u65 Z65 65)⟩,(R u27 Z1403 27),(R u121 Z2523 121),Z3403⟩,⟨⟨Z499,Z5480,Z499,Z499⟩,(R u91 Z1585 91),Z2811,Z3784⟩,⟨⟨(R u18 Z901 18),(R (R Z6913 u52 52) u116 116),(R u18 Z901 18),(R u18 Z901 18)⟩,(R u108 Z1849 108),(R u121 Z2976 121),Z4108⟩,⟨⟨Z1181,(R (R Z7452 u16 16) u80 80),Z1181,Z1181⟩,(R u121 Z2102 121),Z3268,Z4596⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4866 u8 8) u72 72),(R u65 Z130 65),(R u65 Z130 65)⟩,(R u77 Z1483 77),Z2594,Z3545⟩,⟨⟨(R u91 Z554 91),Z5661,(R u91 Z554 91),(R u91 Z554 91)⟩,(R Z1632 u16 16),Z2856,Z3835⟩,⟨⟨(R u18 Z992 18),Z7013,(R u18 Z992 18),(R u18 Z992 18)⟩,(R u101 Z1894 101),Z3105,Z4292⟩,⟨⟨Z1210,(R (R Z7656 u52 52) u116 116),Z1210,Z1210⟩,(R u108 Z2250 108),Z3284,Z4684⟩⟩,⟨⟨⟨(R (R (R Z270 u5 5) u8 8) u38 38),Z4965,(R (R (R Z270 u5 5) u8 8) u38 38),(R (R (R Z270 u5 5) u8 8) u38 38)⟩,Z1527,(R u101 Z2734 101),Z3620⟩,⟨⟨(R u77 Z645 77),Z5862,(R u77 Z645 77),(R u77 Z645 77)⟩,(R u101 (R u65 Z1692 65) 101),Z2889,Z3883⟩,⟨⟨(R u21 Z1099 21),(R (R Z7169 u52 52) u116 116),(R u21 Z1099 21),(R u21 Z1099 21)⟩,(R u37 Z1961 37),(R u46 Z3172 46),Z4404⟩,⟨⟨Z1249,(R (R Z7764 u52 52) u116 116),Z1249,Z1249⟩,(R u108 Z2268 108),Z3306,(R (R Z4750 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R Z4793 u8 8) u72 72),(R u1 Z36 1),(R u1 Z36 1)⟩,(R u91 Z1381 91),(R u47 (R Z2404 u45 45) 47),Z3359⟩,⟨⟨(R u65 Z434 65),Z5383,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1551,Z2790,Z3694⟩,⟨⟨(R (R Z723 u80 80) u110 110),(R (R Z6792 u16 16) u80 80),(R (R Z723 u80 80) u110 110),(R (R Z723 u80 80) u110 110)⟩,Z1813,(R u57 Z2947 57),(R (R Z4040 u8 8) u72 72)⟩,⟨⟨(R (R Z1143 u82 82) u85 85),(R (R (R (R Z7430 u16 16) u52 52) u80 80) u116 116),(R (R Z1143 u82 82) u85 85),(R (R Z1143 u82 82) u85 85)⟩,Z2048,Z3239,Z4548⟩⟩,⟨⟨⟨(R Z87 u82 82),(R (R Z4831 u8 8) u72 72),(R Z87 u82 82),(R Z87 u82 82)⟩,(R u91 Z1423 91),Z2541,Z3488⟩,⟨⟨Z507,Z5497,Z507,Z507⟩,(R u91 Z1592 91),Z2824,Z3810⟩,⟨⟨(R u27 Z941 27),(R (R Z6938 u16 16) u80 80),(R u27 Z941 27),(R u27 Z941 27)⟩,Z1857,(R u121 Z2980 121),Z4127⟩,⟨⟨Z1193,(R (R (R (R Z7464 u16 16) u52 52) u80 80) u116 116),Z1193,Z1193⟩,(R u46 Z2122 46),Z3272,Z4620⟩⟩,⟨⟨⟨(R Z163 u8 8),(R (R Z4875 u8 8) u72 72),(R Z163 u8 8),(R Z163 u8 8)⟩,Z1502,(R (R Z2641 u116 116) u123 123),Z3572⟩,⟨⟨Z565,Z5748,Z565,Z565⟩,Z1643,Z2861,Z3859⟩,⟨⟨Z1021,(R (R Z7038 u16 16) u80 80),Z1021,Z1021⟩,(R u101 Z1899 101),(R u121 Z3132 121),Z4320⟩,⟨⟨(R Z1224 u8 8),(R (R Z7682 u52 52) u116 116),(R Z1224 u8 8),(R Z1224 u8 8)⟩,(R u108 Z2255 108),Z3294,Z4704⟩⟩,⟨⟨⟨(R (R Z295 u69 69) u72 72),Z5081,(R (R Z295 u69 69) u72 72),(R (R Z295 u69 69) u72 72)⟩,Z1534,Z2753,Z3637⟩,⟨⟨(R u77 Z654 77),Z5872,(R u77 Z654 77),(R u77 Z654 77)⟩,Z1712,Z2899,(R (R Z3984 u8 8) u72 72)⟩,⟨⟨(R u21 Z1103 21),(R (R Z7194 u16 16) u80 80),(R u21 Z1103 21),(R u21 Z1103 21)⟩,(R u37 Z1971 37),Z3180,Z4432⟩,⟨⟨(R Z1253 u72 72),(R (R Z7792 u52 52) u116 116),(R Z1253 u72 72),(R Z1253 u72 72)⟩,(R u108 Z2275 108),Z3312,(R (R Z4757 u8 8) u72 72)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18308 ok18308)
