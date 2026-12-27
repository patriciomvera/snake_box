import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1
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
private def s17668 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1035953271707844708) (lf 57349) (lf 57349)) (node (lf 101716168319113) (lf 140748226822176) (lf 101716168319113) (lf 101716168319113)) (lf 16846119067) (lf 3195163)) (node (node (lf 1206988891270258698) (lf 131956697333860) (lf 1206988891270258698) (lf 1206988891270258698)) (lf 1396149973103722518) (lf 1099008066820014244) (lf 3424613)) (node (node (lf 828750302635278472) (lf 1080980471284400186) (lf 828750302635278472) (lf 828750302635278472)) (lf 12953575583) (lf 2007267) (lf 878307490654584856)) (node (node (lf 106113677910169) (lf 129751768203276) (lf 106113677910169) (lf 106113677910169)) (lf 1053962173398220994) (lf 1153061709118554302) (lf 1035935128356700206))) (node (node (node (lf 873787397950718084) (lf 131951597060120) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 26941189316623) (lf 140753327095916) (lf 26941189316623) (lf 26941189316623)) (lf 140202833862871) (lf 3473717)) (node (node (lf 927837191354318991) (lf 900805692213264412) (lf 927837191354318991) (lf 927837191354318991)) (lf 8120639529) (lf 16040960235) (lf 3391859)) (node (node (lf 88521223397517) (lf 90169080578056) (lf 88521223397517) (lf 88521223397517)) (lf 11806492703664302850080) (lf 16980582645) (lf 954870333855924252)) (node (node (lf 8265006124671624773776) (lf 129751902421006) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 8043744303020015894674) (lf 141304359002305) (lf 963877535123947578))) (node (node (node (lf 1543626759) (lf 963857191340261406) (lf 1543626759) (lf 1543626759)) (lf 12819226767) (lf 8657838113) (lf 3522881)) (node (node (lf 1204243) (lf 1080980469271134236) (lf 1204243) (lf 1204243)) (lf 1564859) (lf 1135039063399416036) (lf 3539325)) (node (node (lf 105014166282395) (lf 107761266884616) (lf 105014166282395) (lf 105014166282395)) (lf 55531042054213) (lf 17249018101) (lf 1135014319085289502)) (node (node (lf 125906229436579) (lf 130852890460196) (lf 125906229436579) (lf 125906229436579)) (lf 14430150857) (lf 9482770506747171569856) (lf 954873085252239432))) (node (node (node (lf 92919001391241) (lf 131954818285640) (lf 92919001391241) (lf 92919001391241)) (lf 106114751733905) (lf 64328745918501) (lf 3391829)) (node (node (lf 14429708439) (lf 1080980469405351966) (lf 14429708439) (lf 14429708439)) (lf 138551351525556) (lf 9372026984762365821102) (lf 116561319952468)) (node (node (lf 8191210140627843072142) (lf 1146892) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 4899512329) (lf 8658067565) (lf 107215269134380)) (node (node (lf 11745419399) (lf 96767358402586) (lf 11745419399) (lf 11745419399)) (lf 16711950489) (lf 3244301) (lf 1117009268907638868)))) (node (node (node (node (lf 286739) (lf 1144039662764933220) (lf 286739) (lf 286739)) (node (lf 828759099802173576) (lf 122057602613296) (lf 828759099802173576) (lf 828759099802173576)) (lf 6510256157) (lf 3490079)) (node (node (lf 112160656195725) (lf 9150395792063801491480) (lf 112160656195725) (lf 112160656195725)) (lf 1564839) (lf 1612349146651181094) (lf 3408231)) (node (node (lf 85232590957989897477251082) (lf 1080989269122383956) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (lf 17114325179) (lf 137455329886418) (lf 1026927927625547800)) (node (node (lf 123708011454623) (lf 90169483231246) (lf 123708011454623) (lf 123708011454623)) (lf 16040845519) (lf 2105473) (lf 1144021519413788718))) (node (node (node (lf 2483134469) (lf 783712106733486108) (lf 2483134469) (lf 2483134469)) (lf 61026049777679) (lf 8265145767599913156766) (lf 3473719)) (node (node (lf 97316511015053) (lf 1116978477548273692) (lf 97316511015053) (lf 97316511015053)) (lf 12416622745) (lf 16846282987) (lf 3375481)) (node (node (lf 1302559) (lf 1114120) (lf 1302559) (lf 1302559)) (lf 106115691323553) (lf 16980549861) (lf 1116999920441557020)) (node (node (lf 11208532131) (lf 90170288537626) (lf 11208532131) (lf 11208532131)) (lf 1531287650685304900) (lf 141304358904001) (lf 1135014320964337722))) (node (node (node (lf 11208302727) (lf 1144001176435408926) (lf 11208302727) (lf 11208302727)) (lf 1450033) (lf 17248821409) (lf 3227973)) (node (node (lf 10403111059) (lf 8412724189696705167388) (lf 10403111059) (lf 10403111059)) (lf 16845856923) (lf 1135039063399366860) (lf 3506559)) (node (node (lf 105014166282383) (lf 8781650052977196253192) (lf 105014166282383) (lf 105014166282383)) (lf 8412670172896167502018) (lf 8523849851) (lf 878307491728326696)) (node (node (lf 1026913085091496068) (lf 1605700) (lf 1026913085091496068) (lf 1026913085091496068)) (lf 15101255833) (lf 3195139) (lf 1035937878545055816))) (node (node (node (lf 6198790635083801870468) (lf 1135023663994601556) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 864788446912512144) (lf 130307497681093) (lf 3473751)) (node (node (lf 31338296188937) (lf 7084360464600666636328) (lf 31338296188937) (lf 31338296188937)) (lf 4362592315) (lf 141303419363505) (lf 126456924602470)) (node (node (lf 35736342749209) (lf 7231817308207136849932) (lf 35736342749209) (lf 35736342749209)) (lf 13490487432) (lf 17249050869) (lf 117660831105068)) (node (node (lf 22542605918217) (lf 9445615755937240875034) (lf 22542605918217) (lf 22542605918217)) (lf 1117010369560772760) (lf 3162383) (lf 1026938375871692886)))) (node (node (node (node (lf 1335429) (lf 136355548954635) (lf 1335429) (lf 1335429)) (node (lf 15704998062) (lf 8781650085962545086532) (lf 15704998062) (lf 15704998062)) (lf 1567320846489042972) (lf 3375401)) (node (node (lf 1215997189164187654) (lf 756690502258327580) (lf 1215997189164187654) (lf 1215997189164187654)) (lf 4362543157) (lf 15973802150) (lf 3539303)) (node (node (lf 981886983952629915) (lf 1144046260975550548) (lf 981886983952629915) (lf 981886983952629915)) (lf 1581121) (lf 8121131093) (lf 1135014318682636312)) (node (node (lf 123705863938193) (lf 130851414065166) (lf 123705863938193) (lf 123705863938193)) (lf 22549364808) (lf 70927023808609) (lf 1008913530995081268))) (node (node (node (lf 11074084997) (lf 963856091828633628) (lf 11074084997) (lf 11074084997)) (lf 91277957943850287122137102) (lf 9371950412022486253726) (lf 3391803)) (node (node (lf 88520417976457) (lf 9150368772665060474908) (lf 88520417976457) (lf 88520417976457)) (lf 16711688377) (lf 1941613) (lf 3473785)) (node (node (lf 34636831121423) (lf 6051225685288554807304) (lf 34636831121423) (lf 34636831121423)) (lf 17248559265) (lf 16443547829) (lf 107212987269150)) (node (node (lf 24741763391523) (lf 140747824168986) (lf 24741763391523) (lf 24741763391523)) (lf 1761367) (lf 141304224686305) (lf 963877535526600768))) (node (node (node (lf 40134926082057) (lf 116557896908844) (lf 40134926082057) (lf 40134926082057)) (lf 1369121227842879528) (lf 15504023779) (lf 3162443)) (node (node (lf 2080579607) (lf 9298185919634883772444) (lf 2080579607) (lf 2080579607)) (lf 12550840477) (lf 69826438291503) (lf 107212988088350)) (node (node (lf 105014032031887) (lf 6051171644292049518604) (lf 105014032031887) (lf 105014032031887)) (lf 8412670172895966150788) (lf 16980599019) (lf 1008913530189774888)) (node (node (lf 3154452519) (lf 1818718) (lf 3154452519) (lf 3154452519)) (lf 15101239497) (lf 3547567) (lf 1135017070347386952))) (node (node (node (lf 7379454317793767399558) (lf 1135024763506229334) (lf 7379454317793767399558) (lf 7379454317793767399558)) (lf 1387172460663054372) (lf 134706081079461) (lf 3195229)) (node (node (lf 10330428900450345598984) (lf 1008916274136809516) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 4228341807) (lf 1153054011731837104) (lf 138551552508028)) (node (node (lf 53330676293661) (lf 6493992581253686394892) (lf 53330676293661) (lf 53330676293661)) (lf 1794253) (lf 69827243663455) (lf 138551552344108)) (node (node (lf 31339370061833) (lf 90170691190816) (lf 31339370061833) (lf 31339370061833)) (lf 745555) (lf 3326223) (lf 1144031966183538774)))) (node (node (node (node (lf 1597575) (lf 1135043458626453624) (lf 1597575) (lf 1597575)) (node (lf 59926672416805) (lf 129757271130206) (lf 59926672416805) (lf 59926672416805)) (lf 53332690001951) (lf 3457327)) (node (node (lf 113811198713999) (lf 9150341751067296202780) (lf 113811198713999) (lf 113811198713999)) (lf 4362543145) (lf 8255283307) (lf 3285391)) (node (node (lf 18143888236557) (lf 76974940848136) (lf 18143888236557) (lf 18143888236557)) (lf 11806492703664705568816) (lf 8389566517) (lf 107212853051420)) (node (node (lf 123708011454609) (lf 96766553096206) (lf 123708011454609) (lf 123708011454609)) (lf 5839167571) (lf 70926889590849) (lf 1135014320561684532))) (node (node (node (lf 13221798021) (lf 131951865495580) (lf 13221798021) (lf 13221798021)) (lf 16040468655) (lf 6510338081) (lf 3522875)) (node (node (lf 792713258540826760) (lf 9150422815860589019164) (lf 792713258540826760) (lf 792713258540826760)) (lf 1531963) (lf 1639370194860933164) (lf 3219847)) (node (node (lf 52228882882575) (lf 87970057289736) (lf 52228882882575) (lf 52228882882575)) (lf 1614019) (lf 206716776947828) (lf 1008913529518686238)) (node (node (lf 55528894308389) (lf 129753110380576) (lf 55528894308389) (lf 55528894308389)) (lf 14967038163) (lf 141303956119745) (lf 131954483134528))) (node (node (node (lf 92919001325703) (lf 1008908580776837178) (lf 92919001325703) (lf 92919001325703)) (lf 132503030849705) (lf 1876069) (lf 3244369)) (node (node (lf 14429659287) (lf 9298275991627431346204) (lf 14429659287) (lf 14429659287)) (lf 16980123829) (lf 140203907735727) (lf 107214464483380)) (node (node (lf 7010483411371519295630) (lf 87970325725196) (lf 7010483411371519295630) (lf 7010483411371519295630)) (lf 179227241021446) (lf 16846119099) (lf 1135014319756378152)) (node (node (lf 11745435815) (lf 2097280) (lf 11745435815) (lf 11745435815)) (lf 14295834777) (lf 3227913) (lf 1026937276360065108))) (node (node (node (lf 221195) (lf 131956428898400) (lf 221195) (lf 221195)) (lf 134152768102564) (lf 1099008066820260004) (lf 3318163)) (node (node (lf 101715631349897) (lf 1144030862041055276) (lf 101715631349897) (lf 101715631349897)) (lf 8523341871) (lf 1007699) (lf 107212584615960)) (node (node (lf 10625756967207516209176) (lf 8707655913298387664908) (lf 10625756967207516209176) (lf 10625756967207516209176)) (lf 1925327) (lf 141304358985951) (lf 900827139535339566)) (node (node (lf 10920724719606218145800) (lf 9445615759235775758368) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 14967070931) (lf 3473689) (lf 131956429316192))))) (node (node (node (node (node (lf 90117) (lf 131956697751652) (lf 90117) (lf 90117)) (node (lf 101716705222793) (lf 129753378816036) (lf 101716705222793) (lf 101716705222793)) (lf 8389402715) (lf 3277083)) (node (node (lf 85771571798148) (lf 1135032460087623780) (lf 85771571798148) (lf 85771571798148)) (lf 1564857) (lf 1892455) (lf 3457381)) (node (node (lf 1269787) (lf 1080987068354265146) (lf 1269787) (lf 1269787)) (lf 17114341567) (lf 2007251) (lf 900827138058944536)) (node (node (lf 123705863954585) (lf 130851279847436) (lf 123705863954585) (lf 123705863954585)) (lf 15906480325) (lf 1153061709118423230) (lf 131954482987054))) (node (node (node (lf 872488965) (lf 711654512695427100) (lf 872488965) (lf 872488965)) (lf 34637904994319) (lf 140202833862815) (lf 3359031)) (node (node (lf 927837191354310790) (lf 954848888547016732) (lf 927837191354310790) (lf 927837191354310790)) (lf 8120639513) (lf 15906726115) (lf 3473779)) (node (node (lf 10805813403) (lf 96766150443016) (lf 10805813403) (lf 10805813403)) (lf 12953575601) (lf 16712114405) (lf 963877533110681628)) (node (node (lf 8265006124671624741008) (lf 130851414065166) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 1744981) (lf 141304358969585) (lf 1008913531397734458))) (node (node (node (lf 122887) (lf 1008893187614048286) (lf 122887) (lf 122887)) (lf 16040452239) (lf 8657838113) (lf 3547567)) (node (node (lf 1812127763) (lf 9298113862040845713436) (lf 1812127763) (lf 1812127763)) (lf 12819325083) (lf 1080994218402152652) (lf 3359103)) (node (node (lf 122606352326811) (lf 8781532959386884407304) (lf 122606352326811) (lf 122606352326811)) (lf 55531042021381) (lf 17249018041) (lf 1144021518340046878)) (node (node (lf 125906229469349) (lf 140748495257636) (lf 125906229469349) (lf 125906229469349)) (lf 14430150809) (lf 9482770506746634698944) (lf 963880284506996808))) (node (node (node (lf 110511187435657) (lf 1135017066924834888) (lf 110511187435657) (lf 110511187435657)) (lf 132504104607913) (lf 59930162274341) (lf 3359063)) (node (node (lf 7895918115861830975622) (lf 1135039058096914462) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 138550948823196) (lf 9372022478413690945710) (lf 117660831580246)) (node (node (lf 8191210140077751713934) (lf 129751768203276) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 598025) (lf 14020102025499227619436) (lf 109955994976267)) (node (node (lf 15503581351) (lf 8191237158922709663770) (lf 15503581351) (lf 15503581351)) (lf 16711753881) (lf 3260685) (lf 1135023667417153620)))) (node (node (node (node (lf 9518673074317735018500) (lf 1117019164512288870) (lf 9518673074317735018500) (lf 9518673074317735018500)) (node (lf 828759099802157192) (lf 129754184122416) (lf 828759099802157192) (lf 828759099802157192)) (lf 8389402653) (lf 3277089)) (node (node (lf 112160656171140) (lf 7895918118056491204636) (lf 112160656171140) (lf 112160656171140)) (lf 1564823) (lf 15973802210) (lf 3424615)) (node (node (lf 102815008792731) (lf 9298185950421209350228) (lf 102815008792731) (lf 102815008792731)) (lf 12819226783) (lf 2007157) (lf 1035935126880305176)) (node (node (lf 106113677893785) (lf 96766553096206) (lf 106113677893785) (lf 106113677893785)) (lf 14966972559) (lf 70927023841401) (lf 878307492533633076))) (node (node (node (lf 4630618117) (lf 837755302262030364) (lf 4630618117) (lf 4630618117)) (lf 61027123585039) (lf 9371954918371161194654) (lf 3506487)) (node (node (lf 88520417992841) (lf 1134992876326191132) (lf 88520417992841) (lf 88520417992841)) (lf 16711622837) (lf 1958123) (lf 3408249)) (node (node (lf 18144022454287) (lf 129751499767816) (lf 18144022454287) (lf 18144022454287)) (lf 17248559289) (lf 16980549845) (lf 1135014318951071772)) (node (node (lf 1351843) (lf 107762474844186) (lf 1351843) (lf 1351843)) (lf 14295916741) (lf 141304358772929) (lf 1144021520219095098))) (node (node (node (lf 10134610055) (lf 963862688898400296) (lf 10134610055) (lf 10134610055)) (lf 26941189365801) (lf 140752589668512) (lf 3342661)) (node (node (lf 14161240211) (lf 1080987066340999196) (lf 14161240211) (lf 14161240211)) (lf 12953542837) (lf 1957999) (lf 3539327)) (node (node (lf 122606352326799) (lf 129751499767816) (lf 122606352326799) (lf 122606352326799)) (lf 7822338331541218279556) (lf 8389615675) (lf 900827139132686376)) (node (node (lf 8412526037914533249156) (lf 129755526299716) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 16711868617) (lf 3252619) (lf 131954817695755))) (node (node (node (lf 7379382255801213173892) (lf 1008923973939626070) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 1080961229026295952) (lf 130307497681061) (lf 3490135)) (node (node (lf 1261025489527685128) (lf 900818886352863276) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 4362592303) (lf 141303419347121) (lf 16107307019)) (node (node (lf 53328528793625) (lf 84671790792716) (lf 53328528793625) (lf 53328528793625)) (lf 181426532859914) (lf 17249050861) (lf 125357412614188)) (node (node (lf 26940786663433) (lf 122056126218266) (lf 26940786663433) (lf 26940786663433)) (lf 1117015867118911640) (lf 3211535) (lf 131955758227542)))) (node (node (node (node (lf 1597573) (lf 136355549569144) (lf 1597573) (lf 1597573)) (node (lf 15704998050) (lf 129755526299716) (lf 15704998050) (lf 15704998050)) (lf 1567320846488993820) (lf 3424553)) (node (node (lf 1215997190170861578) (lf 6420223628153316507676) (lf 1215997190170861578) (lf 1215997190170861578)) (lf 3825639465) (lf 130857387704486) (lf 3441003)) (node (node (lf 981886983818403986) (lf 9298185957018279116896) (lf 981886983818403986) (lf 981886983818403986)) (lf 35738356162593) (lf 8121131061) (lf 1144021517937393688)) (node (node (lf 123708011454621) (lf 140747018862606) (lf 123708011454621) (lf 123708011454621)) (lf 2752584) (lf 70927023808577) (lf 1026927929504596020))) (node (node (node (lf 13221568645) (lf 1008892088102420508) (lf 13221568645) (lf 13221568645)) (lf 11879702695) (lf 1843297) (lf 3440955)) (node (node (lf 97316510998665) (lf 9297942725255005323292) (lf 97316510998665) (lf 97316510998665)) (lf 12416524441) (lf 68726792478821) (lf 3506553)) (node (node (lf 52229017165839) (lf 7231817306008113594376) (lf 52229017165839) (lf 52229017165839)) (lf 106115288670369) (lf 16443416757) (lf 878307491057238046)) (node (node (lf 55528088969251) (lf 90170691190816) (lf 55528088969251) (lf 55528088969251)) (lf 6376054867) (lf 141304224686273) (lf 1008913531800387648))) (node (node (node (lf 9740205143286557491204) (lf 123154966773804) (lf 9740205143286557491204) (lf 9740205143286557491204)) (lf 1369129474381430824) (lf 15772459235) (lf 3195211)) (node (node (lf 5838675991) (lf 1117024659453181980) (lf 5838675991) (lf 5838675991)) (lf 16980074677) (lf 1648386740300103726) (lf 107213659177000)) (node (node (lf 122606218076303) (lf 78074720927756) (lf 122606218076303) (lf 122606218076303)) (lf 6912925769) (lf 16980598971) (lf 1026927928699289640)) (node (node (lf 6912548903) (lf 140752387571806) (lf 6912548903) (lf 6912548903)) (lf 16711950549) (lf 3383707) (lf 1144024269602144328))) (node (node (node (lf 7379454317793767399556) (lf 1144031962760986710) (lf 7379454317793767399556) (lf 7379454317793767399556)) (lf 169332575764533) (lf 130307497435301) (lf 3277149)) (node (node (lf 1261038684137005064) (lf 963886874261880876) (lf 1261038684137005064) (lf 1261038684137005064)) (lf 4228341791) (lf 140753663541424) (lf 139651064135806)) (node (node (lf 53330676293657) (lf 8707601870102859120652) (lf 53330676293657) (lf 53330676293657)) (lf 1925325) (lf 14093889002893577404510) (lf 139651063988268)) (node (node (lf 89462576903014139050622984) (lf 8707601881097975398432) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 1007707) (lf 3391763) (lf 1026943873429831776)))) (node (node (node (node (lf 1335443) (lf 1144050657881211000) (lf 1335443) (lf 1335443)) (node (lf 59926672416781) (lf 130856782774366) (lf 59926672416781) (lf 59926672416781)) (lf 69825498701855) (lf 3309873)) (node (node (lf 783713206245908614) (lf 9297915703657241051164) (lf 783713206245908614) (lf 783713206245908614)) (lf 4362543129) (lf 7449960547) (lf 3309935)) (node (node (lf 2214830107) (lf 78074452492296) (lf 2214830107) (lf 2214830107)) (lf 11806492703664705568800) (lf 7852564565) (lf 878300893853155356)) (node (node (lf 7084274890716363292816) (lf 107761669537806) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 14295916691) (lf 70926889394241) (lf 1144021519816441908))) (node (node (node (lf 1105927) (lf 1116978479159509020) (lf 1105927) (lf 1105927)) (lf 131403519221903) (lf 70925010329633) (lf 3350935)) (node (node (lf 792721505079378060) (lf 9297996768450533867548) (lf 792721505079378060) (lf 792721505079378060)) (lf 172631513350203) (lf 1639378441399517228) (lf 3375485)) (node (node (lf 86441664369572614550798358) (lf 8781388844198808289288) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 1728707) (lf 1693423836756607032) (lf 1026927928028200990)) (node (node (lf 55528894341157) (lf 140748226822176) (lf 55528894341157) (lf 55528894341157)) (lf 14967038103) (lf 141303419248833) (lf 1116999922857476160))) (node (node (node (lf 84122371432581) (lf 1116994971833925690) (lf 84122371432581) (lf 84122371432581)) (lf 106114751783057) (lf 59930162520101) (lf 3260753)) (node (node (lf 10671546515) (lf 9372080982320913285148) (lf 10671546515) (lf 10671546515)) (lf 16980123805) (lf 140203773452463) (lf 107214867136570)) (node (node (lf 8191075032088930599054) (lf 90169349013516) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 179227241136134) (lf 9372081034554964132026) (lf 1144021519011135528)) (node (node (lf 15503532199) (lf 130857722298476) (lf 15503532199) (lf 15503532199)) (lf 16711852185) (lf 3326217) (lf 1035944475614822484))) (node (node (node (lf 1155085) (lf 1117015862554853472) (lf 1155085) (lf 1155085)) (lf 516153) (lf 1062975421309026468) (lf 3514795)) (node (node (lf 10805780617) (lf 138554572242988) (lf 10805780617) (lf 10805780617)) (lf 8523341855) (lf 811091) (lf 878297595049787416)) (node (node (lf 88521357631633) (lf 8191237151226128269324) (lf 88521357631633) (lf 88521357631633)) (lf 1794243) (lf 141304358887647) (lf 954870335063883822)) (node (node (lf 92919941079177) (lf 122056528871456) (lf 92919941079177) (lf 92919941079177)) (lf 16846151899) (lf 3490073) (lf 1117015865977405536))))) (node (node (node (node (node (lf 155653) (lf 1117018065000661092) (lf 155653) (lf 155653)) (node (lf 828759099802173604) (lf 107763951239216) (lf 828759099802173604) (lf 828759099802173604)) (lf 6107602973) (lf 3408159)) (node (node (lf 918820095555379332) (lf 131956831551590) (lf 918820095555379332) (lf 918820095555379332)) (lf 1515687) (lf 7449927779) (lf 3539301)) (node (node (lf 32437673631771) (lf 1135039059975962682) (lf 32437673631771) (lf 32437673631771)) (lf 12819325103) (lf 2056419) (lf 954870333587488792)) (node (node (lf 106113677910161) (lf 140746884644876) (lf 106113677910161) (lf 106113677910161)) (lf 13758931085) (lf 1153061708313116862) (lf 1116999921649516590))) (node (node (node (lf 2483101701) (lf 756690508969213980) (lf 2483101701) (lf 2483101701)) (lf 61027123601455) (lf 140202699579551) (lf 3408183)) (node (node (lf 79724190736521) (lf 1026906483658686492) (lf 79724190736521) (lf 79724190736521)) (lf 12953526453) (lf 16846266603) (lf 3539315)) (node (node (lf 10537361549) (lf 107761266884616) (lf 10537361549) (lf 10537361549)) (lf 12953575585) (lf 16712114389) (lf 1008913529384468508)) (node (node (lf 8265006124671490523280) (lf 140747018862606) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 5704933445) (lf 141304358969537) (lf 131954483085370))) (node (node (node (lf 9597689991) (lf 1116979578671136798) (lf 9597689991) (lf 9597689991)) (lf 131403384938639) (lf 17248821471) (lf 3178821)) (node (node (lf 5570256915) (lf 8265105201110486532124) (lf 5570256915) (lf 5570256915)) (lf 1532059) (lf 1135039063399416012) (lf 3383707)) (node (node (lf 88521357582479) (lf 9445615746041636225032) (lf 88521357582479) (lf 88521357582479)) (lf 1459212463588810756) (lf 140754200461496) (lf 107213658357800)) (node (node (lf 125906229436549) (lf 107763951239216) (lf 125906229436549) (lf 125906229436549)) (lf 15101255881) (lf 9482761497348356702400) (lf 1008916280780783688))) (node (node (node (lf 110512261177481) (lf 1008922874427998292) (lf 110512261177481) (lf 110512261177481)) (lf 132503030800529) (lf 64328208785445) (lf 3408215)) (node (node (lf 1253401) (lf 954855485616783400) (lf 1253401) (lf 1253401)) (lf 138551351476380) (lf 141303419363565) (lf 123158389719136)) (node (node (lf 1318945) (lf 140746884644876) (lf 1318945) (lf 1318945)) (lf 4899512329) (lf 17249050875) (lf 109964249595948)) (node (node (lf 8486285992611741450374) (lf 107762474844186) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 1117015867253227720) (lf 3293453) (lf 1144030866671910996)))) (node (node (node (node (lf 1106053) (lf 1135033563021803622) (lf 1106053) (lf 1106053)) (node (lf 12483674274) (lf 140749300564016) (lf 12483674274) (lf 12483674274)) (lf 8389304349) (lf 3326241)) (node (node (lf 1171471) (lf 8264852999531353325596) (lf 1171471) (lf 1171471)) (lf 104465954029718) (lf 130857387704486) (lf 3457383)) (node (node (lf 837756402579759250) (lf 1117024663211278420) (lf 837756402579759250) (lf 837756402579759250)) (lf 17114325167) (lf 8389599349) (lf 131954482806808)) (node (node (lf 123705863938201) (lf 107761669537806) (lf 123705863938201) (lf 123705863938201)) (lf 16040714383) (lf 70927023841377) (lf 900827139937992756))) (node (node (node (lf 4630814725) (lf 900805697045331996) (lf 4630814725) (lf 4630814725)) (lf 11142112670088899641358) (lf 9371954918371161129118) (lf 3522871)) (node (node (lf 97316511015049) (lf 1144000075715149852) (lf 97316511015049) (lf 97316511015049)) (lf 12953526441) (lf 1925347) (lf 3424633)) (node (node (lf 52229017165851) (lf 130851011411976) (lf 52229017165851) (lf 52229017165851)) (lf 12953460897) (lf 16980549813) (lf 1144021518205829148)) (node (node (lf 1368227) (lf 122056126218266) (lf 1368227) (lf 1368227)) (lf 16443416773) (lf 141304224751857) (lf 900827140743299136))) (node (node (node (lf 11208351879) (lf 1008898685172187176) (lf 11208351879) (lf 11208351879)) (lf 35737416622121) (lf 6913040483) (lf 3162439)) (node (node (lf 115459056910483) (lf 9371954881531346681884) (lf 115459056910483) (lf 115459056910483)) (lf 12953542813) (lf 69826438324327) (lf 107212585435160)) (node (node (lf 122608365609119) (lf 130851011411976) (lf 122608365609119) (lf 122608365609119)) (lf 8412634141899923931268) (lf 8523833403) (lf 954870334661230632)) (node (node (lf 1026919682161262724) (lf 130855037943876) (lf 1026919682161262724) (lf 1026919682161262724)) (lf 14430052505) (lf 3416479) (lf 131954818703432))) (node (node (node (lf 7379454313395251101828) (lf 131955757809750) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 1080969475564880016) (lf 125909316706469) (lf 3539287)) (node (node (lf 1261038684137005078) (lf 954865381221548076) (lf 1261038684137005078) (lf 1261038684137005078)) (lf 4362592287) (lf 140753663541484) (lf 16107724944)) (node (node (lf 53330676293663) (lf 6051252709085342334988) (lf 53330676293663) (lf 53330676293663)) (lf 1695949) (lf 16980549869) (lf 16107724844)) (node (node (lf 26940786647049) (lf 129752707727386) (lf 26940786647049) (lf 26940786647049)) (lf 1794139) (lf 3244303) (lf 1117010368419266646)))) (node (node (node (node (lf 1204359) (lf 138554572824700) (lf 1204359) (lf 1204359)) (node (lf 128655344124066) (lf 130855037943876) (lf 128655344124066) (lf 128655344124066)) (lf 1826911) (lf 3457321)) (node (node (lf 96216999387271) (lf 6862945485923151052828) (lf 96216999387271) (lf 96216999387271)) (lf 3825639449) (lf 1925227) (lf 3195245)) (node (node (lf 981886983952621714) (lf 1135043461646352504) (lf 981886983952621714) (lf 981886983952621714)) (lf 70922862469153) (lf 8389566565) (lf 878288799225069596)) (node (node (lf 106113677861009) (lf 84671925010446) (lf 106113677861009) (lf 106113677861009)) (lf 2752608) (lf 70927023611969) (lf 131954483036212))) (node (node (node (lf 11074117765) (lf 1026906486611935260) (lf 11074117765) (lf 11074117765)) (lf 12819243183) (lf 794719) (lf 3473723)) (node (node (lf 97317584773261) (lf 9371729701549977747484) (lf 97317584773261) (lf 97317584773261)) (lf 16711622825) (lf 59930565189677) (lf 3539321)) (node (node (lf 17044242358287) (lf 8191047997842755108872) (lf 17044242358287) (lf 17044242358287)) (lf 141300197695649) (lf 9298276040562678857908) (lf 900827138461597726)) (node (node (lf 29140078370853) (lf 96767761055776) (lf 29140078370853) (lf 29140078370853)) (lf 6376054807) (lf 141303956250849) (lf 1026927930309902400))) (node (node (node (lf 9740205152082650513412) (lf 138548129792044) (lf 9740205152082650513412) (lf 9740205152082650513412)) (lf 106114751783081) (lf 15504007331) (lf 3178833)) (node (node (lf 5838725143) (lf 1135039057962696732) (lf 5838725143) (lf 5838725143)) (lf 16980074653) (lf 140203907735783) (lf 13087408172)) (node (node (lf 122606218043535) (lf 9445372553860781031436) (lf 122606218043535) (lf 122606218043535)) (lf 6912925703) (lf 17114816731) (lf 131954482937896)) (node (node (lf 6912598055) (lf 1933420) (lf 6912598055) (lf 6912598055)) (lf 15101239449) (lf 3178761) (lf 963886881576763476))) (node (node (node (lf 106507) (lf 1026943870007279712) (lf 106507) (lf 106507)) (lf 1387172460663054372) (lf 134705543946405) (lf 3342685)) (node (node (lf 88520954929289) (lf 1117009263874179116) (lf 88520954929289) (lf 88520954929289)) (lf 8523341883) (lf 140753663525040) (lf 878287699444989976)) (node (node (lf 10625756950164884652056) (lf 8191147079233580695564) (lf 10625756950164884652056) (lf 10625756950164884652056)) (lf 1695939) (lf 14093889002893577404478) (lf 878300895061114926)) (node (node (lf 10920724719606218145828) (lf 96767761055776) (lf 10920724719606218145828) (lf 10920724719606218145828)) (lf 745499) (lf 3375385) (lf 1035951072684589152)))) (node (node (node (node (lf 1597587) (lf 1144052856904466556) (lf 1597587) (lf 1597587)) (node (lf 59926403915789) (lf 140752387571806) (lf 59926403915789) (lf 59926403915789)) (lf 69825364418591) (lf 3375413)) (node (node (lf 927828394321764486) (lf 9371702679952213475356) (lf 927828394321764486) (lf 927828394321764486)) (lf 8120705081) (lf 8255299691) (lf 3482023)) (node (node (lf 1946378253) (lf 78074452492296) (lf 1946378253) (lf 1946378253)) (lf 11806492703664705503264) (lf 7852564533) (lf 878307490923020316)) (node (node (lf 8264866511433774596240) (lf 9445615749340171108366) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 14430134419) (lf 70926620958785) (lf 878307492936286266))) (node (node (node (lf 1006706695) (lf 1134992877669023772) (lf 1006706695) (lf 1006706695)) (lf 11745419407) (lf 1056865) (lf 3375425)) (node (node (lf 792721505079378056) (lf 9371783744745506291740) (lf 792721505079378056) (lf 792721505079378056)) (lf 1414197357364863002) (lf 139104396091621) (lf 3391869)) (node (node (lf 86441664369572614550765582) (lf 9445471630853560107016) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 1859779) (lf 206716307144760) (lf 131954482855966)) (node (node (lf 88255274414894044026257412) (lf 96768029491236) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 122060220809366) (lf 9482770506747171700960) (lf 1135014321366990912))) (node (node (node (lf 92919001325701) (lf 1135009370343440442) (lf 92919001325701) (lf 92919001325701)) (lf 132504104607919) (lf 55531981545509) (lf 3293521)) (node (node (lf 14429642899) (lf 954849988058644510) (lf 14429642899) (lf 14429642899)) (lf 16980025501) (lf 9372026984762366017742) (lf 107215269789760)) (node (node (lf 8191210140627843104918) (lf 96766418878476) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 1646665) (lf 2072701) (lf 107214061027372)) (node (node (lf 11745419427) (lf 140753327095916) (lf 11745419427) (lf 11745419427)) (lf 16711950537) (lf 3178765) (lf 131955623100427))) (node (node (node (lf 1206980094170578948) (lf 1135030261064368224) (lf 1206980094170578948) (lf 1206980094170578948)) (lf 466967) (lf 1099004218327990436) (lf 3375461)) (node (node (lf 12416458905) (lf 1135043453861691436) (lf 12416458905) (lf 12416458905)) (lf 12953575611) (lf 1666398940121808978) (lf 878300893584719896)) (node (node (lf 123705863954589) (lf 107761535320076) (lf 123705863954589) (lf 123705863954589)) (lf 1925315) (lf 141304358756543) (lf 1008913530592428078)) (node (node (lf 97318121824393) (lf 129753110380576) (lf 97318121824393) (lf 97318121824393)) (lf 14967070875) (lf 3522841) (lf 1135030264486920288))))) (node (node (node (node (node (lf 155655) (lf 1135032463510175844) (lf 155655) (lf 155655)) (node (lf 792726454291169416) (lf 8781532981377116962864) (lf 792726454291169416) (lf 792726454291169416)) (lf 8389402709) (lf 3440927)) (node (node (lf 112159850864772) (lf 136355549151352) (lf 112159850864772) (lf 112159850864772)) (lf 1515671) (lf 7449927719) (lf 3359079)) (node (node (lf 85232590831888008332066826) (lf 8412724220483030745172) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (lf 12819325087) (lf 2056403) (lf 1008913529116033048)) (node (node (lf 123705863954577) (lf 84671925010446) (lf 123705863954577) (lf 123705863954577)) (lf 15906480269) (lf 1148555359906676926) (lf 1135014320159031342))) (node (node (node (lf 4630585349) (lf 85771571003420) (lf 4630585349) (lf 4630585349)) (lf 61026184060943) (lf 9371954918371161194702) (lf 3424567)) (node (node (lf 88520417992845) (lf 131951864676380) (lf 88520417992845) (lf 88520417992845)) (lf 12416622761) (lf 1941739) (lf 3252619)) (node (node (lf 10805813389) (lf 122054918258696) (lf 10805813389) (lf 10805813389)) (lf 17248559295) (lf 16712114357) (lf 131954482839580)) (node (node (lf 1335331) (lf 87971265249306) (lf 1335331) (lf 1335331)) (lf 7852433477) (lf 141304358904033) (lf 1116999922454822970))) (node (node (node (lf 10134560903) (lf 1134993977180651550) (lf 10134560903) (lf 10134560903)) (lf 8781505959783715618958) (lf 15101321377) (lf 3195205)) (node (node (lf 1234031379621265427) (lf 9371909845535072895004) (lf 1234031379621265427) (lf 1234031379621265427)) (lf 2056379) (lf 1135037413930598604) (lf 3408255)) (node (node (lf 122606352326807) (lf 122054918258696) (lf 122606352326807) (lf 122606352326807)) (lf 1459221259681832964) (lf 2056315) (lf 878300894658461736)) (node (node (lf 810740302977712260) (lf 1441840) (lf 810740302977712260) (lf 810740302977712260)) (lf 16711950551) (lf 3162371) (lf 1026930679290298440))) (node (node (node (lf 110512261243017) (lf 131955623592020) (lf 110512261243017) (lf 110512261243017)) (lf 132504104607889) (lf 13134604257418382426148) (lf 3424599)) (node (node (lf 18143619768329) (lf 1134999473395957800) (lf 18143619768329) (lf 18143619768329)) (lf 1564735) (lf 132507192107185) (lf 125357412974692)) (node (node (lf 18144022470681) (lf 6051225687487578062860) (lf 18144022470681) (lf 18144022470681)) (lf 13490495625) (lf 16980599021) (lf 116561319460908)) (node (node (lf 1384489) (lf 8781532969282489057306) (lf 1384489) (lf 1384489)) (lf 1117015867253227672) (lf 3326221) (lf 1008923977362178134)))) (node (node (node (node (lf 1204357) (lf 1144040762276560998) (lf 1204357) (lf 1204357)) (node (lf 15704899746) (lf 122058944790596) (lf 15704899746) (lf 15704899746)) (lf 1567305452923551772) (lf 3195173)) (node (node (lf 1215988393071165446) (lf 9371657643955939688476) (lf 1215988393071165446) (lf 1215988393071165446)) (lf 1515577) (lf 15503999142) (lf 3506535)) (node (node (lf 981871590655615122) (lf 1135039061720793172) (lf 981871590655615122) (lf 981871590655615122)) (lf 17114325151) (lf 8121131109) (lf 1116999920173121560)) (node (node (lf 106113677893777) (lf 1163278) (lf 106113677893777) (lf 106113677893777)) (lf 22549364808) (lf 70927023841345) (lf 954870335466537012))) (node (node (node (lf 9463472261) (lf 954848892573876252) (lf 9463472261) (lf 9463472261)) (lf 11142328850567662002214) (lf 9371954918370892693662) (lf 3359035)) (node (node (lf 97317584773263) (lf 6862972507520915324956) (lf 97317584773263) (lf 97317584773263)) (lf 12953526425) (lf 2056427) (lf 3449251)) (node (node (lf 18144022421519) (lf 140746616209416) (lf 18144022421519) (lf 18144022421519)) (lf 17248559281) (lf 16443547861) (lf 878294296917508126)) (node (node (lf 1351717) (lf 1261594) (lf 1351717) (lf 1351717)) (lf 134154714497220) (lf 141304224751809) (lf 954870336271843392))) (node (node (node (lf 1122313) (lf 131952670801960) (lf 1122313) (lf 1122313)) (lf 35737416605737) (lf 7181492323) (lf 3227975)) (node (node (lf 1237015) (lf 1080989265364287516) (lf 1237015) (lf 1237015)) (lf 16980123835) (lf 61030076833839) (lf 107212853870620)) (node (node (lf 87421577519247) (lf 140746616209416) (lf 87421577519247) (lf 87421577519247)) (lf 8412670170696942895236) (lf 17114833147) (lf 963877533915988008)) (node (node (lf 1368103) (lf 140750642741316) (lf 1368103) (lf 1368103)) (lf 16711868569) (lf 3514795) (lf 1117002671837872200))) (node (node (node (lf 7379454317793297612932) (lf 1117010364996714582) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 1482805) (lf 134706081079493) (lf 3178845)) (node (node (lf 1261038683667218440) (lf 1135009369000722476) (lf 1261038683667218440) (lf 1261038683667218440)) (lf 8523358271) (lf 132507124990128) (lf 136352529252472)) (node (node (lf 53328528777241) (lf 87970325725196) (lf 53328528777241) (lf 53328528777241)) (lf 1679555) (lf 2089087) (lf 136352529055788)) (node (node (lf 31338833158153) (lf 130852219371546) (lf 31338833158153) (lf 31338833158153)) (lf 778331) (lf 3260687) (lf 1135024766928781398)))) (node (node (node (node (lf 1335431) (lf 139654084452478) (lf 1335431) (lf 1335431)) (node (lf 26941055082509) (lf 140750642741316) (lf 26941055082509) (lf 26941055082509)) (lf 69825498701911) (lf 3440943)) (node (node (lf 96217938927759) (lf 1080956280014962716) (lf 96217938927759) (lf 96217938927759)) (lf 8120639541) (lf 7449976939) (lf 3309933)) (node (node (lf 1286173) (lf 1144052859924365436) (lf 1286173) (lf 1286173)) (lf 11806208975238511067168) (lf 8389566549) (lf 878294296783290396)) (node (node (lf 123708011454617) (lf 9445453619753585475598) (lf 123708011454617) (lf 123708011454617)) (lf 22549364808) (lf 70926889590881) (lf 1116999922052169780))) (node (node (node (lf 13221601413) (lf 1035913685866692636) (lf 13221601413) (lf 13221601413)) (lf 11879702671) (lf 6510338081) (lf 3506491)) (node (node (lf 97317584773257) (lf 1080966175619760156) (lf 97317584773257) (lf 97317584773257)) (lf 9150449853405299277976) (lf 68726792429613) (lf 3187075)) (node (node (lf 52228882915343) (lf 84671522357256) (lf 52228882915343) (lf 52228882915343)) (lf 9445602264933327044768) (lf 2039929) (lf 954870333990141982)) (node (node (lf 55528357437477) (lf 1310752) (lf 55528357437477) (lf 55528357437477)) (lf 1540282755446358038) (lf 141303956250817) (lf 1035935129564659776))) (node (node (node (lf 84122371432583) (lf 131953476108340) (lf 84122371432583) (lf 84122371432583)) (lf 97318524493969) (lf 8634112179769926238370) (lf 3211601)) (node (node (lf 10671562903) (lf 1144046257217454108) (lf 10671562903) (lf 10671562903)) (lf 12953493661) (lf 132507192058031) (lf 107214061830190)) (node (node (lf 122608365592719) (lf 84671790792716) (lf 122608365592719) (lf 122608365592719)) (lf 179226167279622) (lf 17114816699) (lf 1116999921246863400)) (node (node (lf 11342766243) (lf 1949806) (lf 11342766243) (lf 11342766243)) (lf 16711852233) (lf 3211529) (lf 1008922877850550356))) (node (node (node (lf 122891) (lf 1035951069262037088) (lf 122891) (lf 122891)) (lf 12416622757) (lf 1099008066820260036) (lf 3162463)) (node (node (lf 10268893321) (lf 1135023662652096556) (lf 10268893321) (lf 10268893321)) (lf 4228243487) (lf 1007715) (lf 878294296514854936)) (node (node (lf 10625756967207516225564) (lf 96766418878476) (lf 10625756967207516225564) (lf 10625756967207516225564)) (lf 1794255) (lf 14093889002893577273406) (lf 878307492130979886)) (node (node (lf 10920724715757726105608) (lf 107762877497376) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 6376087579) (lf 3408153) (lf 131956428505099)))) (node (node (node (node (lf 1597603) (lf 1008889889079164952) (lf 1597603) (lf 1597603)) (node (lf 1433647) (lf 130857722298476) (lf 1433647) (lf 1433647)) (lf 12913288357932669026334) (lf 3391797)) (node (node (lf 927837190414786694) (lf 837755296490553372) (lf 927837190414786694) (lf 927837190414786694)) (lf 3825541145) (lf 13355992209000642732130) (lf 3359091)) (node (node (lf 2214830093) (lf 84671522357256) (lf 2214830093) (lf 2214830093)) (lf 96718788228421268019740704) (lf 7852433461) (lf 900827138327379996)) (node (node (lf 8265006124671624773784) (lf 122055320911886) (lf 8265006124671624773784) (lf 8265006124671624773784)) (lf 14698569875) (lf 141304359002353) (lf 900827140340645946))) (node (node (node (lf 73735) (lf 1144000076923781148) (lf 73735) (lf 73735)) (lf 16040452263) (lf 794657) (lf 3440961)) (node (node (lf 792721505079361672) (lf 8412670146501176623132) (lf 792721505079361672) (lf 792721505079361672)) (lf 172631513325594) (lf 9298240007368016167116) (lf 3416479)) (node (node (lf 88521357615247) (lf 96766150443016) (lf 88521357615247) (lf 88521357615247)) (lf 1613893) (lf 206716776947768) (lf 1116999920575774750)) (node (node (lf 99517145063587) (lf 1343524) (lf 99517145063587) (lf 99517145063587)) (lf 15101255893) (lf 9482770506747171700928) (lf 1144021520621748288))) (node (node (node (lf 110511187370117) (lf 1026930675867746376) (lf 110511187370117) (lf 110511187370117)) (lf 132503030849681) (lf 64328745918533) (lf 3342673)) (node (node (lf 10671546503) (lf 1134993975837818910) (lf 10671546503) (lf 10671546503)) (lf 105565599989916) (lf 8855513644349823500462) (lf 109964250185800)) (node (node (lf 8191210140627843104910) (lf 107761535320076) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 598085) (lf 8389615725) (lf 107214463729708)) (node (node (lf 15503515811) (lf 87971265249306) (lf 15503515811) (lf 15503515811)) (lf 15101141145) (lf 3195149) (lf 131955624009812))) (node (node (node (lf 1206988890263601156) (lf 1144037460319125600) (lf 1206988890263601156) (lf 1206988890263601156)) (lf 516119) (lf 9003074083391570215076) (lf 3391845)) (node (node (lf 12416393353) (lf 1144052852273938476) (lf 12416393353) (lf 12416393353)) (lf 12953575599) (lf 2056437) (lf 878304192119652376)) (node (node (lf 88521357598865) (lf 122055186694156) (lf 88521357598865) (lf 88521357598865)) (lf 1925339) (lf 1153061709118554334) (lf 1026927929101942830)) (node (node (lf 97318121808009) (lf 130852622024736) (lf 97318121808009) (lf 97318121808009)) (lf 14698569883) (lf 3162395) (lf 1144037463741677664))))))
set_option maxRecDepth 524288 in
private def p17668 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2c162518508960712942518aea96030ce41c1838095970e0c5654aff80360722565c47315952bde10b81ed15ee2b422f6c3590bda28c257ecaa1159a2a6a57dc4a7041d03f607e81a495f3090c52546518d1219442334af7959a2a8257ac5fd0d092bce1c38af1805e02c40434aef807211cc1a845878612155c2c3462988ce19fc3144aed81f601a2575c3ab075a142234bc3ef081d03e607c869695d3036c06f80208c0717a404745ef8c0617bc0474ae785120812572c52f075d2b8e00a806a94870e245214ae1843e024256fc36706952b761b08344958f03ec0384a69806a020a519c5cf01e11afe05a8a46810b0e1404246bd807a2912215c6770d110d6e271842b09060ec41ad46b9843e23a235bc3f502111abe31c86ca88eb0044107446d88da11d42844139827218b207ac0f50d050cce19483328d4f008c03e46a5807a023a351c03d01211a861bc820e8d3b01fc00080908d27089c5184007800e023a341c1fd04060a32340c023146519ee2898a68821301e4084410780f2041a049c0770125023e03b808e80fb01d403e408180ea0202321c38b158d18e632186388bfb190c2fe45f38d5e17ca31dc6af0d0117c631d85f086d71ae41b5400b8d72002a307c6b90c1d19ae33d866a8cff1a7434146778d7e1a82063c6bf018d194e35f86bc8ca31afc33f46318d7e18c2327c6a70c9d189e35b86268b8f1adc2e3462b8d6e19da27ec6a509f918a635184fc893f1a4c24f436b8ca60daa313c65106d50a0631582808c4b18a414045f38c4e0a022e4c6250501031e2f980c68017172400545c78b8e002a518c07714612b6e019834c951f0ce4547448185421202444c29d11110e8619d83a086970ce41a54a258a3a289222bc33d08ad0d2619c834886a30ce41a8434f86720d3a1a6c339069901361c6804c934f16b44d3469b86f223a233cc6790d352a761c68a9c86670ccc56c419d80ee175c2f58053011e0394094819c95b3011c56c4ad780ea2b5a56cc049051928ce54d8053053e28ca527ca4f03e92b561af802b15aa0e4a56bc02315ad176e31d85da95af01cc56ac6570bbe01f2039c363072501c6038800d00e52b4e11c820e95a300fc54d4a37850213f451b8624809b0134122809e829f053c146462d8502190c31646018d721802567c28d009a08f40514ac787fa054c5634acd8bae177e35c85de95970ce401c834c95931ecc3df85910f752b1e0878015013915562aa8582958b09041464ac38486289a254c5050952123c2714ac18356084a345c6af0d151a8635084fc957f005c0e446098cf6182255ec6710cad1a5634a86b90cad199e357866695770114052809e955b15ec5564ab9808a00bc052806c8c1b18ec3064ab7803a0e0255ac03501152ace19e8508956306ac1064aaf801e044a34cc1ab038d182e34c860a8ce31ae43384aad888a10b2555c243155312ac4744aa7808a029404e4aa5808a02ac04e4aa389560852550c02300fd2a7e0d58020953b08ec04f4a9b80460152301c6990c052a6627484e08acb15942b48508952f06ac0e445e580fe179425d4a958b8a13642e04a938486027a30dc6790c3505261c3808a828b05140a4828c9523074c5114397887e0e5a217c385011510ae21783770855297e1848a5e951f00cc1b3834e951b191c32b4a79805601fc1c885e78bce18ec32f45d98d4e1762361ca790d852a2e35c869495130c0c2d48336950f041415e46c58d8a1b0a542c2b50a890a2e14583368d831b0403f46478d72191a360c5e70c76192a2f6c64f0d4e17b2320c6410c861b02317c6c50c5d2a0e08e89aa8c3f076c24745cd8b9a187c1394a8194ce09ca53fc4210b060a2c1de469f8d3e09ca53ec0fb00d529a614b8a68934f0ad44d34a7b8a2228ac29e866394f2198a519c1f5050228cc30846618d7e1982539ca7301dd29e636286a894e30a8453846158d3a185253bc63f0d5b1abc3564a7581e229ce2e786b294e307e4537c53d14db185434e86b094d70a8428981b514d314f41388a6794c21aaa0afc1b51365056e0ad828b02bd17462e886408cd319a4346c69d0d19298e2918a63050a1512155c5270556151234fca6501d9174e2e9869f09f9299653085f694c711442474a618d7e187a52fc5570b05188e2e986230501184e31f86af0c251a1e362868694bb03b452dc281146617d24d3c5210a8918f608f89a68bf714c413c43178c7a0c5a2e7c5cf0bf529662ab850894af0bc452ac54b0575294e34386c50be929460db81f4949f1a1c3628610949b1b143314a4b894e23a60d5820e8a0306a40f24481853a0a5c474447b88f614042404085806e0212524c3870c9300d404346178d4e1922118c2310502185c3578626948f00dc1c280868c331a7430c420b83b61242103c207050a082a2e5c5e10b9619241a346738d3219ca161c463005a0d1a0a0c2c302820432522c2270121290e1fe838080ff01d403f4a41805a07b41b08a3f807e0152048c077012128f611b809e94770abc19b4a39876e13f43328a378d7e1a82326c6b70c9928d6140861d14671b143114a3180860242517c5dd0bd31adc2f4469781ea0a322ffc6b70bfd179634b86790bc928b617482ba94570e641db4a2983b60a32513c38d0145136e26d849383c6124a512c291037609c2511c44d09112226148829b1111) (ReplayFast.packedGroup 6 0x2e6a611c379098930861c98a8d951a0d1a60fcb450bbe195c5e94c1d8a6211da60dc21f0c51306621e8394973f00fc5cf4c1786c62eda0a0c123028103d660b806b01ea01b260bc049008e03e434180708287050c60b42c1858208d41064c1787fa048c0874c15894e0b041084bdb97a6179c5ed4c13808a02ac53e4c118d5a18ca607c35f05850dde087837701393036357841e833b00f40ce4ab386762aca605c02503da2f2a5eacbd514613026211858295df0e0c5774b3f967e0e5a603c43907212fbe1f786268d5f0bd42a682bb0d5e15d2533cbef14ce2c9a602c47d070611e211cc2391551300e25b85629803143c5ffc2a10a752ff61518ba497f70a8429f4bf98c5e29525fbc50d0a752fd60e881f497e714641384bf18a3209ca320c29d0a1a152c18d86410ac52fbe289827097db152c15e4beb861a16125f4c58f17cf15242bb4b518a1a2d425f2c54d0aed1a9e011803d0d4e01525f1c2a70a62070c13c4be189d615ac2624bdf8dca00825bcc30b16f12f762918a8497b7047c04046138486184a13bc03104ee08040e34bd9805e02c45e44b0f80522c3a5ebc28d047a0b041064bd5843e2aa25e9c43f07292f2e01f836317952f4628e85cc94bb02dc56346a38d46074401e808f0046014c06882f714b92d061be8020871f2d041c74041808204bc0474abf801a2afa5e7c031152d1146228848a979b00f45e5c393167a0152568c36300e62cf456841fd822a006c1064145808a080c0fe814501352f260938082955b0e245564bc7894e2ee25e2c47108d614225e1c43507292f06198832d09e52d261b88b48869f00cc1a74bbf852e09d2598c2f30c592ade09886a48c530b1410842c988020b2455b449d892e12743144475815208dc23a8087001a0044350809e88eb08dc1b6837308ea2cc2044c3870111041e1fa811b020d2b7e017838515bd2b760138adc977b2aec5958b78893300ac1a2442b889a12642158a22970719342f4804306ae023c1d88b82977700f434081b715352ee60d582c504252ede01f8358976b086c03f4bb3946a2d6a0d2c0e503492ec62b584c084fb0a5407640f381aa28aa075c0f304fa03aa2b9c5490ae52ebe1c2834a975b0184159810097571ad429e4a5d853e29721a8c03706a12c165828052975329bc0fa4a37889a28da55bcab702252e9e1b28390944f04a4513482d905a20bc1a08834974b144429d4ba388460c3c2c24ba1854603442f94603807a180c02a4b9f86ca009c0294b9d8bbe195c1c945cb8056172a5cdc53304f12e6606d8020972f0c2c1838aa28d8f194c36341f985d609340e881f8972b2a341c94b9392520d944e44b278a262c9a35dc62f0d751b0601586c106892e460128b8f807a01525c6c37f06e2022c0088212971717a45184b8995b201ba5c3c00f001a038a5c2c4970c4d2a662bd8a98970704a4214465b823a0fd40834305881e19cc32d8394847f084c1078305047e0a325c0c3ef06d52dfe021835896fb1a045504b7b81be035c0354b4580562d125bcc06b00da07645624b21805e2c821abc04306ad2dde253821296eb179c1ca4681804600f4351808f1536014c17b80d1049607443404b7386be0e5a5b8c37306e20b14089801b04252dbe01f835696db2a341a24b6b823a00ac03e4b6980d601b406b868283f30a640fc4b21870e2c82309c38d1575135e0e981f689930aac0e344c189820dcc264449389ae124a18fc05114e1077601081dd051907e60fc8613063d2d9e0bf809702c12d9617c857496c70d7c1c84b618a2614f25afc54d05792d762a4857496b7145c14d827296b3163c177831a96af13542c24b5585da0c6a5a9c2ed16a3166414e853b14ef29dc18d4b4f872617c40484b4d8052087403f4b4b89ce0e3426f464f886a0e3a2a8c64f00e50e861d08550965b19342ec8b2c89f71a2c333848909f60eda0d3c1a703912cb601f83ef1659188630a862095eb2bd42334b4986fe130a5a3cb470bce0e5a5a3c023168b047c03e4b05967a0e42301c6030ba9069e0d3800a8aa31324261855116092d0e0a581a08be317c432f4b418c4e195259fc6550bd21a9259ec5db0cbd193e3278658957b2af42094b3b8bce01fa59cc3f506d52cde1fe8160966b12842704b33870e021a598c0a9166108c6178823082ab055404e4b31846e021c04f8373002e083a591c3fb164511a61fd83f908d12cbe021808e965b0fcc1f8802706c20d5c02980d3068a0d1c1ab8359074e113451c4b2b954e0c2c55d41578716055c5534b29805e2c82593c2970a750c262ab83090b012c96329856288d311a423785088ceb17c433a4b23895e0e02590c0b3010d28f60228a3c963f00cc19c838315b60d2c2348b03163e2baa562c0ff01ee0a3211ec23d15891a5e0aa8157051910de21b8696963f10041c04a3d815a28f2353c5d70bbe1a9a1ffc1c10041054601c837108020ffc2368350829f05440a74b1d8c5a19b41db8a2b07e2103a58dc46d15b517be1fa812b0bde041a58cc6230c2207e258bc133011d0ee61dc83a0962b010c0958119145f023c517807c8973125c25c4a438942290a589c03d00a5172e2e5807c885f00dc2174b11870e2ad2587c21700fd2c360df80209617052c1c58aa4809b02ac1c6804d028a2a92584c0ab008a2a4e1c68a92960f06b401044a5894a)) (q (ReplayFast.packedGroup 6 0x5ac1c8469b8d8a15da344c2a117510286057823701411a06057832d0cf308dc134465d86c2253a328c463137d186e2b082528ba7005c008806a896b0d7c25a457183fe2f3a25ac02b00ea2cec1c986570caa177c323807d068e0d1425a84050c4d134e32386550cb20d1c2f485d9177513362eb85eb0d0112ee11c8990893b2a845668b12893702dc0ff8ac68923195432c85e90bb21a02201c4030729121e5b68392890b04a40cf434383c61242105c3bb170d0326294847e80170d7c4e3800b019200ac10040c9841603240b2892b06860e4a232c13f024110e6152828c84170324232800b00f602fc19f84ef06d22182064c9c7001600ac10080c900160e4c32b85df161e280a064c00b01922c2407d80ab02ca0114027802b035e00c403484ef041620841c988850cae191c24c83470a36113457a80ea8193002c064807513ea047c56a40c9801600ac0648201973a2ed2064c465001610e4242800b09de309c1c984590cae177c5878a030f9a011401881ab039200840fd8201019112160058465087213bc613839308b2195c2ef8b0f1406011401881ab039201940fd82010dda0084064c9ed01922f5a21cc07508722b52232c465048612ac31489ec88cb002c555807507262b5432b81190bbe2c3c4f94439823226e20a5c0351791048e1c5814b014504865dc82c502460dfc088400b86be002c4b089d50872313c232803502420e4c32a89a9009627021bbc39300961952090c00d001e029c09f812106ed11960538bc88873029c549800d17910fde33683b58bfa03b21d3ca9114a603b2153c03f054d0d0e32c834306b317645204343804e195c323834715ba146c32c85d90caa193401f8b6f06b22e7c02a80d3089a07c457a80ec854f009c02a8b6f06b22e7c06982a68587126c24e42b5892e0daa122c3a7074a28e2120c66b076d03fe18185848017002c1af896101fe091412083930cae191c16189bc848303fc4918393004e195c323834708b2009c12042519522074c0748a4e848b282c07fc9b704a20ad412280fe854f28ac3348a9081ff0e5c32c85d91482009c32b8647068e2b7428d86590bb2195432680ff054d0ad615a8aab0686275a1aac37311d10d0e5578b8d135d09061208bca856b094455581af01fe276a153c03f176e01540f5823c84a3094449c404b80f2012a128c2511296313c1cb8657054e24ec5c68aaf12610a9e300824309562abc10782111262046c15c8017144e1ada128c92b15560942129c497097509464968aaf171a247a120c1e7006a2a5a11ec44d0ca21222112c6770d122a4207fc0270726195c3238347068a146c32c85d90caa193432e8679173e2edc5b78485090e119c07480e7073219f4342862d093a29342e9822509a615c41db40f78ade138a025c3f51709002e1af89610016012c07b8613014a0cfc23d825281ef090412880ff01ee08f2120c04b014a0cfc120847b0c26094e277888108c627c2120c045014a00bc034820103f60944120828d0356021c1b6836f17322a9a128c69b1575055e536853a8097055c052802f00960e4c32b8647058602940228b2b154e26fc017808706de315406d8a9e82af2ae402280a5005e01a41ef8157071a13bc21f887882af2ae402280a5005e01a407b8b2b1576055c122c3930cae191c16189be82af011462b824509de3162005c96106be002c052802f154e012e1b68086801727f43098a0b09de00bc052804f067e30dc43086550016012c1058067110a20840ab847b1102280c50c8465087221e41ee83c5110e21b4151853d076a29ca0abc62b025208040fd814f13da286450f8c3b08720fdc266841e80972184022806907be21e421c8a18801730dc32e861b008a00bc0528657067e0e2c0ab804b1576087c62c847b1102002c0f381d9040a0ad4153825104a6221c42b83150376299a005c33f08f6220437686eb00d2315c42780ff079a0f640f181dd10da219c44280c106860d5450181b30015316602781af18aa01a462b884f07be0f8c0e78879110e110c15081f714da14fa62bcac500d1315610081fb0519314e06b828c98a312544744c4f972a0b0a626c4250b8131261fa8c48989710c41e4842c9893046c207443b862a10ec0bb4b7183562dc25c6c07907ea2f4c5c2865496e30b141064aaf858a04945b88b8d155e022a2e4c6310b9130ee03c8c3a988f02940178086988b11dc29881c6977b0114052802f17792bfe08e863c87ff07141ff4155801e2bfa025c04b02a9310e1b486de98830dc41bf84c4828b09640a240df815e139c06f4c3f80562cee59d8392987b108c21283e698470db46114c3b87ee189a084c3f7025a042261cc4a7046e18a261bc35f072530d60e682d3098d30ce21c8394985b177c6164c3186e230be1bf84c6985b195c5e14c2b96ea01f2050c38b029602825a5c013003e071a514c38b014514161b68379098d09ae27f850508f9037e11d838d09422d2c54e84e104d609b405080df061e0ab45144c2981c20a32613c02b06be308207ac0b701e9051605581448bdf046c2f74c258a2a300a320c5990c812d4e2868b5294cf0a5c5334be98a1e14f25a5c23b16952d9e1858b6697cb0bbc5f44bbf85ea2f92289c513177d2d8614b8b6096bf0bd45af43b987f20ee25d7c4a7158100de01b8bae86a30e141a84b9b8552) (ReplayFast.packedGroup 6 0x3c02f8add085a1a8c483882d141d006e16c84c105520a2416b81d7119203ec5448ad9059601b41e689fb00362dda4fdcadd085a21043518833087e27ea0eec28903b92c561b7837d098d07760ee809e885b14144248c2f0859075e0ec81d705960832468c4c1098e12845e048c9832e16ec19b48bf91a222fc20388c8950f0bcc5434ae388360bec5f3471f8e3e0082536c6ad17f520be4178511107527d6288851711b11b0e3618538922729b415081d103ed242e1258b14920f20cc411841b107d21ce43984090816242a439c907081a244a432c9f501791a8e08b88650d4521261b683710859210657188731092105c42048738832106c4394b3183020c040ae4b2d85fe078421c4add83022b72595c8d50b16235a4aac99d01262552592cb25165621844fb8a51141d2cae4b78a5112fd2c9604d895310c2266a58bc1a903912c560e8868894df14445374b058b6e0aaa57ac41d01e52b8e43f886b083a210a570c33908ed2b7618088c6957b0ce44e0c4bd08ed07ce181843882af0a840ab81f2919b0bfc0f18438918f066c0ac48c5951e04020cdc19b0219223e1be801f04292236206840b0fad2196206840b10c9222e445888d118a1074466488d88361064463488b911a222c20b888e92631a8c4198407105d1a8e41e8869081221f230bc63114a917860ec8097126100de1ae80368aab17842ec85dd0bd21a8a221c11d15710fde602834a8667009c1b0803f16c6270432b86550cb2191c32685d9068a2dbc02a83a501a60a7c1fb83b6865304ac221420b8c8a185c2f4864d0cb22cbc1ab8419072108260ef820e8347019c1598259041105860ec8246829b10fc55e8396828f29740b0814d028e1a0a0b0ca5d01f602dc0d18333065201ac105868281b7297c187815b02c2155406d8112959b2c943554ac7894e0842562c1b9137d2aee0038396957301d456a4aa7965e17c45b14a9f89420e245804a99827e2a92528c04314cd18a63178628829f053c1ca4115807e2702038c01b02290126038806d00922b1235dc54b0ac61aec15e475f83721d7a491c1d104962942190c1d912450c76180818902c109ee190827b06392a4e2d1893894cf301c2f88b1694a72c5c2f88c32947f00940f68a3e949f07b44df40fd889203f2350c29b0d41190617486408ed70ac43b542758a3e09d2314c2f50c51117e06b8b6686b70e241ad442b88be10aa2f6c5df161d0ee61dc869289070f242184335808615ec1c484e109ba087c24185ec81fb0cd407e4a3d87122a6222ac24302a6115251cc367159528a62f38a27814a2922003c657000e1952501c607027527d6054800a93e707b45c849f187262cf458949ed8d722d3a201c6570805276e0d585ee893b008c24e49c186c62c124c8c00f15c524ee166821292731364186858085270a4c34e4015801e005403649318616091a491c30b18510216093808488f300cc56d834b0a5e11e248fc38909c6137c2bd84f491d3086c55088878bbe195c03948858bd2306c51848818bbe12b632b8c36800f18042f4800688f312b423c48798026021a436c125156911560228a2883bf077c22a848e90cf04ac59748618136024a427c0d116622eaa3b5c5b70a891d7e2cc8a668d4305a45aa469d84e218840fb4275852a09d2112c44d0449128e61184e088af128c22b467b8bd22b82325c9b7023e2582314c54d057517be2398039039101f608e807c873b0d8c5a340dd873a037406645518aa2305a2f3c09b0015176e1d18ade89a7195c32a85df0bd21a72266c35f189d12e61b98ac088df2c5400285ee88870ee4047441382561a941dcc5e90caa2f4a183c5310a1100de1d18036815b11d405641198cae195432c86270c8e2cb2056c961015a026c4db8119125108de2ae841282332b5c08c8237109d02b64b080ad183e26da056c9bf015a0c1c4db437986c6009459d4307804a0c1c4b0821d13aa30e44d7811915ad0c1e4b08363167502b64e480ad013624e2056c3070136246404d80750052047c03e85dd0bbe195c056839707060d744a784eb0ad62ec4262846f092a2c0c2528bef0696251c00783b8860f0c1c04d8918860f026c4a5821d17b624e2136c03306ce304a0a2c03306ce03d2056c4430729026e0a280ad0066011451e823706f2026c108830706ce2da20a2c1451391080e3af81b90ed5053e34a84b8828b11d44b0814f065a02b411b826d028a09a20a7c0ad008a0d7c11b8a3d06f20e2c04d84d3002206b4266820304220ae44db838b13a2053c60389af0cae04643008108899b0844183806901ae1332269ca3d046e1a82266c62902b912160dc867a87e72dd403f419b966e044a003c12b000e041a049cc3f131e024c2f389b7005624a424284cd174e045c204832d07e5024e1c986570caa17a404985e7136d024e0158647068a02dc01585df00fa045c03a832d023a10144d7836b01f61254049819a890b12144944093812618a2266c02b09990fce1f98344890b00ac269865687e700f4322864b0c2e17a42ed865909090916267824507e6189a353c259041d0e865a483a0846b08d460a44cd8b9601f435385df036e1332242cb130722023c0728433090904ce0998b2e90af116461040938252087c04945e7872e179c5a2484f96e226ba410c2391299127603f85df0cae17742f4849d0d4a))) (q (q (ReplayFast.packedGroup 6 0x23b406682a903e60f240cd81cf11e623741798a8701aa17220cdc197084606a408041798846112a086cbe3001d033608685ab0b7616241ea801b05960b640cd81790d5218bc36281bf081a245c0668904837f2444480854d16be2efc5438103082a2cc4470419b922a1034486417987aa0b642dd81550b1214e20aac5110a1a243a086c2d70b1216ec16c82cb003616ac45b88d311ae235431486a90a1a14e2066c2d90a9a2a1c5af8bbf0206105459888e280b31aa45fd405787ee11f200dc00f05ae0b2c15485fb038a006c25c808a80370aa42f7800f0bf60f8c1ed83e10202006c02b85310ed60b5c16c82cb019a043404480591391054618185a5066d043646088cb080e2352066c00f055217ec5f183e307c20f3c2f781010036015c06682d705b214c43b582cb01761aec2358c2318820aac19385a50872109c08680970222022444589d0821b140424584a10945033619782aa80b3071419c834b02a20ffc1558373019616942ad846c803707145f182cb00da2cb4558400f801e0f6c0078b9b0552006c19683230202055421c401b801e2e6c0d7801b05ae0b2c16c82a9021a016408083d5078605940c08331019903e606a841902f1033606680f910fa217442388710832041417980d502f304ec30386050cce18c41db84f9150d03e620588751086214c435885910f6143c25b810505e603542a583e5057a07cc31981cf0c7617cc23382a1089a21340ed8876819b20d4413883d107620cc25b859713b9016616b800f17360434534853305960b64154815503e603ec1ea83d903ae01641cd80cd075e040c56d837102220c0419b85890c9620d4413883d1076143c25b83cc80b301640df803101f22f7c367840b0de105560188154821b003c5cd82a9032a2eb4080805b152d01761b8836d06020c0c218400f82f20b5c16c819b0552140c080821102f210b416b82d9021a0c04007805d096e13040f0405d885a05e4154850302020b5c04188c500ba0b640fd400f85ae0b2c351809b001e2b72086c42d0552140c0bc810105ae020c462821100ba0b64214810d049208340fdc1fb12bd083625b8561041a13064648909081a233a106c32712c90436154842d00ba05e41088503020213040868561041a0c9c13cc3231419083616b81790552140c080808300ba10b44ae843905961a8c00882330419043616b808312ba0c8c21c81cf05ae020c02782cb05b218f4351868304f2003c285810d0c162364538889a8c17256408d89568a0705e4281421182f20844281c197085108460bc805d00360b5c154810112c6020e0178082835b16ec27a417985520654080805b175a017416b82cb152e09e4281817905fe10e40d68961155e03320bcc21106e6022c4b040618c521aa202ec42d05ae0b6418882a901ca01740ca8061118a01ec32588a1114a22ac45180810682178c4fb860b080e05e235dc0bf0bce02ea1a7c217137d018602e801b13aa0654154810100b62eb410e8a97137d01761548429032e040416c82d7033610a40cb8061085a006c1a7805d0d7620f441a882d096e284a35dc11f136a086c4dc419b90aa209c206885080bb065c31e809b0646092402782d705960aa413c86a30a16003c02e84390336073c57f883b14e22092351c3230d06012231ec1ff03ad17be19882aa80c30b6416b83e100be01841548505832a0402030c527085a0aa413c80310982018454b44c18552149c13c81d705560c9c62a4483836e26fa216c2a9085a06540318100885b0f7c214c2d705b2017a0f0c873117d06b621481ad03c20832214c1ad1682084a18ec37b004107ee43488830682218a0d4c301063a026c19b415d86fe2b020aac1fb162d03e601880591619006e16b81a902aa006c07c4155805e052200dc2d905960b5c00d8c3102220c0421c40f982aa0aa416c82cb05ae006c0f981a901f230c4282815d085a10a44118907107a20ac41a8827107e20cc2a582f30a2a163460186c70aed10a616c801b03e605541548505186206a407c815d0982099c21482ff087110b600d81a901f202220aec3011852109c0ae43e587ca210c1798858885302ec02b80a287cb210c43e887b10b221fc082850d0b161aea044c0890c7a25aa0aac2d9098216ec00d81f3035203e4618850502aa006c21c40dd81ba03341cd83e483af00c455f806c81f30c9407c41a9803606a4192843883530aa408041558602120c225401b85b2006c26082cb04ba2b1a00dc1d70552006c0ca810100b62c5c5cd82d909820aa4144801b032a0cdc16b810100b6052405d806315b216dc4648c3105960f940aa80dd0222025c5634155962a2c1a044c11b023a25ba00dc2d905ae0aa400d84c10512232402fc6a31261006e00d82d909822c1416b82a9051223240eb850505962e6c29981a90bde055408083c303020cc4468810d06e210a41d785070b0621044f5805f0112287200dc1d700362e6c0d480310391077608e8964811302240ee81051066165c41e41dd90ba165c42c40899086165c423405f9076216c082884480370b5c14482a915b20b64260808903ae2c5428284b1059603ec19b8a890b12006c02f8b1703ba09e4281850b019a040c32583cd907a20ac41f82f50d75017e01889bf0c96209441a81b7104d006e54782a905b2130416b8289119203ec54482cb0036) (ReplayFast.packedGroup 6 0x7408781430252274c2aac435154d14fe29f85050056141c4d280ab001619741b28857162914fe03d85050a0e0ce405b80af0cba255228ec36f10f1141e00980190a0e145453e801300322bb4027816500ce0f741e283d10d9a1bbc37186e117fa0a8c0698a748a2b0ce428e45078672141c28a851d9726310a28ac36f15e22612283c339142e004c00e8019003e2f7c015807506be2b5420484868a0b0ce450b447981a60a8c539853a85170a1c145437386e611e2038c4a7058a01c41094503803e084a1cbc9990126266a159c39707060d320cdc2b3033514061568263151113de0db84b70a2a300435886ab0cfe194c23384f7184909de0d5827689c3148c23b44c18f0e16643c2427f8a1a2d4429d827f14e912e61518a73091f144429e42ed81a20bb431142ff853e2fa212ac2ff04aa0cda138c519036a09c4310848e895f0a5428c869e894716bc0e2449d85d22952247c24b17e911ae291876a88a72e7404043cf879e10b221cc2a317d10af608282bc88530144214442d852a2fc2200c105080110a628e81b90d39109653086ab16c110660ca8a3a8803034415e43f794ea14f21f2c02d090d0f3e5fc861c83c713740f184e086970e0c1a543cd83be123c19e80208787001c1ca43b785d6074414c8b18833707640cd439b96ea2c3a1cbc469153d0e3e15282ad03950e061be801f12750dc61be836f06ca13121b6cb1506cb159c2b68ab2864f0e1c25384c716220b545d7432386c60e5a18ec125085d0c2e06c83bc857b0bcc15e813b05cf182431b42c785d62d42047c08f0be20e5a154c43507de0e3a0a3c447028d09e61b18af684eb0d945ca4233894e0e1c1c0422f8a962a1a116c4af058e2b0201cc4a707062ebc0d58473007230d2108c36707162ef2106c387188d07ee5bc809c83e70bb451a8bf283c3144457a86630a75076e5328272838316740e041c5856215120e0c29d02e229dc5d241a98a220e6433b419b8616314a0aec27514ca09f20aac17305de165407685770d8a17d2078c0d301e1044620e82fb15ea2f9c33586c88203042c04b815a81f3034c07740dd8152291a041c6f300bf164c377405b884a0c3c07085830a0e0ef201ec365004e00f41c98b4f13e22f3432a81d1053e17a4491808f0c22006e17b80d10c45005601e807f093a155457e400f8552016c282805b0552040400a800f078610a2007c00f055217ec0d78be30302059400a801b05ae0b2c16c805f107a20ec41588251062208c413850d05420354179853d12161aa44148623119a074c41b405f80be2164205885c80bf017c421840b108d017e08282f3010603e402f887c810721c402fc54b020a2a1c31986ad00be21ec43e884d0542143429e405f85e603e4425886f10e20a8402ec5970a7d016e07d8015001e0b5c16582d90106016c0ae805d0a6200741bd8157022602240aa8721080e1caa02ec2d705b2005402d800f038207140ae802100ba0f64031805e80bb017416582d7001e006c00a808300b605740e281c1038614c406e84530425037606e80cb00da0cbc05d85090802044404b8ab082bb0aa402e832715b1043619c833d08f9020e00782a90bf60b5c017808b06e60b2c560405d80ba0b5c02d8a690c960aa402d800f038a0434165808307b201740ae83230091057619b82ff15610176154805d00b5055e19d8339075d055639283fe80bb0b2c02e40838552016c165805d010503360e281c10a620ffc5a0831d00c1020e15482d7010606fc41c408380b606bc086804f002a006c16b82d91052209441e882f107620cc413824b03a2165c0ab40618ab62aca02dc2a90bf6003a00ac00f17c6005202cc26315ce0cda00ac2a90596003c2fd815d05520b5c0cb80cd0792003c2fd81c50202016c02c808905960f7c089801500bb075c558405b810602cc045833700ba112a02cc05900b60b5c00d82a9032e03340eb883a80b70b5c1548197019a01640df889705b20b5c0cb82a9019a01640df88d505b20b5c00d819707aa0aa406682ff066e06fc165805b046607ca02dc06116562ffc45b86ab11ae0bd430b405985ae016444982d905ae22cc16588af0a96006c458850d032e033415481a90d5218bc02d8249066e0b9c15d405b832e0b5c00d88b105b222cc28680cd0552016c538804f0201016e16c82d71166073c0f988b50b1609e421c405980b203341ea801b05ae0b2c16c82a900b501864fa850d1185016e02d8825107a20bc41d81db1055016e0cb8155066e0b9c181819b00b6092c44c8895113a018435784cb09e5016e0cd8a0d00c2236445c889914ae074431a8619045a08bc04684cb017a02ec278805b02910186030889b0b162272030c1e11176230c46d89f500c206a20f0c50d0b1622f40edc1a91822295a0cdc8d3112e2cac1258a0c82ab099c46988d5112e05540d486a90c5e295c45b4059819a006c16b82cb05b20aa40cd882700b2099c4534059832e224444f88ab11520cdc18188ad0b1618a402c41d785fe096c19b41bf85fe097419b419b819a0f5400d82cb05b20aa40cd88fb11ce23f447b88ef10aa14440cb8267066e2a2418088ff11be15340df419b881a066a0dfca870c661ab40d4c2a10a79066e066819707aa006c16588e511ea23b4150854b033623e42c581a916be046c4dd41a994da18ca0cdc3d50596)) (q (ReplayFast.packedGroup 6 0x104c40e83390c0a0da41ef83c507a2141c02787110fde1f8c06982250a3a169437842258a220a740e9848f14e21acc18a8a32839713240b48635000e201c0e582251049072e0b488070c6a072c3fe822587ba1f441a083d30fc5072e0b4881d0c0a20341558799052207cc3e881cb150a0f2c1f184ff0fde1c4454980d302e61e1c13e82eb03aa296a0e5c799100e007c009875903962b120f9c2ab100e18d400f801306821f8c2928a850396199a0b4c0070b36091c0b481f30c76209449c84ff150a0b9a0f9c169048e18d41e984c903e60f7424982ed078e24e427f85470aae0f845428225049a1f6c1a987d4849b0d0440083530fd108963a587c10f8e1c0c3e1879f0f920a640e9851701a60e641748a3683e7132431a88290b3105a6123863502d207cc1e98317044a0f7426482ec844b18d41e38ba3105a151c1f083dd0992132c12687cd0e961f043e387c309aa145c1cc82250f9109361db83410efe1d4c384824d0fd10ede3bd874d0e0a1f54126c24d00a2034c1db43178c6a2f741ee82ed105a13fc54242ed8fa620241a087e483e7001c2cd8635067a18ec3be805b05d61f9c1738bdd05562a1430f87f30f2214943fa82910fae07541a087c507c61c1c0698bb282d3091c003859b02d21df439c81f305cf0b9c26487f285cf11643a8801f00260aac0e58ac50f2107ce17580070b3618d419e8bdd05562a1430f87f30f2214943fa82910fae07541a087c507c60c5c3834169848e18d419e816907ba0b9c26483d305da0aac30f83e10c120d7c3bc87350f921e3438181d5052206ec06881f28c131f643bf873b10021e4c38482eb03aa0a4418bcb5b01a228d2176c16905ce091c1ee863505560d7c3a587790f1a0a641384169848e1e0c39e83d305d61f7c304880317ba1d541f0829903a20934386816905da0c5a304c635068216661ee87cc85cf091c1ee863507a61d941738bdd0b321b841a086e68b33099458a84f485cf0f74009801910560ce45c942bb867a1822123c0070b320c442098631048e1e9c15cc5570c21091e15c8274827b04f426a84d90a0e0754260413d839e001c209833d091a141c0ea81d3098214741868beb04b21054123808d027a0b9c15d482d861e3022415c3e100dd20a640183410fbd0ebe19c833b0a660eba413c63b0f7e1ef42c687b2904b20542cd87f88ed71dac564467f87aa1c02087c37b003a044c33f810e8c6318c42cc85931039208e19e83391839138619e833909c11dae3b587ff0b261fea3b5c59d0b2a206a0b0c30d09b20582043c01f010d1b261be801f041e1b1e1be801f1272155c10946af867a2b82352c813102e162c40a46a38b22204a34fc52502ad050e00f80130a52050a310c37d003e18820aec0d102b91a7639587290b2e1c9233fc42314bd19de1be801f04ba083a302c33d0c09199e3ac8807158a1e6225bc803096e2052331c33d0672007c0098c4508f5075e003837d003e083c10981d709b20b3c158865d8cba198c3ff858b0ff9198e2c885971039197640c881b0b1a1fea324c2cb0425100639c87250f4610043834493867a124a101c203036a06dc3c9463d83a629c231dc63b103a16543fe463b8b36163c3ff46178c2e20642ce87fc8c6f0df41b784c48c6b0ce44e446319036163c40c4623800e1ef43dd858b0b2e1efc5d187b28c430b3c10946198eaa0ab43dc44c997ba132230bc5990b361fea308c9390c150db62ad8bc506d9182e1be801f041d18263e4861f0e95181626a848a8be3153c55945ef86fa0dd428082ad037e138a2d7c4070e490b8e280818f05c5169619c806506d1160e3e787d10b161f4a260c4c10eed147628e875889930cf419c801f00261324291c52308f915de1f180688a0f141c406456784be083a29fc1b5137d14763a485990ead141e40585990f6d14163d687cf0b321f42281c8171026164c3dc4413902a204c2cc87b887871fe409cc8150b2e204a003c1391376001c4b28339183e285a153c01f0026006400e8bde83f7004c00c8375012e07ea103c37b06ea312a0b5c16b0e7205cc39941438a5a072a043c2d50425001e19c89cf010e001c09c8a00810f081c506836f07861924059808702860ce443682a70cba26c455d89928787081c506808702860dbc19c80130a3a02cc0458125054e19744ee8c4f13850a9e4a2899d082627a20b5c16b02d21eca13ac37d0a05021e1b780130152021a0a1c207141a04e40a180ad132d050e021814306fa007c1078223843e2d3a103c13914020ce450b8207049213d4003c01316660524092836d08b20d7c61b8c21004e24bc4d880a5000e264a103c371040e1f34124813906fa007c3768505001602f4032875503ba1db4127893b0f71081e19c81430dda0d7c1b18945014a26740ee812513d207ae21f83c283bb0dbc009808a828704e419c835f13f104e6283850506be04e40a180a71349050e0a189848273050c4c28043040e141c058837d027227b449e41398a0a14fc0ee8a0d004e2f340f581f1004e09d41a28347008601cc2a88b4f0caa196454882230bd219342ec82a70d2204e435242078a0e02c40d781dd141a0ce44a78369149e081c3a5453f83ba283428281f58d2617a432a8c3683bb050c28380b51309006e00d861103e9050e282853f1572045c03d814303ba26c20a1c50506f6) (ReplayFast.packedGroup 6 0x38e13386d2819f07440e9878080af05740b486350f7e015c3c580cf0f72132430281810f6a1edc380829501c60d043d78525150a1d240e9842881c705a406780e30f661eb41eb813c81c7033c0b483d30f5e091c31a40cf800e05a402d87bb0b2e1ecc2258169000e1eec2cb87b300ae1e2c28c815d0f7e105421084230f621ccc06a80cf0e02038c2828183145605f20c1c1690f760a5c2e6866482fb0f443d740e382d21eec14b80e30f3a05a43dd8007082605743df83530f6e213c26a822481c703540b48007082605743df833d0676155c52c83091272132c26a84c10a0e0bdc0ea862505021a343358a2314561ed429787ae819f05a40ae87bf000e1eec2cb87b308421ec4211873301aa105402b878b052e0f5453d87ae80af05a415587bb0a1a001c2cb87b302d21eec003815d0f7e0ebc3d780570a0a0f143d880cf09fe14c441687b50e6603541ef87010546123c53d86a9082a1a1c0e5857e819f14145598547078a1ec420987bb067218141b4850707be013c38082a3019e1ed4226848f03521aaa067c2a3067209ac0d781c30a3a093453781f680af05a41d787af0f76001c209815d0f7e18d419e801306ba0d043da853100ae06bc0e187610a3a242c12687770d12136412484f280b705a402d80cf01c605f43d9418189921ed431a83db0f5e0d041f187ac82fb1a7c09ec4070f5d038e0b480cf0302033c0b4805b07a61ebc206871c819f016c067819901c6057437940e3864a064c00e83d3032e06640c482b100320f1c071828d039e05f436d82ab027905f61be801f047e0c2209ec13d0e3610343c7413d82fa1034382813d0e6d05f638a86f5027b0bcc14a80d1146a10b2067c0cf02ba0df400f8213059a0ae4396840b0ffd033e1be801f04260b3402d869f111a1c9a02dc00701fe033c09e805b0b2e057410a82a6827b099c0cc83c2819f03fc003805b0b2e05740b4833d0672006420987bf0f6604f438082a303061e740c6862302fa0c3c211882d030e132c26c84d509ce2a74087816309fe13042838477019e0bc40ea87b50c4a1a34511418d82d2016c00385970f6606440c1c15d02d20a243df413d800e016c2cb81690f6605743df80ff02ca0df400f8183031a04f4569830881ff001c02d859702ba05a407f87bf0f6608bc144c44714bd08be003805b0b2e05a407f87b3045e061c36e422f82d203fc003805b0b2e1ecc0c8c165027a06060c886dc827b05a4399879d0a96001c2cb87b30e3a2a1c319840d0f5e19fc179815d02d21efc003841301a204f45d040ff800e016c2cb816502ba007c0098019003a060408b82150cba0f0c5ef8303030a106439c870705721e8c2a582f3045e10043198415174203fc5ab84d90fea07543be4215800e165c0c08165031206640cb86ed0da21bcc366821505721b6a10ac0d106061bb42a582f3150e0af43198415174203fc5ab84d90dd2075436b41818302064c0cc86ce8303007c0098019003a1c940c78bde80b705a41be801f0f7619240b487bb0f2e0c5c02d8181085a1c3a0c5c52f098d06063fd81690f76062c205872880b7001c0b487bb02ba206c18b83c306fa007c30e862f00b61c3c0c0818b0e7e1ca411787a703e7155c49c820e80b7057440d81f301a2034c39f805b0fd907ce3cb8165095d05760b480070ade07cc32e86a502ba162c3dd821505120c5e0cc86ee8513001c2c5831104ea0bf43cb836f003e004c19b82cd055a1dbc04587290eae071c0da89b3023e256a10ac1f302d2001c0ae858b0f7615bc352865d06fa007c1528289037e0b2c10a431184ce1bba144c0070b1605940c4819703261cfc387872901a20a2416587a68513152415e841d0fda10341df87e082bb001c0f9856f0cba05a43de881902ba0a241ef871105460c440b2818903261d0439580d101da0b2c2fa87a90c5e1534543431182d21ef40ae82d70622001c0f9856f0d4a05a43de815d054a06fc32e828906f600641ba801d08960f142188301066e0b2c133809f118d0c4600381f30ade1a940b487bd06220a2a144c2890fc605a43de815d000e07cc2b786350b060d044038315854a006400e85fb05960332144c1f302d21ef4003856f0d4a0a24188c2670de10a262b7800703e605a43de815d0a660c3432e82a505120cda186c37d06f60bf4030428983321bc20aec15d0fc607cc003856f0cba18d41e8835f0b0505763cc81690f7a001c0f9856f0d4a1974186828902b90c363cc8759061a06d43b8430d969626fa0aec1690f7a001c0f9856f0d4a19741be837b06760ab41318205035e057427a833705fa0db20aec1650312065c3a0815d0e210a263788289050a099c0cc833685cf18d41e383dd0fde1f441a0880714c60d4c40641f3800e0a440f983e307ba0f5c38883cb0ffa0aac3f187ef0f32105c0698295145619b422083b483e7132414881f30fa10a4600384c906fa0dbc2b084c713a909f61be837b0a4e2acc165855a848f13241ee87b506821eb20b4c635000e0c440b4856f0b1e209c31883dd07a613243e887e30682201a112c007067a073c24683530a0d072e20984cb09b21354260850703aa288a0b4c60b000e0c440e58169103a104c30285070c2e0894282830d09b216142108246849b104c0e981d10a0e124c260424786a61fba112c1690396206400386170622)))) (q (q (q (ReplayFast.packedGroup 6 0x21e1be8086838714b436c406980d21b720ddc01f003a004c00c8bdf0376070c00381cf80ce072e19e833b0ac9070e03486dd00ce16540dfc5f10de506ee03486dd00ce15a429080070b3a1bba0d6c6a30ff106a629085f082af14ac0ab41a3949a28aa0c4c33d0312122a036c63509920f7409e40698c42019e033801300321454034806d07b21b84378840700ce1454009801900d201b41ef86e483371d443f9879103a606e41494197882a106c20b874101c21fba0c5c37d06de1314331418986fa004c00c8375003a078c1e684dc82df0cf419d8306821f1c043dd84790f61040e40987eb08f21c32033c6ed00ce1bc2070c33b01c20ef2067c2a30a750276151829b0f75019e08180cf013a15bc028801f0026006400e80670b822f7c1eb84070dc1019e08180670d9a0ce41b4804f00a216242da83c50dde1b8c28684788207027419e861f0ade0df419c801300320dd437486df0a2a01ac081819b09c61b5c268835f1429040e374856f0676081c18583530dc5033e04e854900a2162419e861f003e004c00c801d0b6e16ec067851500d61ba43778bdf0a1a14e435486c502a6027c368819b0dad033e02885bb0b6e0ab404e85490b120cf430f8339003e004c00c801d06d2019c02786e90dde2f7c36682a300ba1aa435986c50b9e054c04f86d10dae0c84371841701e22efc0b786db059a1b3a04fc4d116c902760288197013a014404f86f30b46169c067810f0dba05940288589003e004c00c801d0dde2f7c36b829d0a1a05b40b882eb0a761b4436786a9061e035c31781590206042c5f686da80cf0ce4033410f803e004c00c801d0375019e0338368813f027437980cf00a2168c37786dd058e1b5a04ec10f06ea006404e809f03f61452087c18903460dd400c809f03b202740288339003e004c00e810f06d2013c37985a30b4e13640c983e709de12c40c58baf040a0a3c0d481ad03771b745ef81730d9906b60d687b10fda19043d041ad81e21c0437f86410e1d06a602885890bea17f431786b517ee1eec24e87a683170df41b7833d0676062c52c41a380a2065e2d486f2832705a419d80e1077a1114626416982d201443de415d80a2057440e4191896e1db20c6c4ff0b0106260c486ed06fa007c353418983121bbc28a8013003206420c4c6f1031a014436982490a6e14340c985bf031214540278a7083271b4c124833d09d2122c28a86e9009e18f20c8c57700d90636197805083130cf40e881d30dae136c374418380a216243f58813102e1cf42868bff0a920bec20e869b0d510606174831882f70cf419c8522820305ec0804179852a09ca0b0c387098d057e015834682a7163457141518546123a09cc2b102a1043e0ec81a281c7095c2f040db8a42128a028c55d00a1033e12c816080b7125c215405986ce2c7a02bc05102d21ef402b825b0de1015e00380510ffa05a43de815d103a015c09c837d003e004c1ba84df14c6201c02c87590ee207242414059867a187a02bc3030672007c00c826704ba098c26a81e500ae2e4c1b487d080af004c00c8c5680a3001c14880510786197402b805b06fa007c02c81d70612084a02cc0070522014400f801300320074377859717bd014602883df00b2015c02d815d003e004c07180cf0e26036c3b9827505fa0b2c16683370f361cb415681670eb6071c0af40e380b2015c0bc80e3021e1b1c166888e81c705e402c805700b605743a180db0602054c0d6815d00b6004c071814901761bca0a9c153089505e602c805700b6057431a8013019e1d0c18080db0516056400580e30292022439640e382ba015c02d8337055a1d6c00f801305ae1e6c3b981c70a7d036e13386f2819f1b2402cc05100ae016c0ae8019102e0f1406787eb00b20924071879505960b5c3d28727021e0f7c38682a301a605e439e8ba30846132c06d808d153a08ec13087830eaa0744118417982ce04144ef40e380a2038c1ef870c81c7033c212842c819f0a44409405180a218d41af87cc80b3015c0ae88170606016c0b48337054a18643ca8a6b0ed90146148805700b6057431a833d00a20ab413185010c3e095419b881b101e1e2418082fd061a14340ea87430f56016417685330f360a5c427818880b3098c156805908e213d2028c29100ae016c02880cf0eae038c2868a89051e0a943a38a810a79033e06787cf05421b7c1338a890d8e1d94152877904e21e32067c6050c6a05e415781bf1512092413386ef0a1a033c1b08a7082f318140bc870f053e0c4454486c7054a1e143cb82710edd05e6009801900de0dd428682a10302087c0e881831512063418f824b0daa02f40bc80a2831b0a9437e82710df1060e1248267063e1b320c0c50d0302092412e86fb0f02074c18f418195120a94363877514d61d72028c0510522057440d875b03021e6c535877283030c5402b40518522015c02d815d0c6a001c0c0881b05da20242c1875b0a1a060c0df878903a201443cd853307aa0c34389833704920c7a028c1b900a206261ea871280a310e40288912830720243ad801f00260a941c78ac50f3506060c180130032015c02d829103020abc0378635031202fc58a88648313060415286ef0da61b9c24286d8830719dc02b418180260064544826700da14520bec2030ea61d1c0dd8744827b1b9c36f83410dc1) (ReplayFast.packedGroup 6 0x19c1ef801307a20b641b7808b00ba1efc38087af07ba02741e287b101a60b643dd871d00be0dec00e82d3022629ec20e8089030e1cca081c2dd013d03be3ad87570b261d2204fc33900ce0da4033805f00ca013c04f83df00ba0f741e883c505b603bc3c5879b0f1e1e5c2c98511000e16c408140ef82861aac3598a610b9e054c04e80ef02f2034c3ea41538e261c3c38086f70b26144c0dc800702a61c220bcc51f02f1050e0a1851f031202740ed81a883131c4c38781890e01050e3f08143164d06a60d487bb0e021ec414b80f8835322240d480f90e26062438741a98fe21fb40c4c593164d04ae19c8368813f04ac2a9809f05bd060639f87330b261d0a0a1c7e50fc2164c3d7412b817e032404f805d00be0df400f85030ace0174064809f0a060d942c484f481931484559409f86f6007404f82cf0225027e1b2805f033210cc033835d06de0ce4009808b0d7609845a5809f02fa032404d83688193017c35d809312a2259c4b6812b154d027e19e8339019101762a7809f00ce017c2d28ab30286017407140cd86fa0dbc00f80130032007426281c70b460b44066417186fa0dbc1ba82c90111056602f833904ca13ac23d88231695055e3a687570e9e1d6c397848103c1054e19e83390a5215ac23b413d8e5a1ca42c9871c81c705f44df40d9835a205a06bc2cd0115027e19e833b03c5020e286829d159a14ea036c5a900ba0df400f81f304de017c2d480510ee20b8c535875880d30ce419d8ae480cf0d7c007405d8a5217c2007c0670f8a003c3d687cd00d201b43e7859d053a001c041809f0b3e1f4406b827b0c7e1ab402e40d78fa21eb43e7829d0b3a017c1be801f0026006400e816502e205b438f8735061e035c02e86b50ba206043cf810b02b2025c10740bf8396001a036c7ad017a01b43e940698f9a003c033808300d202f62d181a902d101a6033800f0f9a020c3d687c50f9e167414e80070b3e1f4404f805d0d6a174405e806916aa1cd2034c067001e1eb43e68083013e035c02f817f00d102f602f816502da1cd406b8069975a01a43a5409f87d61f143e787ad0b3a001c2cf87d10a1a1c0c06786b50ba205cc14e805f067a0cec5a982c706361cd43bc82e9152a1e7c0718a590a5e06ea041c7ad0f8a1f4c2ca800700da1f3c2e087c50fa6020c0ab87c081070a741778595003e004c00c801d174a0704354871f05aa18a43cf406d8b2a001c2d687d100da1b2c2e884070f82027c5ac81730105027e14d808387b61c0a036cbe502a6105420b873501c21f0a007c06700be003c03680830606168420c85f10a5614841f54083801e019c3e287d30f9a16cc003859101b61f3a037c08b0d7501b602f825b0c15003e3e88051001e16a43e6400f8fa201442c4806700be0dec009801906ea1f4c2a4800f0e96020c21387c301b21f2405f87cf0b7a143413385390d521b1404f806d0ef21cd40c2845f012e01bc05e40d981061f4402880d90fa61f143e184170fa2152402885890f9e16f4150849300ba1de435482f90d3503662db818881071f440288083017f16dc3e640838fa21f4c02885890f8a007c0098019003a1f3c28685390d521b140a9873501c210545df840b0f3e0b3438f400f8fa21f4c2a480510b12019c3e281e7055a1f342db82bb0f9e1434041800f0d521b1404f81530ef20c8439a400f964e033c3c6870301b2003a041c7cf0a1a01442c487c3082e1b0c2a480510b12017c04f806d0ae61de439a84cb01c5019e03387cc80db0bec20e8be680cf020c3a580bf0f9e0a8403385890b7616c42d387ad0fa21f4c177850d0a761aa435886ab0d6a1b1430a86530ba22d7409e87c700da0c6209ec4cb0a921f3c28685890e960a8409e81bf89de12c42b14067810602fc3e780510fa2019c0ddc74b0f8e007c00981c909061d9209ec05f04be1de44918764817f1d2c02f833d00260cec00c85b507c20f1c028870300de1f0c3e8829f01a614842f885090fa6151c2a9879f05ea02fc3d6813d04be1de40e885c9145904f602887d106ca13d205fc05f06de004c1338199017e0b6c045408381061f3c2da89a700a21f42041c33d0c3e017c132808300a21f4403387c7027a1eb40cc85ef06ca13c209ec50f00a21f44003829d0b2614f43e986ab0be22984296878d144a1d92041c1e70576017c2c485bb0b62169c3d687d10fa60a74286854905de14ec35486b50d8a17445f28575013e132c3bc80e30e6a10743e183c90d421c0a036c0670fa201442dd87ad00d3093c3b2406780be0dbc2d88529097a075c00385f10fa6164c3d6826703320b6c55a86ba80bf073c0dd806d00be1b84033852b0be201a40e78083000d01b61e9806c80bf0e8c31a81c3037606fc1f0805f027906fe0e181bb03f60f1c0df805f074601a40e78635000e1b9c17683410b261f3a0dfc1cf0376019c19d854f14fd017e03481cf000e017c0338529037d07ee0e183a3039e06ec03683e8838701a40dd83dd07be070c14d829d0e1d070e03381c303f614a437341fb80d21bb40e7800700ce0cf419c81fb0b26270440241fb80ce17c40fd88088387019c10186ef040a070c2f84205839e001c03485930de5080e377851b0a7a2f4435541fb8dda019c0fbc33d1579078e296850883b31dbc3b987670e621da414e81e083af0cf419c84bd08fd)) (q (ReplayFast.packedGroup 6 0x185429984d71566118c2a3808280a3017c033815306720da402780630026001c00e81690b82181400f80610002027402887bb0f6a1d243db805d0d62185426b81b70ec1014602f806702a60ce41b4804f00c6004c003801d02d21704302801f00c20004032816b02e601443fd87f50a1a0ebc0cd4065800e027400f833900ce0da40278001003a01940c983c10e6e1f643f080d10a1e0fda032c007013a019c19c8369009e017c031801f00c20194003809d0672019c1b4804f06ba1d5c3f6880b01e217e430a83e509ad019600e800702d2162413f406180ce0004003801d0f7a1f8c3fe875910321c4440383c102e60a6428787ef01a60fda00fc007003a05a42e0806700be0ce41b48063009e00041d18051003e1ef43fe875910321c44403874102da0bfc03086b2803f019c02f833906d2018c003801d02d217041d18051009e162400f816b00c21acc5fe84070ff501862e780ea803f019c02f833906d2018c20387068027019c02f833906d2018c00e800702d216242d383d10892004c382870f0e021c44389851700ba0bbc2a486a90d560184362865316ba132c0df401380ce0ce400e800702d20f141e88369009e162400987e310321fbc28884788027019c00e800702d20f440a980010b12004c3ec87e10e9a13dc3b34013800e0274033833906d2013c00e81690b4e0f1400085890026201440d87ed01f215242fb8653184a1dba009c06702a600740038169078a00042c480130e9e1fa427b87688027019c19c83690a2e00740038169009e162423c400180020ce4009837108f5004e000817b00ce0d7419e833908fa14c4297850b08f6116400e800702d2162402f815902a613941b4804f00c6004c17082e50b0e17041e2810f003e055c0ec824f184200b44de401f80be007c0808afa80270cf419c800108fa14c400e800705ca019c02f833906d20d7422c81170b96004c0588960802700040bd806706ba017c22c801d000e05a419c833d08fa14bc1b48063088a0f9c1dd853102a60adc2e0857d00a205641ba8013159e02ea009c05f06f60dd40528c21072600b432a8b831311000600e800702d20cec032801302b2000422285c10af615e45e284ee8027019c00e805f0b4a062a000c06700be0074003816902a6004c33184e506720da4052807102b20d7422c806918420e4c00086550bd2263c52289c680d3268c4ff8a1b0086294a009c06706ba116400981170b962582009c06700be0ce41b48063009e054c00e800702d20194034801f002601b422483c503ba071c037817102dd01be00e800702d2162439089f50e461ca423c86f480db007402b406580ce007403483dd00ae007400381690a82019c357805f0b4a033202ec01d000e05a42c4850d019e14ec14e870080330f5c0334007803a001c033815300d20df41b783af098e0062028c3e7187a038200cc339169611ec07140078032007400385ab00a21f8c2d58051003a0b9c00e833900ce20641e283df0fde0da438880d3009e12e2003c381000d015e02b8064800f006402e806d000e16a4393806d03ba192a02bc88d0b5e1c82003c303003a001c03783c30272071402b818c80df017c13384f480db007402f8199031e0cc402880658fc601b4395405d80320074032806f00b901c602f833901b501be02f818f06de0664032837d098a131c2d4846b000e03fc34e87e300db10243fe406580be0df41b782670989017600c801d06fa0dbc09c84c5098e16a45448051054a206403687988033007402f815d003206642dd806700c218dc02e40618672017c1b480b3017d017600c805f003a05742dc806706720da42f385a50b760f1422281990d761d5440a8183155e056a00cc06700be0ce400c806306d1006600e805d003a0dec030805f02ba16f4133815306fa0064559855b0596007402f837d06de007c0098087038e1aec08684c68033017c00e815d06de01842de826706fa004c00c853105ae022c26386ba803300741bd806102ba16f429a83e708b2017c133815306ba0cac03286bb0176139423884510032025c13a807100de0b3404487170e3606d438c406f984200ac4ad4019803e00641ba80a303ca1a5c0704065810e09d2030c01d02ba01742a0835d003a057409585b700be019413e806f06fa0dec31b86bb00c2021e1b7801301ad01be00e805f06fa0dbc00f80130166026c26284e1039a06440be809312e50176198815c803b021c0e5806f003a027c02e836f0026001c06c85211566022c0b8872680df0d9402e805f06ea01bc29085ad0192151427684f5050a097c254406f86ca007404f805d00be0dbc00981cb000e1dac133806e81b702c41b4401d813e0174033805f0396001c00e819507c61daa00ec06706720da404f806700ba072c077801d033e001c02f801f0026019406d80d903ee072416c80e2803b001c02f837b06720dd400e81850ed6151406483cb06d20a1c1418553084e02ac089816281df072c02f809f00ba001c29080d90ed6099c2b684f4817f0d7419c8369088a2c9204fc06707ba027c081806705b201740a180ef0a0602fa077c01d00260b641b7808b0a5a017c1bd801f0b620f740fb8007027a054c07781c905a6044c0448187030205e42c987a70ede041440241798f561dcc4048105820a06dc4d441538b4a017a0a1c09f0206) (ReplayFast.packedGroup 6 0x294c1ca897b0caa0ff42f48b2f146204a410f8009858a07f2002c02f006e26dc054843f137e254c059897d011e246404d804512ee0e5432b86550cbe18ac3068099071a12ac1218ac30252001422a82c512fe2a8c1f781df01ee107a002c60f0c0219c410c808912d605d40bb83f50192041c35b8313082212cc0048005079e06f204cc43f013625dc1ca8657151608644c184ef171a02640a78253130a116422d84610abe25ac162843f072a195c3388a8f0746192c21b830512fe0fc422284fd120618e415f408f92a6023c0568976818325a40168966815300bc4c08037815203040678aaf136e00dc1c280d91652278206cc043087e09241dc839513de294c32a84ab13d617a4518821f01af082448f40cf818226dc0548aaf070a10fc1ca86570ce2311c4ca85db189103064ea80a9136e26fc05980c1019b2abc4f240c1971a285430981eb133500b6231802c809710fc1ca865707de197c30686550c56180408d804b025a042421d8c0c806f10fc55d803710ce19d462440a9936e26fc054804300aa252c059832912820c7449b40a9937e02a449440b38ca200b2054c9b70646023c32b86470166303c0608a47131e02a44e340c1940a11d44cd40b3934211d45054059867e194423d836910bd015619186550bd228c43268c1703aa0d8c5b786590bb2195c3388b3f025e04c40218a67087e00945c78b1303de059c58e404186be00fc0138115182e015412883468037010c1c98655169e17a400d8b2e805f00bc0208b2112c10106017804112c100b61af8b73005a2a32020c9b7137e010449480ad087e0d8c01f8323004a045432b86550cb203a407386710bd219342ec8b6f00aa07a44e4842f022e263c55b8a67163901064db843f067e0d7c5b9802d06d2195c32a86590c8e17641a38345074624a422c864d070e00fc08a805516de03940db81b903660ec43b188eb0b8e0fa429380c1055613ac1d0402f808201644b089b7070e02cc0178149188e045c4e4836715be0e8c15989d1086e19bc4c785e9026502ce4df89b70166271a02cc041136e0334067898312ee25f41dc843f00660d9c4a98bd30696192c32b83a30ce2312421b896b12fe0e2c02c40cf936e271c21f89d707720e5432b8671019e2b7c1d18c49041a03465578994819f08344cd40cd938e26fc059c929011f0c8c59e800681172abc4994041936e01040478961070e26fc01684cb06be121c610820d131e2aec0218a670116282405989e0811f26dc4df8b731252271c1ac86588083010401689be808303344db89bf13ae25841af8b730cae191c1a3845d068a195432685e9011e08344c580770086299c0208a3116fe09141ab408f83ea08344c7408b96e6195432685e906be010c533808f14622dfc0458356819b0334013802d124103364df892906be26dc5b986570c8e0d1c32c85d9179629044bb835f136e06dc22c843f067e0e1c25384c3098e13cc2d8836911e1032603c8b38817f0d9c2bd8aad10920fec1fc8b1a809306ac5bd8b9718aa0122033c067147902f6094821f06b502ee2f689be8003000457440b38002290a051c00107fd027e0008b22813b125c03a8029043a2d342f285dd0bbe100c5c240998c361a5460c409786be218204ac3551651022e07982210cd2288a043c6550bd22f5202ec47300b9021625084e50669020e09b855480e3195c10f8c5106d50086000803514962ebc0d583270132025411980210ab20e7c5e2406f894e2f82034c077004a0d8c32b86550bd219345188b2f182e2dbc5e58229099e08ac06a81ef06d62fbc034406d80ee009401f83630cae195432c85e90c9a17645188b2f182e2dbc02a81d505ee03540f785f30c5a181c3488489089e0dac5c083f5027501a62f983f51405006e2a881d506c62f2c4f8829f0035019e1bf8aac80af009c02b4065807e0d8c0398bcb1842195c0f38459034d018e61084870a3608f2030c3630726125c08c405f874e308202ec35107460e1c21784c7022e08da02bc363186e2f2c61084870aa2195432c851b089a19342ec846716de2e7c34280d3053e0ed200fc363186e308424385510caa196428d844d0c9a17642338b6f173e19f406981a2803b125435c4019826e04745174013814e0212007c04308dd001e1b18a3e800318d41b7837d0002007400984bf000e05a419c8019001e007c222844906d2179c0c8805193fa26845288a18803f0cf4003801d002605a42e1833b0b8a150452c827480330d7403340138026006400e800702d2004c2da805700a200741be837b000e004c05e816900ce0ce42a08ab30ab616d41ba83cb084e0da41b7801f000205940b5810b02b6026c263800a80a3017400e837d06f6001c00980bd02d2019c19c85411566156c2da83750796109c1b4804f00a2162402f87ff0f661f5c3fe87e70ea204440fc873902021df202ec007003a01743d784070f790176009801d000e05a403385411566151c1e5801f017a0a6c02e8407103a1fbc0cb80d302a9017600f829b00260074003816900ce15045598547017a0f2c3f287d501a6105c0aa405182a6019a00fc01d000e05a400985b500ce0f8c1eb87110e0e101c38240138002007400381690b12017c19c806702a60da4027806300261704302801f00c20144382870f0e021c2437b870b053a01743af86b10dfa))) (q (q (ReplayFast.packedGroup 6 0x2cea002c9c7002a26fc58785dd0bd20014349800d0bbe195c10b801113362f6c5e189b71616283a008c015137e003413c8940800b001450a800d802a26fc0028025042e00a459d835d161e17742f486930bbe195c13c800d17b626dc019801e801b247404e8bdb1786252c4db89470706129c1c58b01013e11a41a68349001a004457581230686115a012c00513ad004e21f811f1855001e10d8693044e17ac26985df15160e54040840b04a500160028013140a26fc58785df0cae178c33985dd0bfe001c4cd821704f2306450b802512820e340268a9901f62c2c55280ab0892150c07e89e5141e04a408b83f50cb610d420780c3103e12e443d4013800a001c00989c6804b2f6c4db40138026005c4db89bf042e2f6a00bc26d131d004e4df8279125100160038003000a254c4df897712fa09b46058918800f271c00a8007002e26fc58780250bba004c50b8a0f088a009a009c9bf161e1774012802d00660d9c4e882b306ce28841b98445002500b64df8b0f0bba00a4100835d0059004e2bd8012805b12c41b985e90086024410f80d713a1009e2bd84ab0025009610b8029004310f41f94017802a10d41cd89be802b000c4b04013808617a43268091017a2cba003c013127e001c0098015002e010c5e18395087a26fc4a7894712962c3c272857b0712177433d8b34802f02ec32b4015802a004e0098017022e2b5a00bc0130006023405c84cb00460d8c021839d136e005c010864f072210cc21e819d141a177c03e80090baa014c19881a480430e741b186570caa196403685df0bd217645be401780460d8c5688073167619541258b8a80270d8c00384cb000600140b2801312f225c403683910c9e10f401789748027001c0028165099626fc1b1804313e600940f6806d0bae1754301864f0bd219340048091176e2dbc09a80c90442113c009848909f209043474007800e24a200ac0031231001e1b18007004608044de821d0029001e001895d1816256a001c07b00062f6400b8b93000d007e609898e802f01ec00b8002801317a43268044800f2abc03d800300121afc00340098012272200ec43f136d005e093842e802717a43268a3116fe088422784890d16127a003c00700f6000c0048017003a26ac0098986803b002400b807b0006007400f8013131d007e4c689cb06ee2aac4e6401d9492029c01c898c802f26bc021807707ea0e4c0388b4e800f01ec00180170012001c57989d5135e02c41bb8a47139a184c4c64007938e24a41c986590bb2001c4df401780f6000c5ec81651252005c1c986550bd21af403489bc802f0e4c03689be801301ec00189af0042002401a8079002e009c61b855117960194610865703a6031402d80c8802f00841bb8009006a007405a8a691042005c51484ba802f07fc0218aed002e071c16b822304d1007601080090962002c00e891b0162052a00ec0210012010c61b8b4f003a195a004c02d135e013c258816506ee002400f8040808b2cbc5188b7f06ae0bdc0ea80d5027613ec303402d97b200b2020c4cd137900b62668920803b00740644021805a00844d789d502ca0e1c022802701062e54199834708b210f425680c9092a130c27589d8804300b40b28021138d00be0428a0c805b24a457989d48043009c5e581ed00ad007e05a805880130e4c32a864d16de154432c85d9004e2e7c5e580d303e2017a001c005000626dc004843f010e0e52004caab131d000e00289b70006007c010895300ee010c21f832913060e5432b8655056a17a41f68a31165e087c094800912d500864db8021005a010c1948385011d00b61c289a3171a21b44ca4021804210fc4eb83b9072a19542f48a31043e00b404a89c6805b272401789288043268c5c680d0803f00140018961136e007c04489d4803f007c0108a1306be0142010c9b7035e00841b180b314a2263a00fc01f13aa00864db89d712522c844c783b9138d007e20a81af003e2722001c00500aa25844db843f004200b41c280dd0006010424b8b8d072a195c0258b8109620264054404b870a21b46238934808326dc010802d00060e14623894c8007037419f84b1087e0d8c19186550c9a2dbc4eb8497171a01041d982a90006045427787cb0fee0f741e888110fba054428886ab0cc20ea2020c38510da26b2016c4b1087e01040258497015a2e341ca802d0cae01745c0808b0133029427786ea8097026423a84b10016281c4a1804b014a279c0928a68813328445148948808312c40208b8d005a033202ecaaf13c5010619186590bb2195432686570c8e12c421f81af139a01040054021936e00841c2805d0112311c4a5405d804201744db402180420262059c01f141d026601689ca80ab00144b08099070a0154258802d1391026602a8099136d02a64a68b8d10da24da04cc9d7171a023e43689ae80ab01544db808f01320224108894a81132c445658aef08e6045c1ae83a307560eb40a684a5011102665098a271281023e047805d8646195c33889d5087e2bbc581805c811f008450940898aba058202ac02d00430084524404184920102022c475131d00de00589a0803f009c00f402f83ea0d7c6278027003500b6056800a800b00144db80a900860ca421f802f006e26fc02a802d12d624641ca83670caa0dcc442402d805a010c194843f0182) (ReplayFast.packedGroup 5 0x408e8937022e307c4db80af01be190c006864f06be005403a8005035e195c32a86470932057c28d8405074a189c16180011259003600089268017000400a800d0016004e49288e91389002e005800d80420034007c015150600145e389ca801b008400281af002a307c000811d00ae24ac5e38936800f1b042048a7880072504000c003000e00140098000800f26dc002800103fe00c40d58571058208b413b8699000a000c0038015001e26bc2368ad90196028a003c0010136263a001c015000612d44e44001938e000c00a8027001a005c00380050062007c1ca839313ae10cc1ae81ab003a00040248b9702fe315413b8b88803f0054013800d002e000c10d84d3043e001c0028aa913ad00360068015023e26da006c9c7002a000c10d80810bba17a40068b2f0252001c2ef8657072a10cc0138005003b275c60c8bc313b202fc4e8400d8006005410d80810bbe195c1ca800d06ba0014018801f0039009e4e48003002a0d7c0158201138d002e00a835f0015003610d8452801712c4015800b04020e5a001c9d5000a000c00684730ae20012006c003002a025c4e44003800a28e4013800d002a0014001864b1392271c0fa811d131e11944d74027800a28e4010c9c900332ae400a400d803200340108a1e803300640064021800a28e400c8a15012e0052006c00d13aa28e4002400d939200844e38015005600140d7800c804b082c0af4021804226dc4eb8b09131d008600a80250042307c50a4025806e284a010c00500422be44cd4021983e005200cc2390009004e1b3849a802302bc5a14005800625840098c1f136e0064009835f000a00440494019800a004c1af8093011a12d4430888116d6009a009c9bf0052272400989b700520014010821d003200b44948363004a0e4a016c029136e087400c802f005a221c03e8033006a02844c74035933e30e44f540339342028450c402f805226dc10e801900ea10d4616807d004e0d8c01f81150c9e195432c864d0bb22dbc54d80d3076607bc0d880ed0b8e031c2fb4027923a252c61c893680330d9c0a3802f0032009c50c401986ce03ec05b803300d6011c01d899114ba00643418141135d00be04d89a1004f08d40a24021800a26dc014807f0bbe195c0178379004e2f0c4a3802112960e0c0378c19129d0086014807f0bba17a459781291462087c04e8021129a019c4a7402f805201fc2ef8657000a26dc0138c2d00e600b648e80a1128d009e0198367016e03ec07a85d305810096034806c802302bc196867903ce2b42002c9c7000a0052006c35f186e19542f4864d14622dfc1108062800b00141af802b069e)) (q (ReplayFast.packedGroup 3 0xd8c00281af0921000e0038249002a002c001802306c600140d7801a800f00540058003003a001c0008013001d001e1b18015168e01d455c8443000e003400b8061007a009400440038016000c00a8ab9001a17a459781290002110c49b8c1f136e0484002400d86be00543228655093210245b1400b801a263400a800b003200741b18b47136e003400f80af023a045c1c8864f08660cb400881a1027e278a00fc00b00320d8c00a8b47136e00fc32c85d91536079c340401d95ae005200cc003001b005425a800d002f005400281af183e015a006c015096a000400b800d1255005e000891a801b00541af800b0032) (q (ReplayFast.packedGroup 1 0x1400a8001000623a44e38363168e26dc56881e70d02263a002c887000e0e4a001c0150002000c0028ad103ce276c4ea4001800224a2003c0151542) (ReplayFast.packedGroup 0 0x106c6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok17668 : (runProg 6 (evenMask 217) (s17668,get4 s17668 0) p17668).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z884 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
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
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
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
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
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
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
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
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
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
  have Z4033 := (m.poolC true [7, 55] [4] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4329 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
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
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4605 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4709 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z6217 := (m.poolC false [9, 51] [24] 0 0 (by decide))
  have Z6218 := (m.poolC false [9, 51] [24] 1 0 (by decide))
  have Z6219 := (m.poolC false [9, 51] [58] 0 0 (by decide))
  have Z6220 := (m.poolC false [9, 51] [58] 0 1 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  intro h8 h10 h38 h46 h52 h56 h74 h85 h86 h94 h99 h104 h108 h116
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u30 := (R u94 Z1500 94)
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u110 := (R u46 Z2329 46)
  have u57 := Z2912
  have u121 := Z2913
  have u25 := (R (R (R (R Z6217 u10 10) u52 52) u74 74) u116 116)
  have u89 := (R (R (R (R Z6218 u10 10) u52 52) u74 74) u116 116)
  have u59 := (R (R (R (R Z6219 u10 10) u52 52) u74 74) u116 116)
  have u123 := (R (R (R (R Z6220 u10 10) u52 52) u74 74) u116 116)
  have u35 := (R (R (R (R (R Z7261 u10 10) u52 52) u74 74) u99 99) u116 116)
  have u40 := (R (R (R (R (R Z7268 u10 10) u52 52) u74 74) u104 104) u116 116)
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have u33 := (R u37 (R u35 (R u1 Z1672 1) 35) 37)
  have u39 := (R u40 (R u37 (R u35 Z1959 35) 37) 40)
  have good : Claims4 f s17668 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4676,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1029,(R (R Z7485 u52 52) u116 116),Z1029,Z1029⟩,(R u101 Z2322 101),Z3443⟩,⟨⟨(R (R Z271 u8 8) u38 38),(R (R Z4890 u8 8) u56 56),(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,(R (R u27 (R Z1377 u25 25) 27) u59 59),(R Z2593 u116 116),Z3778⟩,⟨⟨(R Z612 u74 74),(R Z5676 u56 56),(R Z612 u74 74),(R Z612 u74 74)⟩,(R u91 Z1585 91),(R u121 Z2932 121),Z4080⟩,⟨⟨Z809,(R (R Z7031 u52 52) u116 116),Z809,Z809⟩,(R u101 (R Z1904 u69 69) 101),(R Z3259 u123 123),Z4404⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R (R Z4747 u8 8) u56 56),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z1154,(R (R Z7850 u52 52) u116 116),Z1154,Z1154⟩,Z2414,Z3568⟩,⟨⟨(R Z350 u69 69),(R Z5092 u86 86),(R Z350 u69 69),(R Z350 u69 69)⟩,(R u27 Z1403 27),(R u101 Z2729 101),Z3835⟩,⟨⟨Z699,(R (R Z6750 u10 10) u74 74),Z699,Z699⟩,(R Z1632 u30 30),(R u121 Z2973 121),Z4156⟩,⟨⟨Z827,(R (R Z7167 u52 52) u116 116),Z827,Z827⟩,Z2112,Z3294,Z4484⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z4776 u8 8),(R u1 Z99 1),(R u1 Z99 1)⟩,(R u85 Z1188 85),(R u46 Z2451 46),Z3619⟩,⟨⟨Z406,(R Z5161 u56 56),Z406,Z406⟩,(R u94 (R u85 Z1475 85) 94),(R Z2801 u86 86),Z3879⟩,⟨⟨Z753,(R (R Z6844 u52 52) u116 116),Z753,Z753⟩,Z1726,(R u108 Z3090 108),Z4248⟩,⟨⟨Z918,(R (R Z7213 u10 10) u74 74),Z918,Z918⟩,(R u108 Z2251 108),Z3313,Z4556⟩⟩,⟨⟨⟨Z184,(R (R Z4864 u8 8) u56 56),Z184,Z184⟩,Z1244,Z2559,Z3708⟩,⟨⟨(R u91 Z557 91),(R Z5281 u56 56),(R u91 Z557 91),(R u91 Z557 91)⟩,(R u94 (R Z1548 u86 86) 94),Z2856,(R Z4016 u8 8)⟩,⟨⟨Z775,(R (R (R (R Z6913 u10 10) u52 52) u74 74) u116 116),Z775,Z775⟩,(R u35 Z1822 35),(R u46 Z3172 46),(R Z4328 u86 86)⟩,⟨⟨(R u91 Z979 91),(R (R Z7339 u52 52) u116 116),(R u91 Z979 91),(R u91 Z979 91)⟩,(R u108 Z2268 108),Z3375,Z4612⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4692,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z1040 u116 116),(R (R Z7678 u52 52) u116 116),(R Z1040 u116 116),(R Z1040 u116 116)⟩,(R u46 Z2342 46),Z3465⟩,⟨⟨(R (R Z297 u69 69) u86 86),Z4988,(R (R Z297 u69 69) u86 86),(R (R Z297 u69 69) u86 86)⟩,(R u91 Z1387 91),(R (R Z2616 u52 52) u59 59),Z3786⟩,⟨⟨Z642,(R Z5803 u56 56),Z642,Z642⟩,(R u91 Z1592 91),(R (R u121 (R Z2945 u89 89) 121) u123 123),Z4100⟩,⟨⟨Z813,(R (R Z7039 u10 10) u74 74),Z813,Z813⟩,(R u101 Z1998 101),Z3264,Z4420⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4754 u8 8),(R u1 Z41 1),(R u1 Z41 1)⟩,Z1167,Z2430,Z3577⟩,⟨⟨Z382,(R Z5099 u86 86),Z382,Z382⟩,(R u91 Z1423 91),(R u101 Z2740 101),Z3858⟩,⟨⟨Z724,(R (R (R (R Z6760 u10 10) u52 52) u74 74) u116 116),Z724,Z724⟩,Z1640,(R u121 Z2977 121),Z4180⟩,⟨⟨(R u65 Z859 65),(R (R Z7174 u10 10) u74 74),(R u65 Z859 65),(R u65 Z859 65)⟩,(R (R Z2141 u10 10) u44 44),Z3299,Z4508⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4783 u8 8),(R u65 Z117 65),(R u65 Z117 65)⟩,Z1201,(R u108 Z2480 108),Z3635⟩,⟨⟨(R u65 Z443 65),Z5172,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u94 Z1483 94),(R Z2805 u86 86),Z3885⟩,⟨⟨Z758,Z6876,Z758,Z758⟩,Z1759,(R u57 Z3106 57),Z4272⟩,⟨⟨(R Z932 u86 86),(R (R (R (R Z7253 u10 10) u52 52) u74 74) u116 116),(R Z932 u86 86),(R Z932 u86 86)⟩,(R u108 Z2256 108),Z3319,Z4572⟩⟩,⟨⟨⟨Z188,(R Z4874 u8 8),Z188,Z188⟩,(R Z1248 u86 86),Z2573,Z3721⟩,⟨⟨Z582,Z5341,Z582,Z582⟩,(R u27 Z1554 27),Z2894,(R Z4032 u8 8)⟩,⟨⟨Z783,Z6922,Z783,Z783⟩,(R (R (R Z1867 u99 99) u104 104) u116 116),(R u94 Z3197 94),(R Z4340 u86 86)⟩,⟨⟨Z992,Z7361,Z992,Z992⟩,(R u108 Z2273 108),Z3382,Z4628⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4709 u56 56),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R u85 (R Z1092 u69 69) 85) u86 86),Z7761,(R (R u85 (R Z1092 u69 69) 85) u86 86),(R (R u85 (R Z1092 u69 69) 85) u86 86)⟩,(R u46 (R Z2353 u38 38) 46),Z3508⟩,⟨⟨(R (R Z323 u8 8) u39 39),(R Z5073 u86 86),(R (R Z323 u8 8) u39 39),(R (R Z323 u8 8) u39 39)⟩,(R u27 Z1395 27),(R (R (R Z2645 u99 99) u116 116) u123 123),Z3792⟩,⟨⟨(R Z668 u69 69),(R Z5813 u56 56),(R Z668 u69 69),(R Z668 u69 69)⟩,Z1606,(R u57 Z2949 57),Z4116⟩,⟨⟨Z818,(R (R Z7051 u10 10) u74 74),Z818,Z818⟩,(R u40 (R (R (R Z2033 u8 8) u38 38) u39 39) 40),Z3270,Z4444⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4760 u8 8),(R u65 Z64 65),(R u65 Z64 65)⟩,Z1173,Z2434,Z3591⟩,⟨⟨Z390,Z5112,Z390,Z390⟩,(R u91 Z1427 91),Z2753,Z3862⟩,⟨⟨Z732,Z6765,Z732,Z732⟩,(R u94 Z1648 94),(R u121 Z2981 121),(R Z4196 u86 86)⟩,⟨⟨Z884,(R (R Z7187 u10 10) u74 74),Z884,Z884⟩,Z2170,Z3304,Z4524⟩⟩,⟨⟨⟨Z161,(R (R Z4804 u8 8) u86 86),Z161,Z161⟩,(R (R Z1224 u8 8) u56 56),(R u121 Z2516 121),Z3661⟩,⟨⟨(R u27 Z518 27),Z5181,(R u27 Z518 27),(R u27 Z518 27)⟩,(R u94 Z1532 94),Z2824,(R Z3984 u8 8)⟩,⟨⟨Z764,Z6887,Z764,Z764⟩,Z1763,(R u121 Z3136 121),Z4288⟩,⟨⟨(R u27 Z941 27),(R (R (R (R Z7283 u10 10) u52 52) u74 74) u116 116),(R u27 Z941 27),(R u27 Z941 27)⟩,(R u108 Z2260 108),Z3339,Z4584⟩⟩,⟨⟨⟨Z192,(R Z4881 u8 8),Z192,Z192⟩,(R (R Z1329 u25 25) u30 30),Z2585,Z3743⟩,⟨⟨(R Z590 u44 44),(R Z5466 u86 86),(R Z590 u44 44),(R Z590 u44 44)⟩,(R u27 Z1564 27),(R Z2909 u104 104),(R Z4044 u8 8)⟩,⟨⟨Z793,Z6947,Z793,Z793⟩,(R u101 Z1891 101),Z3225,(R Z4364 u86 86)⟩,⟨⟨Z1006,(R (R Z7407 u52 52) u116 116),Z1006,Z1006⟩,(R u46 (R u37 Z2281 37) 46),Z3390,Z4648⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4724,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1108,(R (R Z7843 u52 52) u116 116),Z1108,Z1108⟩,Z2389,Z3540⟩,⟨⟨Z336,Z5085,Z336,Z336⟩,(R u27 Z1399 27),(R u37 Z2708 37),Z3823⟩,⟨⟨Z673,(R (R Z6727 u52 52) u116 116),Z673,Z673⟩,(R Z1628 u30 30),(R u57 Z2953 57),(R Z4132 u86 86)⟩,⟨⟨Z823,(R (R Z7114 u52 52) u116 116),Z823,Z823⟩,(R u57 Z2067 57),Z3277,Z4464⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4764 u8 8) u56 56),(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 Z1178 85),(R u40 Z2444 40),Z3596⟩,⟨⟨(R Z402 u104 104),Z5135,(R Z402 u104 104),(R Z402 u104 104)⟩,Z1447,(R (R Z2776 u38 38) u56 56),Z3868⟩,⟨⟨Z742,(R (R Z6789 u52 52) u116 116),Z742,Z742⟩,(R u101 (R u65 Z1692 65) 101),(R (R (R Z3073 u44 44) u52 52) u59 59),Z4228⟩,⟨⟨Z898,(R (R Z7199 u10 10) u74 74),Z898,Z898⟩,(R u108 Z2197 108),Z3309,(R Z4540 u56 56)⟩⟩,⟨⟨⟨Z175,(R Z4842 u8 8),Z175,Z175⟩,Z1234,Z2541,Z3691⟩,⟨⟨(R u91 Z548 91),Z5190,(R u91 Z548 91),(R u91 Z548 91)⟩,(R u94 Z1539 94),Z2841,(R Z4000 u8 8)⟩,⟨⟨Z771,(R (R Z6902 u10 10) u74 74),Z771,Z771⟩,(R (R u35 (R Z1788 u33 33) 35) u39 39),(R u121 Z3150 121),Z4308⟩,⟨⟨(R u91 Z967 91),(R (R (R (R Z7289 u10 10) u52 52) u74 74) u116 116),(R u91 Z967 91),(R u91 Z967 91)⟩,(R u108 Z2264 108),Z3353,Z4600⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),(R (R Z4885 u8 8) u56 56),(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,(R (R Z1357 u74 74) u89 89),(R Z2589 u116 116),Z3756⟩,⟨⟨Z608,(R Z5480 u86 86),Z608,Z608⟩,(R u27 Z1571 27),(R u57 Z2924 57),(R Z4064 u86 86)⟩,⟨⟨(R Z803 u8 8),Z6979,(R Z803 u8 8),(R Z803 u8 8)⟩,(R u101 Z1896 101),Z3240,Z4384⟩,⟨⟨(R Z1014 u52 52),Z7452,(R Z1014 u52 52),(R Z1014 u52 52)⟩,(R u101 Z2313 101),Z3436,(R Z4660 u56 56)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4680 u56 56),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1032,(R (R Z7561 u52 52) u116 116),Z1032,Z1032⟩,(R u46 Z2332 46),Z3446⟩,⟨⟨(R (R Z294 u69 69) u86 86),(R Z4892 u8 8),(R (R Z294 u69 69) u86 86),(R (R Z294 u69 69) u86 86)⟩,(R u91 Z1379 91),Z2594,Z3780⟩,⟨⟨Z618,(R Z5689 u56 56),Z618,Z618⟩,(R u91 Z1586 91),(R u121 Z2933 121),Z4084⟩,⟨⟨Z810,(R (R Z7032 u52 52) u116 116),Z810,Z810⟩,(R u101 Z1937 101),(R Z3260 u123 123),(R Z4408 u56 56)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4751 u8 8),(R u1 Z36 1),(R u1 Z36 1)⟩,Z1156,Z2418,Z3572⟩,⟨⟨(R Z352 u69 69),(R Z5093 u86 86),(R Z352 u69 69),(R Z352 u69 69)⟩,(R u27 Z1404 27),(R u101 Z2732 101),Z3839⟩,⟨⟨(R u94 Z700 94),(R (R Z6752 u10 10) u74 74),(R u94 Z700 94),(R u94 Z700 94)⟩,(R u94 Z1634 94),(R u121 Z2974 121),Z4160⟩,⟨⟨Z828,(R (R Z7168 u52 52) u116 116),Z828,Z828⟩,Z2117,Z3295,Z4488⟩⟩,⟨⟨⟨(R u35 (R u1 Z101 1) 35),(R Z4777 u8 8),(R u35 (R u1 Z101 1) 35),(R u35 (R u1 Z101 1) 35)⟩,(R u85 Z1190 85),(R u40 Z2455 40),Z3620⟩,⟨⟨(R u1 Z417 1),Z5163,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u94 Z1476 94),(R Z2802 u86 86),Z3880⟩,⟨⟨Z754,Z6846,Z754,Z754⟩,Z1732,(R u108 Z3097 108),Z4252⟩,⟨⟨Z924,(R (R Z7214 u10 10) u74 74),Z924,Z924⟩,(R u108 Z2253 108),Z3314,Z4560⟩⟩,⟨⟨⟨Z185,(R Z4866 u8 8),Z185,Z185⟩,Z1245,Z2560,Z3716⟩,⟨⟨Z560,(R Z5308 u56 56),Z560,Z560⟩,(R u94 (R Z1551 u86 86) 94),Z2858,(R Z4020 u8 8)⟩,⟨⟨Z776,(R (R Z6914 u10 10) u74 74),Z776,Z776⟩,(R u40 (R u35 Z1825 35) 40),(R Z3180 u30 30),(R Z4329 u86 86)⟩,⟨⟨(R u91 Z980 91),Z7357,(R u91 Z980 91),(R u91 Z980 91)⟩,(R u108 Z2269 108),Z3376,Z4616⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u33 33),Z4700,(R (R u1 Z18 1) u33 33),(R (R u1 Z18 1) u33 33)⟩,⟨(R Z1041 u116 116),(R (R Z7682 u52 52) u116 116),(R Z1041 u116 116),(R Z1041 u116 116)⟩,(R u46 Z2345 46),Z3472⟩,⟨⟨(R (R Z298 u69 69) u86 86),Z5065,(R (R Z298 u69 69) u86 86),(R (R Z298 u69 69) u86 86)⟩,(R u91 Z1388 91),(R (R (R Z2641 u99 99) u116 116) u123 123),Z3787⟩,⟨⟨Z647,Z5805,Z647,Z647⟩,(R u91 Z1596 91),Z2946,Z4104⟩,⟨⟨Z815,(R (R Z7041 u10 10) u74 74),Z815,Z815⟩,(R u101 Z1999 101),Z3265,Z4428⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4756 u8 8),(R u1 Z42 1),(R u1 Z42 1)⟩,Z1168,Z2431,Z3578⟩,⟨⟨Z384,(R Z5100 u86 86),Z384,Z384⟩,(R u91 Z1424 91),(R u101 (R u85 Z2742 85) 101),Z3859⟩,⟨⟨Z726,(R (R Z6761 u10 10) u74 74),Z726,Z726⟩,(R u94 Z1645 94),(R u121 Z2978 121),Z4184⟩,⟨⟨(R u85 (R u65 Z862 65) 85),(R (R Z7178 u10 10) u74 74),(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,(R u108 Z2145 108),Z3300,Z4512⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4791 u8 8),(R u65 Z125 65),(R u65 Z125 65)⟩,Z1202,(R (R Z2485 u104 104) u110 110),Z3641⟩,⟨⟨(R u65 Z450 65),(R Z5174 u56 56),(R u65 Z450 65),(R u65 Z450 65)⟩,(R u94 Z1527 94),Z2806,Z3886⟩,⟨⟨Z759,(R (R Z6878 u52 52) u116 116),Z759,Z759⟩,Z1760,(R u57 Z3112 57),Z4276⟩,⟨⟨Z933,(R (R Z7254 u10 10) u74 74),Z933,Z933⟩,(R u108 Z2257 108),Z3322,(R Z4573 u56 56)⟩⟩,⟨⟨⟨Z189,(R Z4876 u8 8),Z189,Z189⟩,(R Z1250 u86 86),Z2574,Z3722⟩,⟨⟨(R (R Z587 u10 10) u44 44),(R Z5433 u86 86),(R (R Z587 u10 10) u44 44),(R (R Z587 u10 10) u44 44)⟩,(R u27 Z1558 27),Z2900,(R (R Z4033 u8 8) u56 56)⟩,⟨⟨Z784,(R (R Z6928 u52 52) u116 116),Z784,Z784⟩,(R (R (R u37 (R Z1888 u33 33) 37) u38 38) u39 39),(R u94 Z3199 94),(R Z4348 u86 86)⟩,⟨⟨Z995,(R (R Z7388 u52 52) u116 116),Z995,Z995⟩,(R u108 Z2275 108),Z3384,(R Z4636 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4712 u56 56),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R u85 (R Z1093 u69 69) 85) u86 86),(R (R Z7763 u52 52) u116 116),(R (R u85 (R Z1093 u69 69) 85) u86 86),(R (R u85 (R Z1093 u69 69) 85) u86 86)⟩,(R u46 (R Z2355 u38 38) 46),Z3510⟩,⟨⟨(R (R Z324 u8 8) u39 39),Z5074,(R (R Z324 u8 8) u39 39),(R (R Z324 u8 8) u39 39)⟩,(R u27 Z1396 27),(R (R Z2646 u99 99) u123 123),Z3805⟩,⟨⟨(R Z669 u69 69),Z5841,(R Z669 u69 69),(R Z669 u69 69)⟩,Z1614,(R u57 Z2950 57),Z4120⟩,⟨⟨Z819,(R (R Z7052 u10 10) u74 74),Z819,Z819⟩,(R (R u40 (R (R (R Z2034 u8 8) u38 38) u39 39) 40) u56 56),Z3271,Z4448⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4761 u8 8),(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 Z1175 85),Z2435,Z3593⟩,⟨⟨Z391,Z5113,Z391,Z391⟩,(R u91 Z1428 91),Z2758,Z3863⟩,⟨⟨Z733,Z6769,Z733,Z733⟩,Z1649,(R u121 Z2982 121),Z4212⟩,⟨⟨Z887,(R (R Z7188 u10 10) u74 74),Z887,Z887⟩,(R u35 Z2181 35),Z3305,Z4528⟩⟩,⟨⟨⟨(R Z163 u8 8),(R (R Z4806 u8 8) u86 86),(R Z163 u8 8),(R Z163 u8 8)⟩,(R (R Z1226 u8 8) u56 56),(R u121 Z2519 121),Z3663⟩,⟨⟨(R u27 Z522 27),(R Z5187 u56 56),(R u27 Z522 27),(R u27 Z522 27)⟩,(R u94 Z1533 94),(R (R Z2830 u39 39) u56 56),(R Z3988 u8 8)⟩,⟨⟨Z765,(R (R Z6897 u52 52) u116 116),Z765,Z765⟩,(R u35 Z1773 35),(R u121 Z3138 121),Z4292⟩,⟨⟨(R u27 Z945 27),(R (R Z7286 u10 10) u74 74),(R u27 Z945 27),(R u27 Z945 27)⟩,(R u108 Z2261 108),Z3341,Z4588⟩⟩,⟨⟨⟨Z193,(R Z4882 u8 8),Z193,Z193⟩,(R (R (R Z1330 u10 10) u25 25) u30 30),Z2586,Z3746⟩,⟨⟨(R (R Z591 u10 10) u44 44),(R Z5473 u86 86),(R (R Z591 u10 10) u44 44),(R (R Z591 u10 10) u44 44)⟩,(R u27 Z1565 27),(R (R Z2910 u104 104) u116 116),(R Z4048 u8 8)⟩,⟨⟨Z796,Z6956,Z796,Z796⟩,(R u101 Z1892 101),(R Z3232 u59 59),(R Z4368 u86 86)⟩,⟨⟨Z1010,Z7408,Z1010,Z1010⟩,(R u46 (R u37 Z2284 37) 46),Z3403,Z4652⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4728,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1111,(R (R Z7844 u52 52) u116 116),Z1111,Z1111⟩,Z2392,Z3550⟩,⟨⟨(R Z347 u69 69),Z5086,(R Z347 u69 69),(R Z347 u69 69)⟩,(R u27 Z1400 27),(R u37 Z2712 37),Z3824⟩,⟨⟨(R u46 Z675 46),(R (R Z6731 u10 10) u74 74),(R u46 Z675 46),(R u46 Z675 46)⟩,(R Z1629 u30 30),(R u57 Z2954 57),Z4140⟩,⟨⟨Z824,(R (R Z7133 u52 52) u116 116),Z824,Z824⟩,(R u121 Z2100 121),Z3280,Z4468⟩⟩,⟨⟨⟨Z88,(R Z4765 u8 8),Z88,Z88⟩,Z1184,Z2445,Z3613⟩,⟨⟨(R Z403 u104 104),Z5136,(R Z403 u104 104),(R Z403 u104 104)⟩,(R (R (R Z1469 u21 21) u25 25) u30 30),(R (R Z2777 u38 38) u56 56),Z3873⟩,⟨⟨Z747,Z6804,Z747,Z747⟩,(R u101 (R u65 Z1703 65) 101),(R (R Z3074 u52 52) u59 59),Z4232⟩,⟨⟨Z901,(R (R Z7201 u10 10) u74 74),Z901,Z901⟩,(R u108 Z2203 108),Z3310,Z4544⟩⟩,⟨⟨⟨Z178,(R Z4846 u8 8),Z178,Z178⟩,Z1235,Z2548,Z3692⟩,⟨⟨(R u91 Z550 91),Z5192,(R u91 Z550 91),(R u91 Z550 91)⟩,(R u94 Z1542 94),Z2850,(R Z4004 u8 8)⟩,⟨⟨Z772,(R (R Z6903 u10 10) u74 74),Z772,Z772⟩,(R (R u35 (R Z1791 u33 33) 35) u39 39),Z3155,Z4312⟩,⟨⟨(R u91 Z971 91),(R (R Z7290 u10 10) u74 74),(R u91 Z971 91),(R u91 Z971 91)⟩,(R u108 Z2265 108),Z3359,Z4604⟩⟩,⟨⟨⟨Z247,(R Z4886 u8 8),Z247,Z247⟩,(R u27 Z1363 27),(R Z2590 u116 116),Z3763⟩,⟨⟨(R u108 Z609 108),(R (R Z5504 u56 56) u86 86),(R u108 Z609 108),(R u108 Z609 108)⟩,(R u27 Z1572 27),(R u57 Z2926 57),Z4068⟩,⟨⟨Z805,Z6996,Z805,Z805⟩,(R u101 Z1898 101),Z3245,Z4388⟩,⟨⟨Z1018,(R (R Z7479 u52 52) u116 116),Z1018,Z1018⟩,(R u101 Z2316 101),Z3437,Z4664⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4684,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z1037 u116 116),(R (R Z7648 u52 52) u116 116),(R Z1037 u116 116),(R Z1037 u116 116)⟩,(R u46 Z2336 46),Z3462⟩,⟨⟨(R Z295 u69 69),(R (R Z4894 u8 8) u56 56),(R Z295 u69 69),(R Z295 u69 69)⟩,(R u91 Z1380 91),(R u35 Z2606 35),Z3783⟩,⟨⟨Z621,(R Z5703 u56 56),Z621,Z621⟩,(R u91 Z1590 91),(R u121 Z2939 121),Z4088⟩,⟨⟨Z811,(R (R Z7033 u52 52) u116 116),Z811,Z811⟩,(R u101 Z1938 101),(R Z3262 u123 123),Z4412⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4752 u8 8),(R u1 Z38 1),(R u1 Z38 1)⟩,Z1157,Z2427,Z3574⟩,⟨⟨Z380,(R Z5096 u86 86),Z380,Z380⟩,(R u91 Z1421 91),(R u101 Z2734 101),Z3841⟩,⟨⟨(R u94 Z705 94),(R (R Z6754 u10 10) u74 74),(R u94 Z705 94),(R u94 Z705 94)⟩,(R u94 Z1635 94),(R u121 Z2975 121),Z4164⟩,⟨⟨Z829,(R (R Z7169 u52 52) u116 116),Z829,Z829⟩,(R u46 Z2122 46),Z3297,(R Z4500 u56 56)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4781 u8 8),(R u65 Z115 65),(R u65 Z115 65)⟩,Z1193,(R u108 Z2467 108),Z3632⟩,⟨⟨(R u1 Z424 1),Z5165,(R u1 Z424 1),(R u1 Z424 1)⟩,(R u94 (R u85 Z1481 85) 94),(R Z2803 u86 86),Z3881⟩,⟨⟨Z755,Z6847,Z755,Z755⟩,(R (R Z1734 u33 33) u38 38),(R (R Z3100 u116 116) u123 123),(R Z4256 u86 86)⟩,⟨⟨Z929,(R (R Z7228 u10 10) u74 74),Z929,Z929⟩,(R u108 Z2254 108),Z3316,Z4564⟩⟩,⟨⟨⟨Z186,(R Z4869 u8 8),Z186,Z186⟩,Z1246,Z2561,Z3718⟩,⟨⟨Z565,(R Z5318 u86 86),Z565,Z565⟩,(R u94 (R Z1552 u86 86) 94),Z2887,(R Z4024 u8 8)⟩,⟨⟨Z777,(R (R Z6916 u10 10) u74 74),Z777,Z777⟩,(R u40 Z1831 40),(R u94 Z3188 94),(R Z4332 u86 86)⟩,⟨⟨Z985,(R (R Z7358 u52 52) u116 116),Z985,Z985⟩,(R u108 Z2270 108),Z3378,Z4620⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4704,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R u85 (R Z1089 u69 69) 85) u86 86),(R (R Z7684 u52 52) u116 116),(R (R u85 (R Z1089 u69 69) 85) u86 86),(R (R u85 (R Z1089 u69 69) 85) u86 86)⟩,(R u46 Z2348 46),Z3475⟩,⟨⟨Z300,Z5066,Z300,Z300⟩,(R (R u91 (R Z1393 u89 89) 91) u123 123),(R (R Z2642 u116 116) u123 123),Z3789⟩,⟨⟨(R Z665 u69 69),(R Z5811 u56 56),(R Z665 u69 69),(R Z665 u69 69)⟩,(R u91 Z1597 91),(R u57 Z2947 57),(R Z4108 u56 56)⟩,⟨⟨Z816,(R (R Z7043 u10 10) u74 74),Z816,Z816⟩,(R u101 Z2000 101),Z3267,Z4432⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4758 u8 8),(R u1 Z45 1),(R u1 Z45 1)⟩,(R Z1169 u21 21),Z2432,Z3579⟩,⟨⟨Z385,(R Z5101 u86 86),Z385,Z385⟩,(R u91 Z1425 91),(R u101 (R u85 Z2745 85) 101),Z3860⟩,⟨⟨Z728,(R (R Z6762 u10 10) u74 74),Z728,Z728⟩,(R u94 Z1646 94),(R u121 Z2979 121),Z4188⟩,⟨⟨(R u85 (R u65 Z868 65) 85),(R (R Z7183 u10 10) u74 74),(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,(R u108 Z2157 108),Z3301,Z4516⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4792 u8 8),(R u65 Z126 65),(R u65 Z126 65)⟩,Z1206,(R u57 Z2490 57),Z3642⟩,⟨⟨(R (R Z455 u74 74) u89 89),Z5177,(R (R Z455 u74 74) u89 89),(R (R Z455 u74 74) u89 89)⟩,(R u94 Z1529 94),Z2817,(R Z3976 u8 8)⟩,⟨⟨Z760,(R (R Z6879 u52 52) u116 116),Z760,Z760⟩,Z1761,(R u57 Z3118 57),Z4280⟩,⟨⟨(R Z934 u86 86),(R (R Z7255 u10 10) u74 74),(R Z934 u86 86),(R Z934 u86 86)⟩,(R u108 Z2258 108),Z3331,(R Z4576 u56 56)⟩⟩,⟨⟨⟨Z190,(R (R Z4879 u8 8) u56 56),Z190,Z190⟩,(R Z1251 u86 86),Z2577,Z3724⟩,⟨⟨(R (R Z588 u10 10) u44 44),(R Z5445 u86 86),(R (R Z588 u10 10) u44 44),(R (R Z588 u10 10) u44 44)⟩,(R u27 Z1559 27),(R (R Z2906 u104 104) u116 116),(R (R Z4036 u8 8) u56 56)⟩,⟨⟨Z787,Z6932,Z787,Z787⟩,(R u101 Z1889 101),(R u94 Z3202 94),(R (R Z4356 u56 56) u86 86)⟩,⟨⟨Z1001,(R (R Z7392 u52 52) u116 116),Z1001,Z1001⟩,Z2276,Z3385,Z4640⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4716 u56 56),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u85 (R Z1094 u69 69) 85),(R (R Z7764 u52 52) u116 116),(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,Z2382,Z3512⟩,⟨⟨Z332,Z5076,Z332,Z332⟩,(R u27 Z1397 27),Z2700,Z3811⟩,⟨⟨(R Z670 u69 69),(R Z5869 u56 56),(R Z670 u69 69),(R Z670 u69 69)⟩,Z1626,(R u57 Z2951 57),Z4124⟩,⟨⟨Z820,(R (R Z7064 u52 52) u116 116),Z820,Z820⟩,(R (R u40 (R (R (R Z2035 u8 8) u38 38) u39 39) 40) u56 56),Z3274,(R Z4456 u56 56)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4762 u8 8),(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 Z1176 85),(R u46 (R u40 Z2437 40) 46),Z3594⟩,⟨⟨Z393,Z5114,Z393,Z393⟩,(R u91 Z1429 91),Z2760,Z3864⟩,⟨⟨Z735,Z6774,Z735,Z735⟩,Z1651,Z2998,Z4216⟩,⟨⟨Z894,(R (R Z7190 u10 10) u74 74),Z894,Z894⟩,(R u35 Z2188 35),Z3307,Z4532⟩⟩,⟨⟨⟨(R Z164 u8 8),(R (R Z4811 u8 8) u86 86),(R Z164 u8 8),(R Z164 u8 8)⟩,Z1232,(R u121 Z2529 121),Z3689⟩,⟨⟨(R u27 Z531 27),(R Z5188 u56 56),(R u27 Z531 27),(R u27 Z531 27)⟩,(R u94 Z1536 94),Z2837,(R (R Z3992 u8 8) u86 86)⟩,⟨⟨Z768,Z6900,Z768,Z768⟩,(R u35 Z1785 35),(R u121 Z3143 121),(R Z4300 u56 56)⟩,⟨⟨(R u27 Z954 27),(R (R (R (R Z7287 u10 10) u52 52) u74 74) u116 116),(R u27 Z954 27),(R u27 Z954 27)⟩,(R u108 Z2262 108),Z3351,Z4592⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),(R Z4883 u8 8),(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,(R (R Z1331 u10 10) u25 25),Z2587,Z3749⟩,⟨⟨Z596,(R Z5478 u86 86),Z596,Z596⟩,(R u27 Z1566 27),(R (R Z2911 u104 104) u116 116),Z4052⟩,⟨⟨(R Z799 u8 8),Z6977,(R Z799 u8 8),(R Z799 u8 8)⟩,(R u101 Z1894 101),(R Z3233 u59 59),Z4372⟩,⟨⟨(R Z1011 u52 52),(R (R Z7430 u52 52) u116 116),(R Z1011 u52 52),(R Z1011 u52 52)⟩,(R u46 (R u37 Z2285 37) 46),Z3432,Z4656⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4732,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1114,(R (R Z7845 u52 52) u116 116),Z1114,Z1114⟩,Z2401,Z3563⟩,⟨⟨(R Z348 u69 69),Z5087,(R Z348 u69 69),(R Z348 u69 69)⟩,(R u27 Z1401 27),(R u37 Z2714 37),Z3830⟩,⟨⟨(R u46 Z680 46),(R (R Z6744 u52 52) u116 116),(R u46 Z680 46),(R u46 Z680 46)⟩,(R Z1630 u30 30),(R u57 Z2955 57),Z4148⟩,⟨⟨Z825,Z7136,Z825,Z825⟩,(R u121 Z2106 121),Z3283,Z4472⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4766 u8 8),(R u1 Z89 1),(R u1 Z89 1)⟩,(R u85 Z1186 85),(R u46 (R u40 Z2449 40) 46),Z3614⟩,⟨⟨(R Z404 u104 104),Z5137,(R Z404 u104 104),(R Z404 u104 104)⟩,(R (R Z1470 u25 25) u30 30),Z2790,Z3874⟩,⟨⟨Z749,Z6805,Z749,Z749⟩,(R u101 (R u65 Z1704 65) 101),(R (R (R Z3076 u44 44) u52 52) u59 59),(R Z4240 u56 56)⟩,⟨⟨Z908,(R (R Z7203 u10 10) u74 74),Z908,Z908⟩,(R (R Z2222 u99 99) u123 123),Z3311,Z4548⟩⟩,⟨⟨⟨Z181,(R Z4847 u8 8),Z181,Z181⟩,Z1236,Z2551,Z3694⟩,⟨⟨(R u91 Z554 91),(R Z5213 u86 86),(R u91 Z554 91),(R u91 Z554 91)⟩,(R u94 Z1545 94),Z2853,(R Z4008 u8 8)⟩,⟨⟨Z773,(R (R Z6905 u10 10) u74 74),Z773,Z773⟩,Z1818,Z3158,(R Z4316 u86 86)⟩,⟨⟨(R u91 Z973 91),(R (R Z7291 u10 10) u74 74),(R u91 Z973 91),(R u91 Z973 91)⟩,(R u108 Z2266 108),Z3372,(R Z4605 u56 56)⟩⟩,⟨⟨⟨(R (R Z269 u8 8) u38 38),(R Z4887 u8 8),(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,(R u27 Z1365 27),(R Z2591 u116 116),Z3775⟩,⟨⟨(R u108 Z610 108),(R Z5506 u86 86),(R u108 Z610 108),(R u108 Z610 108)⟩,(R u91 Z1580 91),(R (R u57 (R Z2929 u25 25) 57) u59 59),Z4072⟩,⟨⟨Z807,(R (R Z6997 u52 52) u116 116),Z807,Z807⟩,(R u101 Z1899 101),Z3247,Z4396⟩,⟨⟨Z1021,(R (R Z7483 u52 52) u116 116),Z1021,Z1021⟩,(R u101 Z2317 101),Z3439,Z4668⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4688,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z1038 u116 116),Z7650,(R Z1038 u116 116),(R Z1038 u116 116)⟩,(R u46 Z2341 46),Z3463⟩,⟨⟨(R (R Z296 u69 69) u86 86),(R (R Z4898 u8 8) u56 56),(R (R Z296 u69 69) u86 86),(R (R Z296 u69 69) u86 86)⟩,(R u91 Z1381 91),(R u35 Z2613 35),Z3784⟩,⟨⟨Z640,Z5796,Z640,Z640⟩,(R u91 Z1591 91),(R u121 Z2940 121),Z4096⟩,⟨⟨Z812,(R (R Z7037 u10 10) u74 74),Z812,Z812⟩,(R u101 Z1941 101),(R Z3263 u123 123),Z4416⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4753 u8 8) u86 86),(R u1 Z39 1),(R u1 Z39 1)⟩,Z1158,Z2429,Z3575⟩,⟨⟨Z381,(R (R Z5098 u56 56) u86 86),Z381,Z381⟩,(R u91 Z1422 91),(R u101 (R u85 Z2736 85) 101),Z3854⟩,⟨⟨(R u94 Z711 94),(R (R Z6759 u10 10) u74 74),(R u94 Z711 94),(R u94 Z711 94)⟩,(R u94 Z1636 94),(R u121 Z2976 121),(R Z4176 u56 56)⟩,⟨⟨Z830,(R (R Z7173 u10 10) u74 74),Z830,Z830⟩,(R u46 Z2134 46),Z3298,Z4504⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4782 u8 8),(R u65 Z116 65),(R u65 Z116 65)⟩,Z1199,(R u108 Z2468 108),Z3633⟩,⟨⟨(R (R Z429 u10 10) u25 25),Z5171,(R (R Z429 u10 10) u25 25),(R (R Z429 u10 10) u25 25)⟩,(R u94 (R u85 Z1482 85) 94),(R Z2804 u86 86),Z3882⟩,⟨⟨Z757,(R (R Z6874 u52 52) u116 116),Z757,Z757⟩,(R (R Z1735 u33 33) u38 38),Z3105,Z4264⟩,⟨⟨(R Z930 u86 86),(R (R (R (R Z7234 u10 10) u52 52) u74 74) u116 116),(R Z930 u86 86),(R Z930 u86 86)⟩,(R u108 Z2255 108),Z3317,Z4568⟩⟩,⟨⟨⟨Z187,(R (R Z4872 u8 8) u56 56),Z187,Z187⟩,Z1247,(R Z2563 u52 52),Z3719⟩,⟨⟨Z570,(R Z5325 u86 86),Z570,Z570⟩,Z1553,Z2889,(R Z4028 u8 8)⟩,⟨⟨Z778,Z6918,Z778,Z778⟩,(R u108 Z1859 108),(R u94 Z3193 94),(R Z4336 u86 86)⟩,⟨⟨Z989,Z7360,Z989,Z989⟩,(R u108 Z2272 108),Z3380,Z4624⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4708,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R u85 (R Z1091 u69 69) 85) u86 86),(R (R Z7759 u52 52) u116 116),(R (R u85 (R Z1091 u69 69) 85) u86 86),(R (R u85 (R Z1091 u69 69) 85) u86 86)⟩,(R u46 (R Z2351 u38 38) 46),Z3489⟩,⟨⟨(R (R Z322 u8 8) u39 39),Z5072,(R (R Z322 u8 8) u39 39),(R (R Z322 u8 8) u39 39)⟩,Z1394,(R (R (R Z2644 u99 99) u116 116) u123 123),Z3791⟩,⟨⟨(R Z666 u69 69),(R Z5812 u56 56),(R Z666 u69 69),(R Z666 u69 69)⟩,(R u91 Z1598 91),(R u57 Z2948 57),Z4112⟩,⟨⟨Z817,(R (R (R (R Z7049 u10 10) u52 52) u74 74) u116 116),Z817,Z817⟩,(R (R u40 (R (R Z2032 u38 38) u39 39) 40) u56 56),Z3268,Z4436⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4759 u8 8),(R u65 Z62 65),(R u65 Z62 65)⟩,(R Z1170 u21 21),Z2433,Z3589⟩,⟨⟨Z387,Z5103,Z387,Z387⟩,(R u91 Z1426 91),(R u101 (R u85 Z2746 85) 101),Z3861⟩,⟨⟨Z729,(R (R Z6763 u10 10) u74 74),Z729,Z729⟩,(R u94 Z1647 94),(R u121 Z2980 121),Z4192⟩,⟨⟨Z883,(R (R (R (R Z7184 u10 10) u52 52) u74 74) u116 116),Z883,Z883⟩,(R (R Z2168 u74 74) u110 110),Z3303,Z4520⟩⟩,⟨⟨⟨Z141,(R (R Z4795 u8 8) u56 56),Z141,Z141⟩,Z1212,(R u57 Z2499 57),Z3645⟩,⟨⟨Z512,(R Z5179 u56 56),Z512,Z512⟩,(R u94 Z1530 94),Z2819,(R Z3980 u8 8)⟩,⟨⟨Z761,(R (R Z6880 u52 52) u116 116),Z761,Z761⟩,Z1762,(R u121 Z3132 121),Z4284⟩,⟨⟨Z936,(R (R Z7256 u10 10) u74 74),Z936,Z936⟩,(R u108 Z2259 108),Z3337,Z4580⟩⟩,⟨⟨⟨Z191,(R Z4880 u8 8),Z191,Z191⟩,Z1307,Z2584,Z3742⟩,⟨⟨(R (R Z589 u10 10) u44 44),(R Z5452 u86 86),(R (R Z589 u10 10) u44 44),(R (R Z589 u10 10) u44 44)⟩,(R u27 Z1560 27),(R (R Z2908 u104 104) u116 116),(R Z4040 u8 8)⟩,⟨⟨Z790,(R (R Z6942 u52 52) u116 116),Z790,Z790⟩,(R u101 Z1890 101),Z3211,(R Z4360 u86 86)⟩,⟨⟨Z1003,(R (R Z7393 u52 52) u116 116),Z1003,Z1003⟩,(R u46 (R u37 Z2278 37) 46),Z3386,Z4644⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4720 u56 56),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1107,(R (R Z7765 u52 52) u116 116),Z1107,Z1107⟩,Z2388,Z3539⟩,⟨⟨Z334,(R Z5084 u56 56),Z334,Z334⟩,(R u27 Z1398 27),(R u37 Z2703 37),Z3816⟩,⟨⟨Z671,(R Z5871 u56 56),Z671,Z671⟩,(R Z1627 u30 30),(R u57 Z2952 57),Z4128⟩,⟨⟨Z822,Z7081,Z822,Z822⟩,(R (R u40 (R (R Z2037 u8 8) u38 38) 40) u56 56),Z3276,Z4460⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4763 u8 8),(R u65 Z68 65),(R u65 Z68 65)⟩,(R u85 Z1177 85),(R u46 Z2439 46),Z3595⟩,⟨⟨Z396,(R Z5134 u56 56),Z396,Z396⟩,Z1446,Z2771,Z3866⟩,⟨⟨Z739,(R (R Z6775 u52 52) u116 116),Z739,Z739⟩,Z1657,Z3052,Z4220⟩,⟨⟨Z896,(R (R (R (R Z7198 u10 10) u52 52) u74 74) u116 116),Z896,Z896⟩,(R (R Z2193 u44 44) u59 59),Z3308,Z4536⟩⟩,⟨⟨⟨Z172,(R (R Z4834 u8 8) u56 56),Z172,Z172⟩,Z1233,Z2537,Z3690⟩,⟨⟨(R u91 Z544 91),(R Z5189 u56 56),(R u91 Z544 91),(R u91 Z544 91)⟩,(R u94 Z1538 94),Z2839,(R Z3996 u8 8)⟩,⟨⟨Z770,(R (R Z6901 u10 10) u74 74),Z770,Z770⟩,(R (R u35 (R Z1787 u33 33) 35) u39 39),(R u121 Z3144 121),Z4304⟩,⟨⟨(R u91 Z964 91),(R (R (R (R Z7288 u10 10) u52 52) u74 74) u116 116),(R u91 Z964 91),(R u91 Z964 91)⟩,(R u108 Z2263 108),Z3352,Z4596⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),(R Z4884 u8 8),(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,(R u94 Z1344 94),(R Z2588 u116 116),Z3750⟩,⟨⟨(R u108 Z600 108),(R Z5479 u86 86),(R u108 Z600 108),(R u108 Z600 108)⟩,(R u27 Z1570 27),(R u57 Z2923 57),Z4060⟩,⟨⟨(R Z801 u8 8),(R (R Z6978 u52 52) u116 116),(R Z801 u8 8),(R Z801 u8 8)⟩,(R u101 Z1895 101),(R Z3234 u59 59),Z4380⟩,⟨⟨(R Z1013 u52 52),(R (R Z7449 u52 52) u116 116),(R Z1013 u52 52),(R Z1013 u52 52)⟩,(R u37 Z2291 37),Z3433,(R Z4657 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z4744 u8 8),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1148,(R (R Z7849 u52 52) u116 116),Z1148,Z1148⟩,(R Z2406 u39 39),Z3564⟩,⟨⟨(R Z349 u69 69),(R Z5090 u86 86),(R Z349 u69 69),(R Z349 u69 69)⟩,(R u27 Z1402 27),(R Z2722 u21 21),Z3833⟩,⟨⟨(R u46 Z686 46),(R (R Z6748 u10 10) u74 74),(R u46 Z686 46),(R u46 Z686 46)⟩,Z1631,(R u57 Z2956 57),Z4152⟩,⟨⟨Z826,(R (R Z7163 u52 52) u116 116),Z826,Z826⟩,(R u121 Z2109 121),Z3292,Z4476⟩⟩,⟨⟨⟨(R u35 (R u1 Z92 1) 35),(R Z4767 u8 8),(R u35 (R u1 Z92 1) 35),(R u35 (R u1 Z92 1) 35)⟩,(R u85 Z1187 85),(R u46 (R u40 Z2450 40) 46),Z3616⟩,⟨⟨(R Z405 u104 104),Z5159,(R Z405 u104 104),(R Z405 u104 104)⟩,(R (R (R Z1472 u21 21) u25 25) u30 30),Z2800,Z3875⟩,⟨⟨Z752,(R (R Z6825 u52 52) u116 116),Z752,Z752⟩,Z1712,(R (R (R Z3077 u44 44) u52 52) u59 59),Z4244⟩,⟨⟨Z911,(R (R (R (R Z7211 u10 10) u52 52) u74 74) u116 116),Z911,Z911⟩,(R u108 Z2250 108),Z3312,Z4552⟩⟩,⟨⟨⟨Z182,(R Z4862 u8 8),Z182,Z182⟩,Z1237,Z2558,Z3696⟩,⟨⟨(R u91 Z555 91),(R Z5220 u86 86),(R u91 Z555 91),(R u91 Z555 91)⟩,(R u94 (R Z1547 u86 86) 94),Z2855,(R Z4012 u8 8)⟩,⟨⟨Z774,(R (R Z6907 u10 10) u74 74),Z774,Z774⟩,(R u40 (R u35 Z1819 35) 40),(R u46 Z3166 46),(R Z4320 u86 86)⟩,⟨⟨(R u91 Z977 91),(R (R Z7303 u52 52) u116 116),(R u91 Z977 91),(R u91 Z977 91)⟩,(R u108 Z2267 108),Z3373,(R Z4608 u56 56)⟩⟩,⟨⟨⟨(R (R Z270 u8 8) u38 38),(R Z4888 u8 8),(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,(R u27 Z1372 27),Z2592,Z3776⟩,⟨⟨(R u108 Z611 108),(R Z5508 u86 86),(R u108 Z611 108),(R u108 Z611 108)⟩,(R u91 Z1584 91),(R u121 Z2931 121),Z4076⟩,⟨⟨Z808,(R (R Z7027 u52 52) u116 116),Z808,Z808⟩,(R u101 Z1901 101),(R Z3258 u123 123),Z4400⟩,⟨⟨Z1027,(R (R Z7484 u52 52) u116 116),Z1027,Z1027⟩,(R u101 Z2320 101),Z3441,Z4672⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p17668 ok17668)
