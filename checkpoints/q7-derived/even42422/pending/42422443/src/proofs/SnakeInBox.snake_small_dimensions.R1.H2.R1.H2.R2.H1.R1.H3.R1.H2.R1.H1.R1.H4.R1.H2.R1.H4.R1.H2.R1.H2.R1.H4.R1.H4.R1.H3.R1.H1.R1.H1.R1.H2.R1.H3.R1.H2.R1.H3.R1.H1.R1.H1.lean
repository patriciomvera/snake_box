import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1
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
private def s32539 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3342667) (lf 57349) (lf 57349)) (node (lf 3154452519) (lf 1080987066340999196) (lf 3154452519) (lf 3154452519)) (node (lf 55531042054213) (lf 130853897093200) (lf 55531042054213) (lf 55531042054213)) (node (lf 132507057823917) (lf 122056126218266) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 900812294652502150) (lf 13422911560) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 131404458745999) (lf 9150611991234194735176) (lf 131404458745999) (lf 131404458745999)) (node (lf 1744981) (lf 882780298319003656) (lf 1744981) (lf 1744981)) (node (lf 16712114389) (lf 1071944679627030560) (lf 16712114389) (lf 16712114389))) (node (node (lf 10805780617) (lf 1035933476740448320) (lf 10805780617) (lf 10805780617)) (node (lf 2023591) (lf 9529876494) (lf 2023591) (lf 2023591)) (node (lf 9224371956933029675162) (lf 87970325725196) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2089087) (lf 13153992772) (lf 2089087) (lf 2089087))) (node (node (lf 52231030431759) (lf 98967589650476) (lf 52231030431759) (lf 52231030431759)) (node (lf 106115557073053) (lf 120952453488676) (lf 106115557073053) (lf 106115557073053)) (node (lf 141302345474209) (lf 7231844330904412749838) (lf 141302345474209) (lf 141302345474209)) (node (lf 3326221) (lf 8781713150650979549278) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1204359) (lf 3342685) (lf 1204359) (lf 1204359)) (node (lf 3288670245) (lf 8412490009113151242280) (lf 3288670245) (lf 3288670245)) (node (lf 15436791942) (lf 5903588682303826657288) (lf 15436791942) (lf 15436791942)) (node (lf 13503584176538450182222) (lf 1062934181703188506) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 918828892453707914) (lf 1008889888743620632) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 132503030849705) (lf 806222407751811080) (lf 132503030849705) (lf 132503030849705)) (node (lf 16443482325) (lf 7231916385199915925512) (lf 16443482325) (lf 16443482325)) (node (lf 2039929) (lf 14898937892) (lf 2039929) (lf 2039929))) (node (node (lf 120407194837147) (lf 1035945571368353878) (lf 120407194837147) (lf 120407194837147)) (node (lf 16711622837) (lf 10335182874) (lf 16711622837) (lf 16711622837)) (node (lf 139103322218709) (lf 1071933684510392332) (lf 139103322218709) (lf 139103322218709)) (node (lf 2105473) (lf 130856782774366) (lf 2105473) (lf 2105473))) (node (node (lf 122606218076303) (lf 136351522422836) (lf 122606218076303) (lf 122606218076303)) (node (lf 4228341807) (lf 974928) (lf 4228341807) (lf 4228341807)) (node (lf 130307497681093) (lf 107761669537806) (lf 130307497681093) (lf 130307497681093)) (lf 3359007))) (node (node (node (lf 1155205) (lf 3285391) (lf 1155205) (lf 1155205)) (node (lf 59926672416805) (lf 6862999537914772619308) (lf 59926672416805) (lf 59926672416805)) (node (lf 1925325) (lf 6493893499862860808200) (lf 1925325) (lf 1925325)) (node (lf 132507192107185) (lf 1062937480237711392) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 1237139) (lf 1035920282600914984) (lf 1237139) (lf 1237139)) (node (lf 1466531) (lf 98415418146824) (lf 1466531) (lf 1466531)) (node (lf 16711868617) (lf 1062924286098538504) (lf 16711868617) (lf 16711868617)) (node (lf 17114816699) (lf 999906875724562468) (lf 17114816699) (lf 17114816699))) (node (node (lf 51131384569869) (lf 1144052853146370172) (lf 51131384569869) (lf 51131384569869)) (node (lf 1126003273486450842) (lf 10737836064) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 105785658228184424395685918) (lf 9445525676248111906828) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 141304224751857) (lf 8781641067768174051376) (lf 141304224751857) (lf 141304224751857))) (node (node (lf 53330676293663) (lf 16107962464) (lf 53330676293663) (lf 53330676293663)) (node (lf 35738356260913) (lf 98418102501424) (lf 35738356260913) (lf 35738356260913)) (node (lf 8120999977) (lf 8117450176030667472910) (lf 8120999977) (lf 8120999977)) (lf 3506479))) (node (node (node (lf 1171591) (lf 3416479) (lf 1171591) (lf 1171591)) (node (lf 1062952877965025420) (lf 1144046258425413678) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 7449862223) (lf 8191047997842755108872) (lf 7449862223) (lf 7449862223)) (node (lf 2023603) (lf 8707655924293503942688) (lf 2023603) (lf 2023603))) (node (node (lf 5838675991) (lf 963869285632622644) (lf 5838675991) (lf 5838675991)) (node (lf 974911) (lf 1112485874379390988) (lf 974911) (lf 974911)) (node (lf 1117015867253129368) (lf 6493893502061884063756) (lf 1117015867253129368) (lf 1117015867253129368)) (node (lf 139105067180253) (lf 1153052355081388068) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 121508719763613) (lf 123155906297886) (lf 121508719763613) (lf 121508719763613)) (node (lf 33538661785629) (lf 1062937480976498720) (lf 33538661785629) (lf 33538661785629)) (node (lf 70925010329681) (lf 9445723834631716569100) (lf 70925010329681) (lf 70925010329681)) (node (lf 3416479) (lf 9445732872617296904260) (lf 3416479) (lf 3416479))) (node (node (lf 8265006124671624773784) (lf 9371657643955939688476) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 106115557171361) (lf 1071960073394044988) (lf 106115557171361) (lf 106115557171361)) (node (lf 16846282987) (lf 7231844337501482516506) (lf 16846282987) (lf 16846282987)) (lf 3309885)))) (node (node (node (node (lf 90119) (lf 3260753) (lf 90119) (lf 90119)) (node (lf 11342766243) (lf 1117024659453181980) (lf 11342766243) (lf 11342766243)) (node (lf 11953940565910645915652) (lf 140746079264848) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 139104127590573) (lf 792718202181648410) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 221195) (lf 15301959780) (lf 221195) (lf 221195)) (node (lf 1071961176731410574) (lf 1080987070233313366) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 14832804051) (lf 1062924286098178056) (lf 14832804051) (lf 14832804051)) (node (lf 16980549813) (lf 8781641058972081029152) (lf 16980549813) (lf 16980549813))) (node (node (lf 1253513) (lf 963880280748900424) (lf 1253513) (lf 1253513)) (node (lf 3825639465) (lf 882783596854009870) (lf 3825639465) (lf 3825639465)) (node (lf 68725718605853) (lf 8191075021639542636556) (lf 68725718605853) (lf 68725718605853)) (node (lf 141304358985967) (lf 130855037943876) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 88521357615255) (lf 125355869110316) (lf 88521357615255) (lf 88521357615255)) (node (lf 139100905971885) (lf 130853897093156) (lf 139100905971885) (lf 139100905971885)) (node (lf 15772459235) (lf 9445453619753585475598) (lf 15772459235) (lf 15772459235)) (lf 3260687))) (node (node (node (lf 1335443) (lf 3318163) (lf 1335443) (lf 1335443)) (node (lf 3825541129) (lf 1080962877890134056) (lf 3825541129) (lf 3825541129)) (node (lf 4899512329) (lf 6936606350433440595976) (lf 4899512329) (lf 4899512329)) (node (lf 132507192090799) (lf 8707854079378573721626) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 9961593097067773902854) (lf 756691608145297438) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 8855301943827497320616) (lf 720650710592782344) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 14967038163) (lf 8707655911099364409352) (lf 14967038163) (lf 14967038163)) (node (lf 17249018041) (lf 882802288551657508) (lf 17249018041) (lf 17249018041))) (node (node (lf 8043618171440365453450) (lf 1026943869671735392) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 12416524441) (lf 882803943590625306) (lf 12416524441) (lf 12416524441)) (node (lf 8265136760400524181660) (lf 9395896332) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 70927023808609) (lf 8707709976285125509168) (lf 70927023808609) (lf 70927023808609))) (node (node (lf 7010483411371519295630) (lf 136351925076026) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 8523341855) (lf 14898937907) (lf 8523341855) (lf 8523341855)) (node (lf 129757741859012) (lf 129751902421006) (lf 129757741859012) (lf 129757741859012)) (lf 3178785))) (node (node (node (lf 1006706695) (lf 3391859) (lf 1006706695) (lf 1006706695)) (node (lf 33538124849165) (lf 9297996777246626889772) (lf 33538124849165) (lf 33538124849165)) (node (lf 1925259) (lf 8190993954647226564616) (lf 1925259) (lf 1925259)) (node (lf 132507124990128) (lf 103364830920736) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 14161240211) (lf 1008900883859898412) (lf 14161240211) (lf 14161240211)) (node (lf 93091568025198314593337380) (lf 999873890375589896) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 16711950549) (lf 8707854069482969071624) (lf 16711950549) (lf 16711950549)) (node (lf 2072701) (lf 122052099571748) (lf 2072701) (lf 2072701))) (node (node (lf 121506840682651) (lf 16107372568) (lf 121506840682651) (lf 121506840682651)) (node (lf 35738222026797) (lf 792721503333777440) (lf 35738222026797) (lf 35738222026797)) (node (lf 140202833862815) (lf 8117450174931155845132) (lf 140202833862815) (lf 140202833862815)) (node (lf 9482770506747171700960) (lf 8781532987974186729532) (lf 9482770506747171700960) (lf 9482770506747171700960))) (node (node (lf 10625756950164884652056) (lf 136354743648356) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 35738221944865) (lf 999895882286219312) (lf 35738221944865) (lf 35738221944865)) (node (lf 1621361843396739112) (lf 9445615749340171108366) (lf 1621361843396739112) (lf 1621361843396739112)) (lf 3375413))) (node (node (node (lf 40134925950983) (lf 3383707) (lf 40134925950983) (lf 40134925950983)) (node (lf 61026184060943) (lf 1080987067951611956) (lf 61026184060943) (lf 61026184060943)) (node (lf 1513262256791076936) (lf 87970057289736) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 1859763) (lf 8191201133424225517600) (lf 1859763) (lf 1859763))) (node (node (lf 10671546515) (lf 131953476067380) (lf 10671546515) (lf 10671546515)) (node (lf 1515699) (lf 76973800554508) (lf 1515699) (lf 1515699)) (node (lf 6241869851) (lf 8190993956846249820172) (lf 6241869851) (lf 6241869851)) (node (lf 141304224719037) (lf 120958090969136) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 121508719730829) (lf 102265856147496) (lf 121508719730829) (lf 121508719730829)) (node (lf 95509714830349899919622172) (lf 417828) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 53332555735073) (lf 693632410356760590) (lf 53332555735073) (lf 53332555735073)) (node (lf 3358983) (lf 1062970465587003472) (lf 3358983) (lf 3358983))) (node (node (lf 10699552943005363372067) (lf 9297915703657241051164) (lf 10699552943005363372067) (lf 10699552943005363372067)) (node (lf 106115288670369) (lf 1112511166905303108) (lf 106115288670369) (lf 106115288670369)) (node (lf 59930565189677) (lf 846761396367818778) (lf 59930565189677) (lf 59930565189677)) (lf 3440961)))) (node (node (node (node (lf 286739) (lf 3359063) (lf 286739) (lf 286739)) (node (lf 15503515811) (lf 9371783745845017919518) (lf 15503515811) (lf 15503515811)) (node (lf 1026932878649892996) (lf 1153042462899437660) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 9298240007368015970476) (lf 8707709964190497603610) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 1155085) (lf 1966147) (lf 1155085) (lf 1155085)) (node (lf 26941189365801) (lf 1135039062526099552) (lf 26941189365801) (lf 26941189365801)) (node (lf 14832804051) (lf 103363220307976) (lf 14832804051) (lf 14832804051)) (node (lf 991351) (lf 9445732852826087604256) (lf 991351) (lf 991351))) (node (node (lf 12416393353) (lf 131954818244680) (lf 12416393353) (lf 12416393353)) (node (lf 4362543129) (lf 999897533097164814) (lf 4362543129) (lf 4362543129)) (node (lf 68725718556701) (lf 9395535884) (lf 68725718556701) (lf 68725718556701)) (node (lf 141304358756543) (lf 15838576720) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 88521357582479) (lf 126455514972206) (lf 88521357582479) (lf 88521357582479)) (node (lf 9298023808194401697948) (lf 12013928496) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 1053968771944571042) (lf 882783596853886990) (lf 1053968771944571042) (lf 1053968771944571042)) (lf 3375385))) (node (node (node (lf 2483101701) (lf 3211625) (lf 2483101701) (lf 2483101701)) (node (lf 101166882300070) (lf 1080973873006575656) (lf 101166882300070) (lf 101166882300070)) (node (lf 1646729) (lf 8190984947447971807240) (lf 1646729) (lf 1646729)) (node (lf 140203773485287) (lf 8781713113267584204826) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 86871016292486) (lf 1008893187278503966) (lf 86871016292486) (lf 86871016292486)) (node (lf 1080969475564863656) (lf 9127223304) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 1761431) (lf 8781496930589865377800) (lf 1761431) (lf 1761431)) (node (lf 8389615675) (lf 1062946276330831908) (lf 8389615675) (lf 8389615675))) (node (node (lf 33537319477275) (lf 1135030260728823904) (lf 33537319477275) (lf 33537319477275)) (node (lf 1531963) (lf 990890334647713818) (lf 1531963) (lf 1531963)) (node (lf 9298167940976408625308) (lf 130851279847436) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 70926889590849) (lf 8707746005082144538672) (lf 70926889590849) (lf 70926889590849))) (node (node (lf 8191210140627843072142) (lf 139650862661696) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 17114341567) (lf 15839158380) (lf 17114341567) (lf 17114341567)) (node (lf 1892455) (lf 8117360104038119899150) (lf 1892455) (lf 1892455)) (lf 3457315))) (node (node (node (lf 2617368583) (lf 3408249) (lf 2617368583) (lf 2617368583)) (node (lf 11068532865974057410596) (lf 9371810775139363586092) (lf 11068532865974057410596) (lf 11068532865974057410596)) (node (lf 13758931085) (lf 5903651732698609958920) (lf 13758931085) (lf 13758931085)) (node (lf 958515) (lf 122056528871456) (lf 958515) (lf 958515))) (node (node (lf 14295474309) (lf 810743599766863918) (lf 14295474309) (lf 14295474309)) (node (lf 16443187381) (lf 1071955126732570632) (lf 16443187381) (lf 16443187381)) (node (lf 16711950537) (lf 8781650052977196253192) (lf 16711950537) (lf 16711950537)) (node (lf 68727329366109) (lf 999920069864292388) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 103914386186381) (lf 123155772080156) (lf 103914386186381) (lf 103914386186381)) (node (lf 33539064504349) (lf 87966299349024) (lf 33539064504349) (lf 33539064504349)) (node (lf 1008928926708973726) (lf 990868890010124300) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 9482770504547611443392) (lf 999906875724660804) (lf 9482770504547611443392) (lf 9482770504547611443392))) (node (node (lf 106113677910173) (lf 16913399932) (lf 106113677910173) (lf 106113677910173)) (node (lf 96716463925156082222497824) (lf 1071953475719815216) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 7315742819) (lf 9445723835731228196878) (lf 7315742819) (lf 7315742819)) (lf 3408183))) (node (node (node (lf 9740205152082650513412) (lf 3309953) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 11142328850567662002214) (lf 1080987068756918336) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 184724396580936) (lf 720650712538939400) (lf 184724396580936) (lf 184724396580936)) (node (lf 8121131061) (lf 8117450185926272122912) (lf 8121131061) (lf 8121131061))) (node (node (lf 1253401) (lf 963872584167505978) (lf 1253401) (lf 1253401)) (node (lf 2023609) (lf 1062926485121556492) (lf 2023609) (lf 2023609)) (node (lf 14832853203) (lf 84671790792716) (lf 14832853203) (lf 14832853203)) (node (lf 139104664527069) (lf 140749300564016) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 52229017165851) (lf 123156577386536) (lf 52229017165851) (lf 52229017165851)) (node (lf 106115557187757) (lf 96765009592356) (lf 106115557187757) (lf 106115557187757)) (node (lf 15101321437) (lf 7231817309306648477710) (lf 15101321437) (lf 15101321437)) (node (lf 3211529) (lf 1071978764487606352) (lf 3211529) (lf 3211529))) (node (node (lf 29140078370853) (lf 6862999529118679597084) (lf 29140078370853) (lf 29140078370853)) (node (lf 7121298999747529801888) (lf 1153029268759904324) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 1639370194860933164) (lf 999883785980117018) (lf 1639370194860933164) (lf 1639370194860933164)) (lf 3227973)))) (node (node (node (node (lf 1138821) (lf 3178845) (lf 1138821) (lf 1138821)) (node (lf 1384489) (lf 1144046257351671838) (lf 1384489) (lf 1384489)) (node (lf 15436792008) (lf 1071978765091717214) (lf 15436792008) (lf 15436792008)) (node (lf 69826438324327) (lf 8781532969282489057306) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 9887652997285959254020) (lf 756688309610414104) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 1369129474381430828) (lf 1144050660901109880) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 16443416773) (lf 122054918258696) (lf 16443416773) (lf 16443416773)) (node (lf 2040055) (lf 12616957988) (lf 2040055) (lf 2040055))) (node (node (lf 85232590957989897477251082) (lf 963886877818667092) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 8120639513) (lf 1153019920428040206) (lf 8120639513) (lf 8120639513)) (node (lf 12839492372788973043740) (lf 76971182948364) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 9445881521099734106302) (lf 129757136912476) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 122608365609119) (lf 105565196386356) (lf 122608365609119) (lf 122608365609119)) (node (lf 1564735) (lf 13154803780) (lf 1564735) (lf 1564735)) (node (lf 7315693605) (lf 1071934784022020110) (lf 7315693605) (lf 7315693605)) (lf 3162395))) (node (node (node (lf 4630814725) (lf 3244397) (lf 4630814725) (lf 4630814725)) (node (lf 101166882300040) (lf 9298167911833444024360) (lf 101166882300040) (lf 101166882300040)) (node (lf 647179) (lf 5682236760618164142088) (lf 647179) (lf 647179)) (node (lf 1144046262788374702) (lf 882793492458536992) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 1204243) (lf 864783496760524840) (lf 1204243) (lf 1204243)) (node (lf 417827) (lf 806241099449761800) (lf 417827) (lf 417827)) (node (lf 16711868629) (lf 8781532959386884407304) (lf 16711868629) (lf 16711868629)) (node (lf 16980599003) (lf 1062952873400696868) (lf 16980599003) (lf 16980599003))) (node (node (lf 51131384569883) (lf 1135033559263707238) (lf 51131384569883) (lf 51131384569883)) (node (lf 138001528627387) (lf 1071941381091909658) (lf 138001528627387) (lf 138001528627387)) (node (lf 105785658228184424664186958) (lf 8117360102938608271372) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 14167680482238421270592) (lf 1062946276331094064) (lf 14167680482238421270592) (lf 14167680482238421270592))) (node (node (lf 35736342749213) (lf 16107864148) (lf 35736342749213) (lf 35736342749213)) (node (lf 12819226783) (lf 17180917811) (lf 12819226783) (lf 12819226783)) (node (lf 8121016421) (lf 7231970431693979353102) (lf 8121016421) (lf 8121016421)) (lf 3375405))) (node (node (node (lf 11208302727) (lf 3187075) (lf 11208302727) (lf 11208302727)) (node (lf 130304812884109) (lf 1080989266438029356) (lf 130304812884109) (lf 130304812884109)) (node (lf 1062970472097415308) (lf 6936669400828223897608) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 2007267) (lf 7231916398394055458848) (lf 2007267) (lf 2007267))) (node (node (lf 954862087250788484) (lf 1135002772938129454) (lf 954862087250788484) (lf 954862087250788484)) (node (lf 516147) (lf 98415686221836) (lf 516147) (lf 516147)) (node (lf 1117015867253227720) (lf 9445804897225986129928) (lf 1117015867253227720) (lf 1117015867253227720)) (node (lf 114852675792889672658288700) (lf 1071978764487606308) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 12684894365) (lf 95668115193886) (lf 12684894365) (lf 12684894365)) (node (lf 35738221977645) (lf 999887084515123232) (lf 35738221977645) (lf 35738221977645)) (node (lf 1843297) (lf 1152998479011381260) (lf 1843297) (lf 1843297)) (node (lf 3227907) (lf 8781641078763290329156) (lf 3227907) (lf 3227907))) (node (node (lf 106113677893785) (lf 7084252369413516525592) (lf 106113677893785) (lf 106113677893785)) (node (lf 106115691421857) (lf 882808893070671932) (lf 106115691421857) (lf 106115691421857)) (node (lf 16040960235) (lf 8781713106670514438158) (lf 16040960235) (lf 16040960235)) (lf 3391803))) (node (node (node (lf 756688309476966532) (lf 11543863340) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 105015240155279) (lf 1135039060378615872) (lf 105015240155279) (lf 105015240155279)) (node (lf 14698586323) (lf 8781370829800298774536) (lf 14698586323) (lf 14698586323)) (node (lf 7852564565) (lf 9445615759235775758368) (lf 7852564565) (lf 7852564565))) (node (node (lf 10805780631) (lf 954868683447631936) (lf 10805780631) (lf 10805780631)) (node (lf 1564839) (lf 806229005224329230) (lf 1564839) (lf 1564839)) (node (lf 16846151899) (lf 8191048000041778364428) (lf 16846151899) (lf 16846151899)) (node (lf 9445872513900345000124) (lf 122058407919676) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 17044242358287) (lf 136350717116456) (lf 17044242358287) (lf 17044242358287)) (node (lf 139100906021037) (lf 107764152565796) (lf 139100906021037) (lf 139100906021037)) (node (lf 15101321377) (lf 720654008121032718) (lf 15101321377) (lf 15101321377)) (node (lf 3195149) (lf 8707863122861712195676) (lf 3195149) (lf 3195149))) (node (node (lf 88255274378863047984037892) (lf 8265006121918684200988) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 9445602264933327044768) (lf 135804450734160) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 139104396091627) (lf 96767358402586) (lf 139104396091627) (lf 139104396091627)) (lf 3162443))))) (node (node (node (node (node (lf 90117) (lf 3178833) (lf 90117) (lf 90117)) (node (lf 3154436131) (lf 1080989265364287516) (lf 3154436131) (lf 3154436131)) (node (lf 11953940565910847266882) (lf 135805658841168) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 139104396091597) (lf 129752707727386) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 900812294652502148) (lf 14228217940) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 855780697969049742) (lf 8412724220483030745172) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 51132995625029) (lf 74772159692808) (lf 51132995625029) (lf 51132995625029)) (node (lf 16712114357) (lf 1153009474127659040) (lf 16712114357) (lf 16712114357))) (node (node (lf 12416458905) (lf 131954281373760) (lf 12416458905) (lf 12416458905)) (node (lf 2023575) (lf 12013649934) (lf 2023575) (lf 2023575)) (node (lf 1810525) (lf 6493974566855176880140) (lf 1810525) (lf 1810525)) (node (lf 70927023726687) (lf 120959433146436) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 86441664369572614550798358) (lf 102266124582956) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 139101174472877) (lf 120958292295716) (lf 139101174472877) (lf 139101174472877)) (node (lf 17248821409) (lf 8191075022739054264334) (lf 17248821409) (lf 17248821409)) (node (lf 3162383) (lf 9445804944504986124382) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1335431) (lf 3162463) (lf 1335431) (lf 1335431)) (node (lf 31338833158153) (lf 8486276985408123666472) (lf 31338833158153) (lf 31338833158153)) (node (lf 1646665) (lf 630578717038575624) (lf 1646665) (lf 1646665)) (node (lf 13503516619794991923246) (lf 1071941381092147226) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 7527046286980775231620) (lf 1035911486507892760) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 132504104607919) (lf 1112467182413004808) (lf 132504104607919) (lf 132504104607919)) (node (lf 1761367) (lf 792708306576998408) (lf 1761367) (lf 1761367)) (node (lf 13872528070710259515448) (lf 15838576676) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 6862900449933387776138) (lf 131955757768790) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 12953526441) (lf 12013748250) (lf 12953526441) (lf 12953526441)) (node (lf 139103322218653) (lf 96766418878476) (lf 139103322218653) (lf 139103322218653)) (node (lf 70927023841401) (lf 140752387571806) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 122608365592731) (lf 105565599039546) (lf 122608365592731) (lf 122608365592731)) (node (lf 8523341883) (lf 2023504) (lf 8523341883) (lf 8523341883)) (node (lf 134706081079493) (lf 9530114062) (lf 134706081079493) (lf 134706081079493)) (lf 3408159))) (node (node (node (lf 13221601413) (lf 3309935) (lf 13221601413) (lf 13221601413)) (node (lf 33538393350157) (lf 7084360466799689891884) (lf 33538393350157) (lf 33538393350157)) (node (lf 1679499) (lf 6936615357632695353352) (lf 1679499) (lf 1679499)) (node (lf 141303419363505) (lf 1071944679626670112) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 1269907) (lf 131952670761000) (lf 1269907) (lf 1269907)) (node (lf 1466515) (lf 135798813491208) (lf 1466515) (lf 1466515)) (node (lf 14430052505) (lf 1071931485487497224) (lf 14430052505) (lf 14430052505)) (node (lf 16846250171) (lf 1071964470836232228) (lf 16846250171) (lf 16846250171))) (node (node (lf 10805813403) (lf 85772107743256) (lf 10805813403) (lf 10805813403)) (node (lf 1126004372998078618) (lf 12013797408) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 140202833862875) (lf 7231970430594467725324) (lf 140202833862875) (lf 140202833862875)) (node (lf 141304224686273) (lf 8707863098672456384560) (lf 141304224686273) (lf 141304224686273))) (node (node (lf 53328528777241) (lf 138553498501216) (lf 53328528777241) (lf 53328528777241)) (node (lf 70922862583841) (lf 990888681219186736) (lf 70922862583841) (lf 70922862583841)) (node (lf 6778593321) (lf 8191237152325639897102) (lf 6778593321) (lf 6778593321)) (lf 3178801))) (node (node (node (lf 1237127) (lf 3441021) (lf 1237127) (lf 1237127)) (node (lf 129754989961356) (lf 7084387492795500675124) (lf 129754989961356) (lf 129754989961356)) (node (lf 6375989263) (lf 8707556831907562078216) (lf 6375989263) (lf 6375989263)) (node (lf 2056419) (lf 8781442900588476366880) (lf 2056419) (lf 2056419))) (node (node (lf 5838725143) (lf 1008905281906409524) (lf 5838725143) (lf 5838725143)) (node (lf 974887) (lf 882803942651101196) (lf 974887) (lf 974887)) (node (lf 1117015867118911640) (lf 6936615359831718608908) (lf 1117015867118911640) (lf 1117015867118911640)) (node (lf 139105067180221) (lf 103365904662576) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 12684861581) (lf 16107421726) (lf 12684861581) (lf 12684861581)) (node (lf 68723570745373) (lf 1071944679626792992) (lf 68723570745373) (lf 68723570745373)) (node (lf 53332689952801) (lf 8707863078881247084556) (lf 53332689952801) (lf 53332689952801)) (node (lf 3449251) (lf 9445795923012080205892) (lf 3449251) (lf 3449251))) (node (node (lf 1008911880453079196) (lf 7822176177757792567324) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 106115557105825) (lf 107764152664132) (lf 106115557105825) (lf 106115557105825)) (node (lf 1126030764565946594) (lf 720660608143589402) (lf 1126030764565946594) (lf 1126030764565946594)) (lf 3350935)))) (node (node (node (node (lf 155655) (lf 3293521) (lf 155655) (lf 155655)) (node (lf 11745435815) (lf 1135039057962696732) (lf 11745435815) (lf 11745435815)) (node (lf 125908377215173) (lf 140754065293392) (lf 125908377215173) (lf 125908377215173)) (node (lf 9298240007368016167116) (lf 8117360110635189665818) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 1155211) (lf 15436177510) (lf 1155211) (lf 1155211)) (node (lf 8781505959783715618958) (lf 9298185957018279116896) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14295916741) (lf 1071931485487136776) (lf 14295916741) (lf 14295916741)) (node (lf 16443547861) (lf 9445723845626832846880) (lf 16443547861) (lf 16443547861))) (node (node (lf 1515673) (lf 1008916277022687304) (lf 1515673) (lf 1515673)) (node (lf 3825639449) (lf 882803942785318926) (lf 3825639449) (lf 3825639449)) (node (lf 68725987057749) (lf 8707583855704349605900) (lf 68725987057749) (lf 68725987057749)) (node (lf 141304358985951) (lf 140750642741316) (lf 141304358985951) (lf 141304358985951))) (node (node (lf 88521357615247) (lf 16107536428) (lf 88521357615247) (lf 88521357615247)) (node (lf 139100905906333) (lf 130849870561316) (lf 139100905906333) (lf 139100905906333)) (node (lf 15772475619) (lf 9529753614) (lf 15772475619) (lf 15772475619)) (lf 3293455))) (node (node (node (lf 729663413244969092) (lf 3342687) (lf 729663413244969092) (lf 729663413244969092)) (node (lf 97318121824393) (lf 7379562412976084877352) (lf 97318121824393) (lf 97318121824393)) (node (lf 5436416009) (lf 7231754255613330292744) (lf 5436416009) (lf 5436416009)) (node (lf 140203907735783) (lf 8781641055673546145818) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 9961593105863866925062) (lf 837756401438113822) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 1080961229026328744) (lf 1112477078017802248) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 1761491) (lf 8781442887394336833544) (lf 1761491) (lf 1761491)) (node (lf 1153058410315284664) (lf 96762392346660) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 8043618172539877081226) (lf 1035951068926492768) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 16711622825) (lf 84667764465690) (lf 16711622825) (lf 16711622825)) (node (lf 9298167940976811344028) (lf 120955675049996) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 70927023808577) (lf 882802289357127728) (lf 70927023808577) (lf 70927023808577))) (node (node (lf 8191075032088930599054) (lf 125357211287616) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 12953575611) (lf 14899634270) (lf 12953575611) (lf 12953575611)) (node (lf 134155788370116) (lf 130851414065166) (lf 134155788370116) (lf 134155788370116)) (lf 3211553))) (node (node (node (lf 1543577607) (lf 3424627) (lf 1543577607) (lf 1543577607)) (node (lf 59927477723173) (lf 1080969475228434476) (lf 59927477723173) (lf 59927477723173)) (node (lf 128657491853450) (lf 8707502788712033533960) (lf 128657491853450) (lf 128657491853450)) (node (lf 1153054011731837104) (lf 107762877497376) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 14295474323) (lf 1035922481624170540) (lf 14295474323) (lf 14295474323)) (node (lf 11363716799950966136882) (lf 999897532694511624) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 16711852233) (lf 8781641045777941495816) (lf 16711852233) (lf 16711852233)) (node (lf 70926889492573) (lf 129749620490276) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 10537361549) (lf 86871887822876) (lf 10537361549) (lf 10537361549)) (node (lf 35738222026781) (lf 846764694902824992) (lf 35738222026781) (lf 35738222026781)) (node (lf 122610245099679) (lf 8191237151226128269324) (lf 122610245099679) (lf 122610245099679)) (node (lf 9482770506747171700928) (lf 8707854098070271393852) (lf 9482770506747171700928) (lf 9482770506747171700928))) (node (node (lf 10625756967207516225564) (lf 138553766936676) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 70922862567473) (lf 1112511165563125808) (lf 70922862567473) (lf 70922862567473)) (node (lf 1621361843262521384) (lf 1071934784022380558) (lf 1621361843262521384) (lf 1621361843262521384)) (lf 3391797))) (node (node (node (lf 40134926082057) (lf 3441023) (lf 40134926082057) (lf 40134926082057)) (node (lf 61026049777679) (lf 1080969476167958586) (lf 61026049777679) (lf 61026049777679)) (node (lf 1513262256791076936) (lf 6493974564656153624584) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 9224480056518695862450) (lf 8707709967489032486944) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 10671546503) (lf 1135006071473012788) (lf 10671546503) (lf 10671546503)) (node (lf 1564857) (lf 135799081926668) (lf 1564857) (lf 1564857)) (node (lf 8255168603) (lf 8707502790911056789516) (lf 8255168603) (lf 8255168603)) (node (lf 141304224653533) (lf 122057602613296) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 8117414157133615939724) (lf 105564391079976) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 95509714816837451367415836) (lf 1466404) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 70925010313249) (lf 84671925010446) (lf 70925010313249) (lf 70925010313249)) (node (lf 3383707) (lf 1071977664975962192) (lf 3383707) (lf 3383707))) (node (node (lf 15235080355) (lf 6641602571436743295004) (lf 15235080355) (lf 15235080355)) (node (lf 141300197695665) (lf 1062957276212330564) (lf 141300197695665) (lf 141300197695665)) (node (lf 68726792478765) (lf 882790193923653658) (lf 68726792478765) (lf 68726792478765)) (lf 3547567)))) (node (node (node (node (lf 548883) (lf 3408215) (lf 548883) (lf 548883)) (node (lf 15503581351) (lf 1080969474288910366) (lf 15503581351) (lf 15503581351)) (node (lf 1026937276696404100) (lf 1062971565098647603) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 9298226494919463764140) (lf 8781496940485470027802) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 1206980094170578948) (lf 16644137080) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 35737416622121) (lf 1144046261780856928) (lf 35737416622121) (lf 35737416622121)) (node (lf 14832804037) (lf 107761266884616) (lf 14832804037) (lf 14832804037)) (node (lf 1040503) (lf 8781713116566119088160) (lf 1040503) (lf 1040503))) (node (node (lf 1269787) (lf 131954817695811) (lf 1269787) (lf 1269787)) (node (lf 8120705081) (lf 1062947927880466446) (lf 8120705081) (lf 8120705081)) (node (lf 12839492374438441861204) (lf 792710503452672012) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 140204578824415) (lf 15972810832) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 122606352326807) (lf 16107552814) (lf 122606352326807) (lf 122606352326807)) (node (lf 9298023808194401632412) (lf 11812134960) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 1876069) (lf 990869989521391630) (lf 1876069) (lf 1876069)) (lf 3408153))) (node (node (node (lf 4630585349) (lf 3309929) (lf 4630585349) (lf 4630585349)) (node (lf 96768366002312) (lf 8265096200508301541416) (lf 96768366002312) (lf 96768366002312)) (node (lf 13490495625) (lf 8707493781512778776584) (lf 13490495625) (lf 13490495625)) (node (lf 140203773452463) (lf 10737713184) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 95667109314694) (lf 774711504212951080) (lf 95667109314694) (lf 95667109314694)) (node (lf 1466419) (lf 12013600776) (lf 1466419) (lf 1466419)) (node (lf 14967038163) (lf 882780299124572168) (lf 14967038163) (lf 14967038163)) (node (lf 8523833403) (lf 1071953475719790628) (lf 8523833403) (lf 8523833403))) (node (node (lf 51129505521691) (lf 1144037459983581280) (lf 51129505521691) (lf 51129505521691)) (node (lf 11585104751533025091634) (lf 999883785980239898) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 1826911) (lf 140746884644876) (lf 1826911) (lf 1826911)) (node (lf 70926889394241) (lf 8781532981377116962864) (lf 70926889394241) (lf 70926889394241))) (node (node (lf 8191210140077751713934) (lf 123158724870216) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12819325103) (lf 16577822828) (lf 12819325103) (lf 12819325103)) (node (lf 16040911075) (lf 8191147080333092323342) (lf 16040911075) (lf 16040911075)) (lf 3195173))) (node (node (node (lf 9666265043505212620807) (lf 3424633) (lf 9666265043505212620807) (lf 9666265043505212620807)) (node (lf 103915728511117) (lf 8412616112101741101100) (lf 103915728511117) (lf 103915728511117)) (node (lf 15906611405) (lf 693629111821877256) (lf 15906611405) (lf 15906611405)) (node (lf 1007667) (lf 129753110380576) (lf 1007667) (lf 1007667))) (node (node (lf 810733705035399300) (lf 837765197531136046) (lf 810733705035399300) (lf 810733705035399300)) (node (lf 16443220149) (lf 1071931486091722760) (lf 16443220149) (lf 16443220149)) (node (lf 15101141145) (lf 9445732839631948070920) (lf 15101141145) (lf 15101141145)) (node (lf 68726792364093) (lf 1062970465587003428) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 121506572230797) (lf 16107405340) (lf 121506572230797) (lf 121506572230797)) (node (lf 68723570860085) (lf 98417028759584) (lf 68723570860085) (lf 68723570860085)) (node (lf 1144037465621479582) (lf 999876089399083020) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 9482761497348356702400) (lf 1071964470836330564) (lf 9482761497348356702400) (lf 9482761497348356702400))) (node (node (lf 123705863954589) (lf 17047617662) (lf 123705863954589) (lf 123705863954589)) (node (lf 96718788228421268288241712) (lf 1071953476324278320) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 8255283307) (lf 8707863079980758712334) (lf 8255283307) (lf 8255283307)) (lf 3424567))) (node (node (node (lf 9740205152083657170950) (lf 10201686040) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 11142328850567594819598) (lf 9371954901322555981888) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 5839167571) (lf 8117288043145546956808) (lf 5839167571) (lf 5839167571)) (node (lf 8389566565) (lf 8191237162221244547104) (lf 8389566565) (lf 8389566565))) (node (node (lf 1261038684137005078) (lf 1035930178205564986) (lf 1261038684137005078) (lf 1261038684137005078)) (node (lf 1564851) (lf 1062926485860220940) (lf 1564851) (lf 1564851)) (node (lf 16846135515) (lf 6493947545257412608012) (lf 16846135515) (lf 16846135515)) (node (lf 139104127525053) (lf 107764756545596) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 18144022421519) (lf 125355600674856) (lf 18144022421519) (lf 18144022421519)) (node (lf 106115557187741) (lf 135801497583652) (lf 106115557187741) (lf 106115557187741)) (node (lf 141302345490653) (lf 8191048001141289992206) (lf 141302345490653) (lf 141302345490653)) (node (lf 3227913) (lf 1071986461069115472) (lf 3227913) (lf 3227913))) (node (node (lf 55528357437477) (lf 7084360458003596869660) (lf 55528357437477) (lf 55528357437477)) (node (lf 9445602264933595545776) (lf 1153057307447263300) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1639378441399517228) (lf 1062934181702828058) (lf 1639378441399517228) (lf 1639378441399517228)) (lf 3260741)))) (node (node (node (node (lf 1204357) (lf 3195229) (lf 1204357) (lf 1204357)) (node (lf 22542605918217) (lf 9372080983420424912926) (lf 22542605918217) (lf 22542605918217)) (node (lf 14362935430) (lf 1153043562411065438) (lf 14362935430) (lf 14362935430)) (node (lf 61030076833839) (lf 9445615755937240875034) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 774704907278172292) (lf 810731505138958360) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 1369129474381430824) (lf 1144052859924365436) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 1745093) (lf 129751499767816) (lf 1745093) (lf 1745093)) (node (lf 2089207) (lf 13153894436) (lf 2089207) (lf 2089207))) (node (node (lf 85232590957988797898440714) (lf 1035944471856726100) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 12953526453) (lf 720660606197432346) (lf 12953526453) (lf 12953526453)) (node (lf 12839492374438441811996) (lf 990868890009763852) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 9445881521099733975230) (lf 130856648556636) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 87421577519247) (lf 123157382692916) (lf 87421577519247) (lf 87421577519247)) (node (lf 4362592315) (lf 16577495108) (lf 4362592315) (lf 4362592315)) (node (lf 7852564549) (lf 1152999578522648590) (lf 7852564549) (lf 7852564549)) (lf 3195163))) (node (node (node (lf 9463472261) (lf 3309933) (lf 9463472261) (lf 9463472261)) (node (lf 1417261) (lf 1080989266169593896) (lf 1417261) (lf 1417261)) (node (lf 876635) (lf 5903597689503081414664) (lf 876635) (lf 876635)) (node (lf 1144046262788341934) (lf 87966299226144) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 1812127763) (lf 900812293779554344) (lf 1812127763) (lf 1812127763)) (node (lf 417811) (lf 1112485874110955528) (lf 417811) (lf 417811)) (node (lf 14430150809) (lf 9445615746041636225032) (lf 14430150809) (lf 14430150809)) (node (lf 16980598971) (lf 1071960072789655588) (lf 16980598971) (lf 16980598971))) (node (node (lf 33537319477261) (lf 138554572365948) (lf 33537319477261) (lf 33537319477261)) (node (lf 138001394393243) (lf 1153006175592538138) (lf 138001394393243) (lf 138001394393243)) (node (lf 105784551419033653416149022) (lf 8191147079233580695564) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 14167680482238152835136) (lf 1071953475720052784) (lf 14167680482238152835136) (lf 14167680482238152835136))) (node (node (lf 53328528793629) (lf 138552693194836) (lf 53328528793629) (lf 53328528793629)) (node (lf 17114325167) (lf 17181335680) (lf 17114325167) (lf 17114325167)) (node (lf 6913040425) (lf 8117414147233648443406) (lf 6913040425) (lf 6913040425)) (lf 3440941))) (node (node (node (lf 1122439) (lf 3219847) (lf 1122439) (lf 1122439)) (node (lf 103365905588364) (lf 1080969475362652206) (lf 103365905588364) (lf 103365905588364)) (node (lf 6376005711) (lf 7231817306008113594376) (lf 6376005711) (lf 6376005711)) (node (lf 2007251) (lf 792721500716531744) (lf 2007251) (lf 2007251))) (node (node (lf 954862087519223940) (lf 837768496066019380) (lf 954862087519223940) (lf 954862087519223940)) (node (lf 417831) (lf 9395658764) (lf 417831) (lf 417831)) (node (lf 1008923978503880856) (lf 5903597691702104670220) (lf 1008923978503880856) (lf 1008923978503880856)) (node (lf 141304224768237) (lf 1153043558988234788) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 14832378013) (lf 98966650126366) (lf 14832378013) (lf 14832378013)) (node (lf 35738221977629) (lf 999897534305124384) (lf 35738221977629) (lf 35738221977629)) (node (lf 53332690051153) (lf 8191345237617185357836) (lf 53332690051153) (lf 53332690051153)) (node (lf 3252619) (lf 9445723865418042146884) (lf 3252619) (lf 3252619))) (node (node (lf 123708011454621) (lf 8264843990133075312664) (lf 123708011454621) (lf 123708011454621)) (node (lf 106115691323553) (lf 990895278289027123) (lf 106115691323553) (lf 106115691323553)) (node (lf 15906726115) (lf 9445804900524521013262) (lf 15906726115) (lf 15906726115)) (lf 3440955))) (node (node (node (lf 900803497552822404) (lf 11678081070) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 131404458762415) (lf 1144046259633373248) (lf 131404458762415) (lf 131404458762415)) (node (lf 14698602707) (lf 9445453616455050592264) (lf 14698602707) (lf 14698602707)) (node (lf 7852433461) (lf 990879885126402080) (lf 7852433461) (lf 7852433461))) (node (node (lf 10268893321) (lf 963875882702389312) (lf 10268893321) (lf 10268893321)) (node (lf 1564823) (lf 806232303759261710) (lf 1564823) (lf 1564823)) (node (lf 14967070875) (lf 8781343810401557757964) (lf 14967070875) (lf 14967070875)) (node (lf 9445872513899808129212) (lf 129754989428796) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 34636696870927) (lf 138549740404776) (lf 34636696870927) (lf 34636696870927)) (node (lf 106115557138605) (lf 5369126948) (lf 106115557138605) (lf 106115557138605)) (node (lf 141302345490593) (lf 87970459942926) (lf 141302345490593) (lf 141302345490593)) (node (lf 3244301) (lf 8781650099156684619868) (lf 3244301) (lf 3244301))) (node (node (lf 88255274414891845003001860) (lf 9371810766343270563868) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 9445602263833815416992) (lf 122052099571763) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 139104127639781) (lf 103364428267546) (lf 139104127639781) (lf 139104127639781)) (lf 3195211))))) (node (node (node (node (node (lf 155653) (lf 3211601) (lf 155653) (lf 155653)) (node (lf 3154436103) (lf 9298185919634883772444) (lf 3154436103) (lf 3154436103)) (node (lf 11953868501719538221060) (lf 140746078945331) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 139104396091565) (lf 130852219371546) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 106507) (lf 14362435670) (lf 106507) (lf 106507)) (node (lf 1071961176731410598) (lf 1080987070099095636) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 64327672045637) (lf 990866690986508296) (lf 64327672045637) (lf 64327672045637)) (node (lf 16980549861) (lf 8191345248612301635616) (lf 16980549861) (lf 16980549861))) (node (node (lf 1319065) (lf 1135012668542779456) (lf 1319065) (lf 1319065)) (node (lf 9076653869361316282518) (lf 806241099852414990) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 68725718605909) (lf 7231844329804901122060) (lf 68725718605909) (lf 68725718605909)) (node (lf 115457138711704186634747966) (lf 122058944790596) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 86441664369572614550765582) (lf 105564659515436) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 139101174472861) (lf 122057803939876) (lf 139101174472861) (lf 139101174472861)) (node (lf 1153045214564941984) (lf 8707583856803861233678) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3211535))) (node (node (node (lf 1204363) (lf 3211615) (lf 1204363) (lf 1204363)) (node (lf 2751766537) (lf 9150359772062875484200) (lf 2751766537) (lf 2751766537)) (node (lf 5436416069) (lf 76974940848136) (lf 5436416069) (lf 5436416069)) (node (lf 13503584176538449985582) (lf 1153006175592775706) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 1171471) (lf 1134990678310223896) (lf 1171471) (lf 1171471)) (node (lf 132504104607917) (lf 693629112828510216) (lf 132504104607917) (lf 132504104607917)) (node (lf 12618104422856248672278) (lf 8117360100739585015816) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 17249018101) (lf 15972810788) (lf 17249018101) (lf 17249018101))) (node (node (lf 8043492070650799079562) (lf 1135024763170685014) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 12953526425) (lf 792718200235491354) (lf 12953526425) (lf 12953526425)) (node (lf 139103053652125) (lf 103363488743436) (lf 139103053652125) (lf 139103053652125)) (node (lf 70927023841377) (lf 130857722298476) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 122606218043535) (lf 125356808634426) (lf 122606218043535) (lf 122606218043535)) (node (lf 4228243487) (lf 14764703795) (lf 4228243487) (lf 4228243487)) (node (lf 1099008066820260036) (lf 120955809267726) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 3440927))) (node (node (node (lf 1613957) (lf 3482023) (lf 1613957) (lf 1613957)) (node (lf 59927477755949) (lf 9297969755648862617644) (lf 59927477755949) (lf 59927477755949)) (node (lf 1925339) (lf 7231763262812585050120) (lf 1925339) (lf 1925339)) (node (lf 141303419347121) (lf 1153009474127298592) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 1728659) (lf 1134999474403246120) (lf 1728659) (lf 1728659)) (node (lf 1482805) (lf 990866690986631176) (lf 1482805) (lf 1482805)) (node (lf 16711868569) (lf 1152996279988125704) (lf 16711868569) (lf 16711868569)) (node (lf 16846119099) (lf 1153029265336860708) (lf 16846119099) (lf 16846119099))) (node (node (lf 88521223397517) (lf 92369177608216) (lf 88521223397517) (lf 88521223397517)) (node (lf 1548349) (lf 10738393120) (lf 1548349) (lf 1548349)) (node (lf 123710025195679) (lf 8781496932788888633356) (lf 123710025195679) (lf 123710025195679)) (node (lf 141303956250849) (lf 8781650074967428808752) (lf 141303956250849) (lf 141303956250849))) (node (node (lf 53330676293661) (lf 139653010145376) (lf 53330676293661) (lf 53330676293661)) (node (lf 35738222010417) (lf 990888683031461936) (lf 35738222010417) (lf 35738222010417)) (node (lf 8120770601) (lf 8707745986390446866446) (lf 8120770601) (lf 8120770601)) (lf 3211569))) (node (node (node (lf 1368199) (lf 3539325) (lf 1368199) (lf 1368199)) (node (lf 1062952877965025420) (lf 1080969475765305396) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 7449731087) (lf 8781343808202534502408) (lf 7449731087) (lf 7449731087)) (node (lf 2056371) (lf 7231970441589584003104) (lf 2056371) (lf 2056371))) (node (node (lf 10268893331) (lf 1026919680415924276) (lf 10268893331) (lf 10268893331)) (node (lf 974871) (lf 76971183071244) (lf 974871) (lf 974871)) (node (lf 1794139) (lf 7231763265011608305676) (lf 1794139) (lf 1794139)) (node (lf 141304224719085) (lf 107763951239216) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 14832345229) (lf 138549069316126) (lf 14832345229) (lf 14832345229)) (node (lf 95507501207548606221221916) (lf 1071944680231256096) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 70925010329633) (lf 8781650055176219508748) (lf 70925010329633) (lf 70925010329633)) (node (lf 3514795) (lf 9445804930211334963268) (lf 3514795) (lf 3514795))) (node (node (lf 1008911880453079192) (lf 8264898035527627112476) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 141300197728433) (lf 990899682174271556) (lf 141300197728433) (lf 141300197728433)) (node (lf 1941613) (lf 10335059994) (lf 1941613) (lf 1941613)) (lf 3375425)))) (node (node (node (node (lf 286727) (lf 3342673) (lf 286727) (lf 286727)) (node (lf 11342766215) (lf 1080958479172468766) (lf 11342766215) (lf 11342766215)) (node (lf 1026937276964864197) (lf 999920075568562268) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 9298240007368016167084) (lf 8707655920994969059354) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 1171595) (lf 1966091) (lf 1171595) (lf 1171595)) (node (lf 1071961176664227982) (lf 1080990369439334496) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1745107) (lf 1152996279987765256) (lf 1745107) (lf 1745107)) (node (lf 16443547829) (lf 8707863089876363362336) (lf 16443547829) (lf 16443547829))) (node (node (lf 10805780617) (lf 1008916274136809539) (lf 10805780617) (lf 10805780617)) (node (lf 8120639541) (lf 882783600276701198) (lf 8120639541) (lf 8120639541)) (node (lf 53332555767837) (lf 8781370831999322030092) (lf 53332555767837) (lf 53332555767837)) (node (lf 141304358887647) (lf 14764703824) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 105014166282395) (lf 136350985551916) (lf 105014166282395) (lf 105014166282395)) (node (lf 7084401006900703232156) (lf 140749501890596) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 15504007331) (lf 792711602964299790) (lf 15504007331) (lf 15504007331)) (lf 3326223))) (node (node (node (lf 1089541) (lf 3375457) (lf 1089541) (lf 1089541)) (node (lf 101716705222793) (lf 8265006128515753967656) (lf 101716705222793) (lf 101716705222793)) (node (lf 1646789) (lf 630578719991365640) (lf 1646789) (lf 1646789)) (node (lf 132507192058031) (lf 9445723842328297963546) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 9961593105864873598986) (lf 864777999202385950) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 1080969475564880044) (lf 74770213535752) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 1827031) (lf 7231970428395444469768) (lf 1827031) (lf 1827031)) (node (lf 2056315) (lf 990888681219162148) (lf 2056315) (lf 2056315))) (node (node (lf 1286173) (lf 131956428857440) (lf 1286173) (lf 1286173)) (node (lf 16711622809) (lf 135800021450778) (lf 16711622809) (lf 16711622809)) (node (lf 9298167940976811278492) (lf 122055186694156) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 70927023611969) (lf 8117450194722365145136) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 8191210140627843104918) (lf 16107700288) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 12953575599) (lf 14899142750) (lf 12953575599) (lf 12953575599)) (node (lf 1099008066820260036) (lf 140747018862606) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 3277089))) (node (node (node (lf 2617319431) (lf 3473779) (lf 2617319431) (lf 2617319431)) (node (lf 59926403915789) (lf 9150449846254446313516) (lf 59926403915789) (lf 59926403915789)) (node (lf 14832738501) (lf 8781289765007005958152) (lf 14832738501) (lf 14832738501)) (node (lf 140753663541424) (lf 10738073632) (lf 140753663541424) (lf 140753663541424))) (node (node (lf 14295474329) (lf 131952939196460) (lf 14295474329) (lf 14295474329)) (node (lf 11363716797751741530148) (lf 1062947927477813256) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 14295834777) (lf 9445723832432693313544) (lf 14295834777) (lf 14295834777)) (node (lf 70926889492541) (lf 130849266335780) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 12684861595) (lf 94568469331996) (lf 12684861595) (lf 12684861595)) (node (lf 68723839311931) (lf 882803943993278496) (lf 68723839311931) (lf 68723839311931)) (node (lf 140202699579551) (lf 8781532961585907662860) (lf 140202699579551) (lf 140202699579551)) (node (lf 9482770506747171569856) (lf 8781641074365243818044) (lf 9482770506747171569856) (lf 9482770506747171569856))) (node (node (lf 10625756967207516225560) (lf 16108011622) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 70922862567457) (lf 1062946276330856496) (lf 70922862567457) (lf 70922862567457)) (node (lf 1925227) (lf 8191345238716696985614) (lf 1925227) (lf 1925227)) (lf 3522869))) (node (node (node (lf 9740061028098481635332) (lf 3539327) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 61027123585039) (lf 1080987068354265146) (lf 61027123585039) (lf 61027123585039)) (node (lf 184723389923400) (lf 6936696422425988169736) (lf 184723389923400) (lf 184723389923400)) (node (lf 2007157) (lf 8781496943784004911136) (lf 2007157) (lf 2007157))) (node (node (lf 14429708439) (lf 1144013270727770164) (lf 14429708439) (lf 14429708439)) (node (lf 1515687) (lf 990890333708189708) (lf 1515687) (lf 1515687)) (node (lf 6376087579) (lf 8781289767206029213708) (lf 6376087579) (lf 6376087579)) (node (lf 141304224653501) (lf 129754184122416) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 1302559) (lf 109962437656616) (lf 1302559) (lf 1302559)) (node (lf 95509714830349899516968988) (lf 96760446189604) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 70925010214945) (lf 6493947546356924235790) (lf 70925010214945) (lf 70925010214945)) (node (lf 3424519) (lf 1153042459476590672) (lf 3424519) (lf 3424519))) (node (node (lf 124256760676515) (lf 6862963500321660567580) (lf 124256760676515) (lf 124256760676515)) (node (lf 141300197695649) (lf 1071964475467087940) (lf 141300197695649) (lf 141300197695649)) (node (lf 68726792429613) (lf 84667764342810) (lf 68726792429613) (lf 68726792429613)) (lf 3178821)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3424599) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15503515783) (lf 1080987066475216926) (lf 15503515783) (lf 15503515783)) (node (lf 1026937276964839556) (lf 1062971565836959838) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 9298240007367613317292) (lf 8117450182627737239578) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 1206988890263601156) (lf 16912572540) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 11215908654132681343016) (lf 1144046262049292388) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 16443482325) (lf 9127460872) (lf 16443482325) (lf 16443482325)) (node (lf 974951) (lf 9445804910420125663264) (lf 974951) (lf 974951))) (node (node (lf 85231410240267290920763402) (lf 1135017066589290568) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 3825541145) (lf 1112518859862933518) (lf 3825541145) (lf 3825541145)) (node (lf 12839366271999406669852) (lf 846753699786424332) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 140203773386943) (lf 17180917840) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 105014166282383) (lf 139649654702126) (lf 105014166282383) (lf 105014166282383)) (node (lf 9298010295745849426076) (lf 12616958003) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 6778806341) (lf 999877188910350350) (lf 6778806341) (lf 6778806341)) (lf 3424537))) (node (node (node (lf 2483134469) (lf 3178861) (lf 2483134469) (lf 2483134469)) (node (lf 101166412513416) (lf 9298113868637915480104) (lf 101166412513416) (lf 101166412513416)) (node (lf 745551) (lf 8781280757807751200776) (lf 745551) (lf 745551)) (node (lf 1144046262788374758) (lf 792721498568949792) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 95668115988618) (lf 783718703467708456) (lf 95668115988618) (lf 95668115988618)) (node (lf 434227) (lf 16577003528) (lf 434227) (lf 434227)) (node (lf 15101255893) (lf 8117450172732132589576) (lf 15101255893) (lf 15101255893)) (node (lf 17114833147) (lf 882808885621522468) (lf 17114833147) (lf 17114833147))) (node (node (lf 33537051025421) (lf 1135032459752079460) (lf 33537051025421) (lf 33537051025421)) (node (lf 94905178124558541550665754) (lf 999897533902471194) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 69825498701855) (lf 7231916387398939181068) (lf 69825498701855) (lf 69825498701855)) (node (lf 70926620958785) (lf 990888681219424304) (lf 70926620958785) (lf 70926620958785))) (node (node (lf 1318945) (lf 16107765832) (lf 1318945) (lf 1318945)) (node (lf 12819325087) (lf 15972810803) (lf 12819325087) (lf 12819325087)) (node (lf 16040911015) (lf 8707655914397899292686) (lf 16040911015) (lf 16040911015)) (lf 3227941))) (node (node (node (lf 9597689991) (lf 3449251) (lf 9597689991) (lf 9597689991)) (node (lf 130304812916909) (lf 1080973873275011116) (lf 130304812916909) (lf 130304812916909)) (node (lf 14832738445) (lf 84671522357256) (lf 14832738445) (lf 14832738445)) (node (lf 111830139851395718072385586) (lf 130852622024736) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 954848893111255172) (lf 963865987097739310) (lf 954848893111255172) (lf 954848893111255172)) (node (lf 1098981675520925874) (lf 806222408020246540) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 16711950489) (lf 8781713103371979554824) (lf 16711950489) (lf 16711950489)) (node (lf 114852675792889672658419804) (lf 1071977664975962148) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 121508719730843) (lf 138548935098396) (lf 121508719730843) (lf 121508719730843)) (node (lf 33539064438813) (lf 135800424103968) (lf 33539064438813) (lf 33539064438813)) (node (lf 1144037465621446814) (lf 1062926485121794060) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 3162371) (lf 1153029265336959044) (lf 3162371) (lf 3162371))) (node (node (lf 106113677910169) (lf 138555109113976) (lf 106113677910169) (lf 106113677910169)) (node (lf 96718788228421268288241696) (lf 1112519961656279088) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 7449960547) (lf 8781650056275731136526) (lf 7449960547) (lf 7449960547)) (lf 3506487))) (node (node (node (lf 9740205152083657170948) (lf 10604339230) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 97318524477583) (lf 9150611986836148224064) (lf 97318524477583) (lf 97318524477583)) (node (lf 5704933395) (lf 8191075019440519381000) (lf 5704933395) (lf 5704933395)) (node (lf 8389566549) (lf 8707745996286051516448) (lf 8389566549) (lf 8389566549))) (node (node (lf 1261038683667218440) (lf 1135009370007896122) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 1466535) (lf 1112519959240359948) (lf 1466535) (lf 1466535)) (node (lf 14832853147) (lf 7231817308207136849932) (lf 14832853147) (lf 14832853147)) (node (lf 9445872513900345131228) (lf 12617121852) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 34636831121423) (lf 126455112319016) (lf 34636831121423) (lf 34636831121423)) (node (lf 103916399665325) (lf 103358119960612) (lf 103916399665325) (lf 103916399665325)) (node (lf 123710025212065) (lf 8707556835206096961550) (lf 123710025212065) (lf 123710025212065)) (node (lf 3326217) (lf 1153051255569743952) (lf 3326217) (lf 3326217))) (node (node (lf 55528894308389) (lf 1080962877084827676) (lf 55528894308389) (lf 55528894308389)) (node (lf 9445602264933595545760) (lf 120952453726259) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 13429788191944845590572) (lf 1071941381091786778) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 3293509)))) (node (node (node (node (lf 1335429) (lf 3277149) (lf 1335429) (lf 1335429)) (node (lf 2751782921) (lf 6420241649148895789096) (lf 2751782921) (lf 2751782921)) (node (lf 15436677254) (lf 5239505895649074839560) (lf 15436677254) (lf 15436677254)) (node (lf 69826438324271) (lf 990876586591518746) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 918820095354028164) (lf 864774700667502616) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 1369129474381414440) (lf 2023475) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 2007253) (lf 130851011411976) (lf 2007253) (lf 2007253)) (node (lf 2023655) (lf 655396) (lf 2023655) (lf 2023655))) (node (node (lf 85232590957989897410068490) (lf 1008923973604081750) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 12416622761) (lf 84665818185754) (lf 12416622761) (lf 12416622761)) (node (lf 139103053766869) (lf 999876089398722572) (lf 139103053766869) (lf 139103053766869)) (node (lf 9445881518900173848766) (lf 140752253354076) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 122606218076311) (lf 125356405981236) (lf 122606218076311) (lf 122606218076311)) (node (lf 4362592303) (lf 655411) (lf 4362592303) (lf 4362592303)) (node (lf 6778560549) (lf 96766553096206) (lf 6778560549) (lf 6778560549)) (lf 3277083))) (node (node (node (lf 1122437) (lf 3342701) (lf 1122437) (lf 1122437)) (node (lf 33538393350181) (lf 9371972902526925963304) (lf 33538393350181) (lf 33538393350181)) (node (lf 12175328519692063621130) (lf 639585916293333000) (lf 12175328519692063621130) (lf 12175328519692063621130)) (node (lf 1144045712696983726) (lf 990879885126041632) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 5570256915) (lf 1008898684836642856) (lf 5570256915) (lf 5570256915)) (node (lf 1482931) (lf 846775145363636232) (lf 1482931) (lf 1482931)) (node (lf 15101255881) (lf 990866690986868744) (lf 15101255881) (lf 15101255881)) (node (lf 17114816747) (lf 107757508788260) (lf 17114816747) (lf 17114816747))) (node (node (lf 51129505521677) (lf 139654083887115) (lf 51129505521677) (lf 51129505521677)) (node (lf 855787295844221082) (lf 98417028399136) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 105785658228184424664186910) (lf 8707655913298387664908) (lf 105785658228184424664186910) (lf 105785658228184424664186910)) (node (lf 141304358904033) (lf 8191345257408394657840) (lf 141304358904033) (lf 141304358904033))) (node (node (lf 35736342749209) (lf 16107880534) (lf 35736342749209) (lf 35736342749209)) (node (lf 17114325151) (lf 846773490995847216) (lf 17114325151) (lf 17114325151)) (node (lf 8121016361) (lf 8191201123528620867598) (lf 8121016361) (lf 8121016361)) (lf 3359023))) (node (node (node (lf 10134610055) (lf 3375485) (lf 10134610055) (lf 10134610055)) (node (lf 129754989985965) (lf 1080987067548958766) (lf 129754989985965) (lf 129754989985965)) (node (lf 7449747535) (lf 693629114774667272) (lf 7449747535) (lf 7449747535)) (node (lf 2007219) (lf 8117360113933724549152) (lf 2007219) (lf 2007219))) (node (node (lf 954862087519273092) (lf 864790093830291508) (lf 954862087519273092) (lf 954862087519273092)) (node (lf 417815) (lf 12013633548) (lf 417815) (lf 417815)) (node (lf 1117015867253227672) (lf 639588115316588556) (lf 1117015867253227672) (lf 1117015867253227672)) (node (lf 141304224768221) (lf 1071986461069115428) (lf 141304224768221) (lf 141304224768221))) (node (node (lf 103914654638221) (lf 102265185058846) (lf 103914654638221) (lf 103914654638221)) (node (lf 68723839311925) (lf 1112511164489383968) (lf 68723839311925) (lf 68723839311925)) (node (lf 70925010329693) (lf 8707854071681992327180) (lf 70925010329693) (lf 70925010329693)) (node (lf 3318163) (lf 8707863109667572662340) (lf 3318163) (lf 3318163))) (node (node (lf 864779649745649816) (lf 8265006119719660945432) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 141300197744817) (lf 990895284127760444) (lf 141300197744817) (lf 141300197744817)) (node (lf 16846266603) (lf 720660605190799386) (lf 16846266603) (lf 16846266603)) (lf 3522875))) (node (node (node (lf 900812293645844612) (lf 12483387450) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 131403519221903) (lf 9372081002112122585152) (lf 131403519221903) (lf 131403519221903)) (node (lf 14698569875) (lf 9127100424) (lf 14698569875) (lf 14698569875)) (node (lf 16980582645) (lf 999887084515360800) (lf 16980582645) (lf 16980582645))) (node (node (lf 1253527) (lf 1008911878976176192) (lf 1253527) (lf 1253527)) (node (lf 2023615) (lf 98415820439566) (lf 2023615) (lf 2023615)) (node (lf 14698569883) (lf 9445426597056309575692) (lf 14698569883) (lf 14698569883)) (node (lf 9335178535360133824700) (lf 130854501072956) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 52228882915343) (lf 139649252048936) (lf 52228882915343) (lf 52228882915343)) (node (lf 106115557138589) (lf 12013142052) (lf 106115557138589) (lf 106115557138589)) (node (lf 17248821469) (lf 6493974567954688507918) (lf 17248821469) (lf 17248821469)) (node (lf 3260685) (lf 9445732885811436437596) (lf 3260685) (lf 3260685))) (node (node (lf 88255274414894044026257412) (lf 8412670146501176623132) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 565315) (lf 129754385449040) (lf 565315) (lf 565315)) (node (lf 130307900350637) (lf 107762474844186) (lf 130307900350637) (lf 130307900350637)) (lf 3244363))))) (node (node (node (node (node (lf 548869) (lf 3244369) (lf 548869) (lf 548869)) (node (lf 6912598055) (lf 1080990364875931676) (lf 6912598055) (lf 6912598055)) (node (lf 11953940559313576148996) (lf 140749501890640) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 132507057627309) (lf 7231916395095520575514) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 122891) (lf 15033524320) (lf 122891) (lf 122891)) (node (lf 1071953480082833550) (lf 9298185950421209350228) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 1531287650685304900) (lf 999873890375467016) (lf 1531287650685304900) (lf 1531287650685304900)) (node (lf 16980549845) (lf 8707854082677108604960) (lf 16980549845) (lf 16980549845))) (node (node (lf 12416393353) (lf 1144019867797536832) (lf 12416393353) (lf 12416393353)) (node (lf 1515577) (lf 1112485874513608718) (lf 1515577) (lf 1515577)) (node (lf 51133398294557) (lf 720652911562194956) (lf 51133398294557) (lf 51133398294557)) (node (lf 115457138711704186634616894) (lf 129755526299716) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 86441664369572064459407374) (lf 109962706092076) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 103915996946589) (lf 129754385448996) (lf 103915996946589) (lf 103915996946589)) (node (lf 15504023779) (lf 8781370833098833657870) (lf 15504023779) (lf 15504023779)) (lf 3244303))) (node (node (node (lf 1335435) (lf 3277151) (lf 1335435) (lf 1335435)) (node (lf 3288670217) (lf 9371720700947792756776) (lf 3288670217) (lf 3288670217)) (node (lf 44535120437257) (lf 6493884492663606050824) (lf 44535120437257) (lf 44535120437257)) (node (lf 13503584176538181550126) (lf 8191345245313766752282) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 9961448981879698046982) (lf 1134992877333479452) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 864788446912544936) (lf 806229004821676040) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 1540295949585891350) (lf 8191147077034557440008) (lf 1540295949585891350) (lf 1540295949585891350)) (node (lf 16712114361) (lf 17180917796) (lf 16712114361) (lf 16712114361))) (node (node (lf 8043618172539944263818) (lf 1144031962425442390) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 16711688377) (lf 846761396367941658) (lf 16711688377) (lf 16711688377)) (node (lf 9298167940976811344076) (lf 107761535320076) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 70927023841345) (lf 7231970450385677025328) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 122608365592719) (lf 16107651130) (lf 122608365592719) (lf 122608365592719)) (node (lf 8523341871) (lf 14765416540) (lf 8523341871) (lf 8523341871)) (node (lf 134156258156770) (lf 122055320911886) (lf 134156258156770) (lf 134156258156770)) (lf 3490079))) (node (node (node (lf 1105927) (lf 3359091) (lf 1105927) (lf 1105927)) (node (lf 59926672416781) (lf 7084387488397454164012) (lf 59926672416781) (lf 59926672416781)) (node (lf 1794187) (lf 8117206978352254140424) (lf 1794187) (lf 1794187)) (node (lf 140753663541484) (lf 96767761055776) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 10403111059) (lf 864785695783780396) (lf 10403111059) (lf 10403111059)) (node (lf 11363464596172608782372) (lf 990890333439754248) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 15101239497) (lf 8191345235418162102280) (lf 15101239497) (lf 15101239497)) (node (lf 9372081034554964132026) (lf 120952453726244) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 103914654638235) (lf 126454038577176) (lf 103914654638235) (lf 103914654638235)) (node (lf 35738222026805) (lf 792721498770374688) (lf 35738222026805) (lf 35738222026805)) (node (lf 140202833862871) (lf 882782498147827724) (lf 140202833862871) (lf 140202833862871)) (node (lf 141303419248833) (lf 8117450201319434911804) (lf 141303419248833) (lf 141303419248833))) (node (node (lf 53330676293657) (lf 16107995236) (lf 53330676293657) (lf 53330676293657)) (node (lf 35738222010401) (lf 999895880608145456) (lf 35738222010401) (lf 35738222010401)) (node (lf 1621351947657871400) (lf 8781532962685419290638) (lf 1621351947657871400) (lf 1621351947657871400)) (lf 3309873))) (node (node (node (lf 1122313) (lf 3359103) (lf 1122313) (lf 1122313)) (node (lf 1433647) (lf 8412616116499787612212) (lf 1433647) (lf 1433647)) (node (lf 53331750412361) (lf 720650709586149384) (lf 53331750412361) (lf 53331750412361)) (node (lf 1859795) (lf 8117414157129253093408) (lf 1859795) (lf 1859795))) (node (node (lf 10671562903) (lf 1035926879670681652) (lf 10671562903) (lf 10671562903)) (node (lf 93696104730989123072213014) (lf 98415686582284) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 6376104027) (lf 8117206980551277395980) (lf 6376104027) (lf 6376104027)) (node (lf 141304224719069) (lf 11811815472) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 14832607389) (lf 94569274638376) (lf 14832607389) (lf 14832607389)) (node (lf 95509714830349899919687724) (lf 1153009474127421472) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (node (lf 70925010313297) (lf 9445732841830971326476) (lf 70925010313297) (lf 70925010313297)) (node (lf 3547567) (lf 999920069864292432) (lf 3547567) (lf 3547567))) (node (node (lf 1008911880453062808) (lf 1080956280014962716) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 141300197728417) (lf 999906881429028932) (lf 141300197728417) (lf 141300197728417)) (node (lf 68726792478821) (lf 792718200034066458) (lf 68726792478821) (lf 68726792478821)) (lf 3408193)))) (node (node (node (node (lf 548871) (lf 3391829) (lf 548871) (lf 548871)) (node (lf 15503532199) (lf 9371720695450234617886) (lf 15503532199) (lf 15503532199)) (node (lf 954875284611965060) (lf 1062970470351863900) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 8855504637150434525356) (lf 7231970438291049119770) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 1269899) (lf 1966219) (lf 1269899) (lf 1269899)) (node (lf 1450033) (lf 1117024664016584800) (lf 1450033) (lf 1450033)) (node (lf 121510330785989) (lf 96766150443016) (lf 121510330785989) (lf 121510330785989)) (node (lf 16443416757) (lf 8781650066171335786528) (lf 16443416757) (lf 16443416757))) (node (node (lf 12416458905) (lf 1035937874786959432) (lf 12416458905) (lf 12416458905)) (node (lf 4362543145) (lf 990890333842407438) (lf 4362543145) (lf 4362543145)) (node (lf 68725987057693) (lf 9445453618654073847820) (lf 68725987057693) (lf 68725987057693)) (node (lf 141304358887615) (lf 14898937936) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 122606352326811) (lf 125356003328046) (lf 122606352326811) (lf 122606352326811)) (node (lf 9298023808194401697964) (lf 11811577904) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 15772442787) (lf 846754799298052110) (lf 15772442787) (lf 15772442787)) (lf 3391763))) (node (node (node (lf 872488965) (lf 3514795) (lf 872488965) (lf 872488965)) (node (lf 828759099802173576) (lf 1080969474959999016) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 13490495625) (lf 8117197971152999383048) (lf 13490495625) (lf 13490495625)) (node (lf 140203907735727) (lf 8781650062872800903194) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 96217938911367) (lf 963857191004717086) (lf 96217938911367) (lf 96217938911367)) (node (lf 1080969475564880040) (lf 98415417786376) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 14967038103) (lf 8117414143935113560072) (lf 14967038103) (lf 14967038103)) (node (lf 8523849851) (lf 999895880608120868) (lf 8523849851) (lf 8523849851))) (node (node (lf 18143888236557) (lf 131956428505155) (lf 18143888236557) (lf 18143888236557)) (node (lf 9150449853405299277976) (lf 990876586591281178) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 9298154428528259072156) (lf 129751768203276) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 70926889590881) (lf 8191237171017337569328) (lf 70926889590881) (lf 70926889590881))) (node (node (lf 8191210140627843104910) (lf 138551351017536) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 12953575583) (lf 16577708126) (lf 12953575583) (lf 12953575583)) (node (lf 134156258156740) (lf 7231916388498450808846) (lf 134156258156740) (lf 134156258156740)) (lf 3326241))) (node (node (node (lf 1543626759) (lf 3252619) (lf 1543626759) (lf 1543626759)) (node (lf 59927477723149) (lf 9298023798844391161900) (lf 59927477723149) (lf 59927477723149)) (node (lf 15906480325) (lf 9445372551661757775880) (lf 15906480325) (lf 15906480325)) (node (lf 140753663525040) (lf 120957017227296) (lf 140753663525040) (lf 140753663525040))) (node (node (lf 14295670937) (lf 1144008872681259052) (lf 14295670937) (lf 14295670937)) (node (lf 12685090997) (lf 1071931485487259656) (lf 12685090997) (lf 12685090997)) (node (lf 16711852185) (lf 8707863076682223829000) (lf 16711852185) (lf 16711852185)) (node (lf 70926889361469) (lf 140746078945316) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 14832345243) (lf 116558702215196) (lf 14832345243) (lf 14832345243)) (node (lf 33539064504365) (lf 1112496870838009888) (lf 33539064504365) (lf 33539064504365)) (node (lf 1144037465621479638) (lf 9445615748240659480588) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 9482770506746634698944) (lf 990899676335702084) (lf 9482770506746634698944) (lf 9482770506746634698944))) (node (node (lf 10625756967207516209176) (lf 16644964472) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 70922862469153) (lf 1062946277069520944) (lf 70922862469153) (lf 70922862469153)) (node (lf 7449976939) (lf 8781641049076476379150) (lf 7449976939) (lf 7449976939)) (lf 3359031))) (node (node (node (lf 9740205143286557491204) (lf 3277185) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 11142112670088899641358) (lf 8412616123096857378880) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 184724396580942) (lf 7231844327605877866504) (lf 184724396580942) (lf 184724396580942)) (node (lf 8121131093) (lf 882793493264105504) (lf 8121131093) (lf 8121131093))) (node (node (lf 7895918115861830975622) (lf 864793392365174842) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1515671) (lf 999897532962947084) (lf 1515671) (lf 1515671)) (node (lf 14967087323) (lf 9445372553860781031436) (lf 14967087323) (lf 14967087323)) (node (lf 141304224522429) (lf 130853695766576) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 18144022454287) (lf 117659019165736) (lf 18144022454287) (lf 18144022454287)) (node (lf 106115557187765) (lf 98418102239268) (lf 106115557187765) (lf 106115557187765)) (node (lf 12987084341976450695200) (lf 6936669404126758780942) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3178761) (lf 1062971565098647632) (lf 3178761) (lf 3178761))) (node (node (lf 55528088969251) (lf 7084324429206577840156) (lf 55528088969251) (lf 55528088969251)) (node (lf 141300197630113) (lf 1112519962998456388) (lf 141300197630113) (lf 141300197630113)) (node (lf 1639378441399517284) (lf 990876586591158298) (lf 1639378441399517284) (lf 1639378441399517284)) (lf 3195205)))) (node (node (node (node (lf 1106053) (lf 3490135) (lf 1106053) (lf 1106053)) (node (lf 8486285992611741450374) (lf 9371954882630858309662) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 15503909065) (lf 1071978769118249054) (lf 15503909065) (lf 15503909065)) (node (lf 1957999) (lf 8191237158922709663770) (lf 1957999) (lf 1957999))) (node (node (lf 1206988891270258698) (lf 17046790270) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 1369121227842879528) (lf 1135043461646352504) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 1810645) (lf 120955406614536) (lf 1810645) (lf 1810645)) (node (lf 974935) (lf 11811553316) (lf 974935) (lf 974935))) (node (node (lf 85232590831888008332066826) (lf 1144024265844047944) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 8120639529) (lf 1071955127135223822) (lf 8120639529) (lf 8120639529)) (node (lf 12839492374438441861148) (lf 882782497342259212) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 9445881521099734106334) (lf 122060555403356) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 122606352326799) (lf 102266661453876) (lf 122606352326799) (lf 122606352326799)) (node (lf 9298023808193998979228) (lf 12617932860) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 7315693637) (lf 1062927584633061390) (lf 7315693637) (lf 7315693637)) (lf 3490073))) (node (node (node (lf 4630618117) (lf 3195245) (lf 4630618117) (lf 4630618117)) (node (lf 828759099802173576) (lf 1080987067146305576) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 876623) (lf 9445363544462503018504) (lf 876623) (lf 876623)) (node (lf 1080995317913796782) (lf 846764694902702112) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 783713206178758790) (lf 837761898996252712) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 483379) (lf 792708304630841352) (lf 483379) (lf 483379)) (node (lf 14430150857) (lf 8191237149027105013768) (lf 14430150857) (lf 14430150857)) (node (lf 16980599019) (lf 990895278289027108) (lf 16980599019) (lf 16980599019))) (node (node (lf 51129237069837) (lf 1144039659006836836) (lf 51129237069837) (lf 51129237069837)) (node (lf 105016045559963) (lf 1062947928685772826) (lf 105016045559963) (lf 105016045559963)) (node (lf 69825364418591) (lf 792710505600253964) (lf 69825364418591) (lf 69825364418591)) (node (lf 14167680482238421467232) (lf 999895880608383024) (lf 14167680482238421467232) (lf 14167680482238421467232))) (node (node (lf 18144022470681) (lf 123159530176596) (lf 18144022470681) (lf 18144022470681)) (node (lf 17114325179) (lf 15973376110) (lf 17114325179) (lf 17114325179)) (node (lf 1108016365720846502) (lf 8781442890692871716878) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3309861))) (node (node (node (lf 10134560903) (lf 3506553) (lf 10134560903) (lf 10134560903)) (node (lf 130304007577741) (lf 9298059827641410191404) (lf 130304007577741) (lf 130304007577741)) (node (lf 15906480269) (lf 6493947543058389352456) (lf 15906480269) (lf 15906480269)) (node (lf 2056437) (lf 140748226822176) (lf 2056437) (lf 2056437))) (node (node (lf 954862087519273106) (lf 1035923581135798318) (lf 954862087519273106) (lf 954862087519273106)) (node (lf 466995) (lf 806229005090111500) (lf 466995) (lf 466995)) (node (lf 16711753881) (lf 9445795890026731372552) (lf 16711753881) (lf 16711753881)) (node (lf 114852675792889672658419772) (lf 1062971565098647588) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 10805813389) (lf 92369580261406) (lf 10805813389) (lf 10805813389)) (node (lf 68723570860077) (lf 990879885126164512) (lf 68723570860077) (lf 68723570860077)) (node (lf 1144036915530088606) (lf 1071933684510752780) (lf 1144036915530088606) (lf 1144036915530088606)) (node (lf 3195139) (lf 8191345268403510935620) (lf 3195139) (lf 3195139))) (node (node (lf 123708011454623) (lf 139654889193596) (lf 123708011454623) (lf 123708011454623)) (node (lf 106115691421873) (lf 1153018270220443696) (lf 106115691421873) (lf 106115691421873)) (node (lf 8255299691) (lf 9445732842930482954254) (lf 8255299691) (lf 8255299691)) (lf 3359035))) (node (node (node (lf 110512261111941) (lf 11275427880) (lf 110512261111941) (lf 110512261111941)) (node (lf 131403519221927) (lf 1117024661869101120) (lf 131403519221927) (lf 131403519221927)) (node (lf 14430150867) (lf 8707583853505326350344) (lf 14430150867) (lf 14430150867)) (node (lf 8389566517) (lf 8781532972581023940640) (lf 8389566517) (lf 8389566517))) (node (node (lf 10330428900450345598984) (lf 900825487919087680) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 1466519) (lf 1153019920293822476) (lf 1466519) (lf 1466519)) (node (lf 14967070931) (lf 693631313797922828) (lf 14967070931) (lf 14967070931)) (node (lf 9445872513900345131196) (lf 120958896275516) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 52229017165839) (lf 16107503656) (lf 52229017165839) (lf 52229017165839)) (node (lf 139100906021045) (lf 103366105989156) (lf 139100906021045) (lf 139100906021045)) (node (lf 17248821471) (lf 8781343811501069385742) (lf 17248821471) (lf 17248821471)) (node (lf 3178765) (lf 1153052355081388112) (lf 3178765) (lf 3178765))) (node (node (lf 88253503491431971867082756) (lf 7084387479601361141788) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 9445602264933595480224) (lf 120958292295760) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 1639378441399468076) (lf 1153006175592415258) (lf 1639378441399468076) (lf 1639378441399468076)) (lf 3342661)))) (node (node (node (node (lf 1138823) (lf 3293533) (lf 1138823) (lf 1138823)) (node (lf 26940786647049) (lf 7084324435803647606824) (lf 26940786647049) (lf 26940786647049)) (node (lf 126458200129670) (lf 5682227753418909384712) (lf 126458200129670) (lf 126458200129670)) (node (lf 69826438291503) (lf 999883785980477466) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 918828891447050372) (lf 963853892469833752) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 132503030849709) (lf 806221308240166920) (lf 132503030849709) (lf 132503030849709)) (node (lf 14832804037) (lf 140746616209416) (lf 14832804037) (lf 14832804037)) (node (lf 2023639) (lf 14764703780) (lf 2023639) (lf 2023639))) (node (node (lf 102815008792731) (lf 1026938372113596502) (lf 102815008792731) (lf 102815008792731)) (node (lf 12416622745) (lf 98416625745946) (lf 12416622745) (lf 12416622745)) (node (lf 139103053766813) (lf 1062926485121433612) (lf 139103053766813) (lf 139103053766813)) (node (lf 9408965512754617893054) (lf 129757271130206) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 105014032031887) (lf 16107601972) (lf 105014032031887) (lf 105014032031887)) (node (lf 8523358271) (lf 1466448) (lf 8523358271) (lf 8523358271)) (node (lf 59930162274341) (lf 103363622961166) (lf 59930162274341) (lf 59930162274341)) (lf 3326235))) (node (node (node (lf 13221568645) (lf 3260783) (lf 13221568645) (lf 13221568645)) (node (lf 26941055082509) (lf 1080959579623637036) (lf 26941055082509) (lf 26941055082509)) (node (lf 1794253) (lf 78074452492296) (lf 1794253) (lf 1794253)) (node (lf 141303419363565) (lf 999887084515000352) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 10109185075051814371347) (lf 1026913083346157608) (lf 10109185075051814371347) (lf 10109185075051814371347)) (node (lf 1532083) (lf 882803942382665736) (lf 1532083) (lf 1532083)) (node (lf 16711950551) (lf 999873890375827464) (lf 16711950551) (lf 16711950551)) (node (lf 17114816731) (lf 990899676335603748) (lf 17114816731) (lf 17114816731))) (node (node (lf 51131384602653) (lf 139654083993726) (lf 51131384602653) (lf 51131384602653)) (node (lf 1126004373065261234) (lf 87968916471840) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 105785658228184424664121374) (lf 8781442889593360089100) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 141304358772929) (lf 8707854091473201627184) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 53328528793625) (lf 125359358771296) (lf 53328528793625) (lf 53328528793625)) (node (lf 1581121) (lf 96762392371248) (lf 1581121) (lf 1581121)) (node (lf 6912811049) (lf 8781496933888400261134) (lf 6912811049) (lf 6912811049)) (lf 3440943))) (node (node (node (lf 11208351879) (lf 3391869) (lf 11208351879) (lf 11208351879)) (node (lf 129754184654988) (lf 1135039059170656302) (lf 129754184654988) (lf 129754184654988)) (node (lf 5436465167) (lf 8117261021547782684680) (lf 5436465167) (lf 5436465167)) (node (lf 2056439) (lf 8191147090228696973344) (lf 2056439) (lf 2056439))) (node (node (lf 2080579607) (lf 900818890849321012) (lf 2080579607) (lf 2080579607)) (node (lf 516119) (lf 16577036300) (lf 516119) (lf 516119)) (node (lf 1117010369560772760) (lf 78074720927756) (lf 1117010369560772760) (lf 1117010369560772760)) (node (lf 141304224768189) (lf 1153051255569743908) (lf 141304224768189) (lf 141304224768189))) (node (node (lf 121506840682637) (lf 109961766567966) (lf 121506840682637) (lf 121506840682637)) (node (lf 35738221912093) (lf 1062937480237834272) (lf 35738221912093) (lf 35738221912093)) (node (lf 53332690051105) (lf 8781641047976964751372) (lf 53332690051105) (lf 53332690051105)) (node (lf 3326211) (lf 8781650085962545086532) (lf 3326211) (lf 3326211))) (node (node (lf 1008894837821505688) (lf 1080987066072563736) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 141300197744801) (lf 999902477677985843) (lf 141300197744801) (lf 141300197744801)) (node (lf 16040943843) (lf 87971265249306) (lf 16040943843) (lf 16040943843)) (lf 3277117))) (node (node (node (lf 7379454317793297612932) (lf 12886040640) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 131403384938639) (lf 1080987069293789256) (lf 131403384938639) (lf 131403384938639)) (node (lf 981902380739747986) (lf 846751500763168776) (lf 981902380739747986) (lf 981902380739747986)) (node (lf 16712114405) (lf 1062937480238071840) (lf 16712114405) (lf 16712114405))) (node (node (lf 10805780631) (lf 1026926277485690944) (lf 10805780631) (lf 10805780631)) (node (lf 1368215) (lf 135799215783950) (lf 1368215) (lf 1368215)) (node (lf 16846119067) (lf 720652908609404940) (lf 16846119067) (lf 16846119067)) (node (lf 9445872510601273245884) (lf 140750105870396) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 52228882882575) (lf 95669054717996) (lf 52228882882575) (lf 52228882882575)) (node (lf 139101174472885) (lf 16576544804) (lf 139101174472885) (lf 139101174472885)) (node (lf 15101304993) (lf 6936696425724523053070) (lf 15101304993) (lf 15101304993)) (node (lf 3293453) (lf 9445804943405474496604) (lf 3293453) (lf 3293453))) (node (node (lf 88255274414894044227608580) (lf 8412724189696705167388) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 1613893) (lf 135805524607056) (lf 1613893) (lf 1613893)) (node (lf 139104396091621) (lf 10335420442) (lf 139104396091621) (lf 139104396091621)) (lf 3293515))))))
set_option maxRecDepth 524288 in
private def p32539 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x6435a86f90d0e1a2406c489d8d0a1be2449c0f70d42111c22180250032125c294852709ba059c0ad80d90d12224c44e831b07ea0ec4450c8870e52225a44ec23b11ca228439a89031172227448386b506121bdc45685ff037e3f7471948a191ca22f445088fd12661ad4184892d0dee22c42ff81bd125207cc71948938886111c293868911da239444988c912661ad446f892c91db0fdc18d83f50762221c475c729127e0a94467489381161cd444988c70de2098a42bcfe110ad23a62e0888891cb1ca439588fc91c718bc14348e1811624fc47188ce9127238444948e38c0a0982470c7290e6a241c46389030d6a237e30286f687130dfc1c488c70e6a2322462c8bd0e5e231246ec8e30e5e23aa428c89f10a1235644989310e6223f2449c72f0e6a24123e5c5bd0b82224c39789290f9624aa449c9350f9624e23e7c3bd035106be24b80da835706ac17d81ae8f97161c2d547958d363fb23c9c1c90e5b1de433ec85b0f5519b634285ff0b4a198c37a4309877a0c2226bc8550f290c26047808d01da3f7a165c31b0d1e0af416540f781ee224a165c37f05a903de00f80f709460b2c265841a85970cb418480f709461a6443b8447011e023416588e309ae19fc35582eb05de0c9c46e87cf0e5a23a447685ff0d6a1bd437b871b11be3f9226bc32d11c6128c012844708fe1a64224802711ca135c35582e905d60c9c46e87cf0e5a23a447686b50cd61c64315859089af1a6432b867d0f9e23ac39288e911da0ec438c862b0b76239a165c4a3003e0b2a196c6990d060c84355430981ee128c00f82cb10ee03dc34c832d0d5619b433f867d0d020b1400c87930612195c251802509ae24d4392893707621c6c07280d889af128c34c85c30f96135c48a8725122e0ec47f547cb858a23423c9c019058a009449485c311aa242a184c309056a1a5c47088f7125224c40fa835d05921f2c3b087930b86242c26b8fd901c203cc07a83c309a923de47083090e6624d40fa88f71fb2135c2e1891491ef0ad407081c7059a236c07948f190c21e4a470c443088e149c00c8415058a009447c88fd11fe24140fa850b1d7e100447b88d589ae0362196c2c5004a006419688d509960362423c76b108e1952408c8110f21237e223844302c214a246dc89f0f25235607b84a3003e106a44fc8610f95226e360871a89ab0c2415a8225043a3e6c16640f7803e03dc16fc4bf0597134420d40f78d32135435580f705be0b74190832d064e0c1c175887711aa132c260891911c223ec44f891d0cf623c4399872d038e0d1c4928923124e0b2c35a87cb0e321d8431787e71135235634c84d50d560c9c175887711aa12e447d891d12121ccc39689251246249c35a87190c5616fc49048d58d323fc435548d1804a006406c47cf91d61ccc46e44d58d060064340802509aa131406c4763804e007c38c871b0c5e18ac2578fe289ab19fc33e86570d3221dc48f892509aa2474399872511f6248c49383b10b761c64315892089ab1a043418019004a135406c40f78d3221dc1758307064e0cb43e78ff1099612e4264890911f6227c478891d00d60e6c1a387330e5a071c4918925124e03dc35a87950e321d8c31787e91137235414983d08f9f0c841968327060e0bac1748699011e226c46e88e1098212fc46f88e300d61ccc39681c711d223ac47680f70d6a1e441a187190ed6236c317862b0f9e0adc1cd88d111ce080434a82e69fe3009400c8321065a0362478c2eb05d2023c47883430d821aec493872712493e6607982e71f321e427f7c67d0d553fb61d886b51fd7039438d4fe9870a05aa7f3c02500320352072c447011e0234013801f0032154407281d503513f960d4855081df03bc1824fe3842e0c127f0c7650f2d3f7e2a681b29fbb23fc0f988c69fb70af416a4fd991422294399889c80ff042403f4fd79d2e3bb41268d229fab093c7714333856e0cca408c86910210a2635a8718850f0a1c17c8288953315fc082815b03cd1f9627a81248dff1bfc32b86fa8cb3198c2d3433d857e0cf22d7c2e71f321f922d4c69d042216342db43fb8b5219642d743f787f60bac1fb4a9785d60be411a4a7794ee2a5c3938a988e7f1cfc1d8871a86530ca411b4fd382ae3f46045804101390fae1f583dd06093f3e256841a90673eec2cb85c78fea171c3aec75d106520e641c87f1909e1fc27e6c2f907e53f2e22a804102ca02727c4c0431f113f263df88550fa508e6045804308a2027a119c23305da08e2072c0e701ca15447e3c4470055243e04680b29197084c2c385b6917722ec2de890e9167232c2de88b29f8b00d411f8fc3812a3f0614b8fbf8ef2216c3e24fbd811a02c4059807d00f603b41dc83291f153eee1fe85970066101a3adc0950ef61d6c3f884069f73165c2f84fb78efa3ed6420881c9f670ff42cf8039080d3ec6018822500e13ebe2ec844a9f5b04040694fab8fea1ede41487b69f5313dc3354fa784d202aa7d2c4fb08953e3e01a8f8f012b021404a40ab810e02aa7d1c039044216740fc4fa180fa01ec7cfc32904613e7632a881310c221227cdc2e70f923e6643487ce9f2f1ddc7cac8590f053e4e42c87989f2320ec414877e9f1f07e43bd87b5909e1ed27c6c5990be1129623984a49f171a7410783049f1311442084f87841e16da7c2c0630841) (ReplayFast.packedGroup 6 0x1b1a452c90f0c5a26d2451c02f044e3f0a450c45b1e09225622d844f1e0a2254229844f08b6117c2ac843f1132226c7ad8dc10ada223c738489b88be156421f85670ad237244478e7891333d842b38f56912f20a43e34895895a114c227845d08be156421f85510a9e1c34449cf591b8e15a40cb8e76911f12b4445c1970aa1148601b8520910b009400d84570145220e022844d093e103a440c191032a0c1243fc56908e121f6414883a90f711440514879888a1542439c69b076e226a38dc69b0e350b5615f837505a9219e061802a90a700fc2198412902f1d2c264874e8f071e0c42c876e900304140f347ef9a0604dc72e41b385de0bac0d947e98aea14b23ecc80108791f5e33688048f9b00dc3e5c09508d61e5e3c087e310191e562bf852c8ee7213c3b94767905e1e5c0794765895a153a3b1c7850ec3216c41b473f827a382a19ac2b706691cd617782eb03511cbe43488668df713b40be811685f70bec1fc46ab83b60fda350c4a5012919b642d87ee8c5f20e420345ff9f261dda290c5210125151e24b85288a431014252c7810fc61fda224c82310b2200a223c10900f50e6e43487d68717082c14182eb04610e261dc8282870b04dc628437d898e0dee25a841a864b038c3974317821a01ea184c6991fdd085e24d840e83e3122433541d58d320cac7f740ff877618da07bc2f905d608da077c69906561aaa067c6990d55033607b82170e6a1ca406780cd03e203bc07f830911420c941d881d5070a0fd2184c8c3127e1bec261879483ab0c9422384430d361e541d886b509760c2438c83f906f614a432086f481ff075407f4217819a07c407b88bd125a16f42e0892b1252161c34285ff0b4d075648186b5062d03fe472866c819f041407740cd83e203bc07b88d5118a23b447c83250762033406780ff03aa0dec3e540ff81de03dc0f880cd01fa235447688f907620df434d8325088e023c04683f507f206a41528395057a0c1410b871d01cb12b42a840cf87621a6c19280cf01fe0e24072871b0e3a199410b83048713110c00c84bb0986103a067c3b106fa0c94221801907ea0fe41528395019e0766216840e819b03dc0f888d511f20ec434d80ef064a23b44628443011e023400c81d907f2033407e81a906f61f2c20a840f0986039438d871d0cc619042d3437b8d36111c32b865d0e361d8c2a842cb8ece1f320f8c0ef09a607c407b42078d361ad438b41f190ee171444040ef81de225c07b81f10e4622520f8c20703e20b2c240837b03b63f9a1bdc48107110b2e10381f106f60b2c1c4cfe70a460e22165c37b040e07c429082cb0713023c0458fe88597009400c82ca86f707c4103801903b6009444182cb8596034a103c0ef01ee21fc395889681df03dc0f8837b111e1ad434d80ef0af21c6c38b82f30c5615fc1038685071223042dc88be87131a144744207840e11242238027004a1bd42ff85910cd611fc25e888110ee170c4444207898e220443b85bf111503be012801901de148c29080d481df081c1c580ef07110e2e38a858487130eec32686470c0a0a9a103c0ef07161ad434d869106fa1c6438d862b0c5e14cc2a3876106320e2410384a5056a0adc46f88ef11a622ac3448293037a1bd43208b46840f22e445b88b51152230415b839b037a081c7cc40ef87161ad443b869b0e7e151c47183b106fa14cc38c862b0ec20e2418c84a505660ad4077831b11bd129634885bd11ae23cc490820107420b9c3ea8765102e12942e2891b098e22ea1bdc37b0d411d8644c85bd11451cbe23984a68d4303dc44a873110fd0dee1bd8879111e1a84471887a8d4307c407b86a110e51bee2e289108d430ec41be83190d2221dc44a887d04020adc1ab86b107420ccc3ec87610fa20b9c2e280e1110212f4442438b811e02342a481aa81df1a6c012801f0e321c6c3b182170a9203ba1bec08f057e1b041a1437b86fa0064012837b0702034a1c4c0e101be22ba1bec88f01160a9412d41f1910e07c407b872906fa0e2447588f7119e0e0c470438981ee1cbc44a837d03e2224c1c488cd070622b21c4c37d07621a6c35a871903e2224c07b86a10c560e2426e86870df20e0c459438986fa1ad40f888930712234434386f9070621e21c4c3b10d360af418d876286fb03dc39a872903e2224c012801911aa231c48189070c0a1ad437d838b0712034a0f8c0f703e223941be866d920e1cd4499437d81ee07c446a88930d420df445e892d0b8a170447d890b12521374205866c8ed71fa442a885286fb03dc46a86b50e6a240c18bc8b90d3616f42e0890111fe18ac2c385b705f21c620f8c89301ee22c446488f911fa1cbc0f8837d114a229a0f8c8ed11f2238c46c83b10d36231418b88b1068a237447382b50ce207c445382c90b7a0dcc3e4893911ea1dac31583a10fae1c64356833291fb03dc46488c50d4217142e088fb121624a426e868b08161f2a47dc5c50b7a242c20b892a91f323dc4998723126123de39787291281229647688c5011e022c443872f114a070c47188d911ee0f8c7278ddf026e3402471c08d0546238a47bc08f01160a447748df9026e348a10bc027003e18ac317821691db24b4397893a91cf04b400c802501a5237e2de88e69193006401280f7112622c41c2837f01a522c6443872f0e52225c44a88ad804a)) (q (ReplayFast.packedGroup 6 0x23de22688f691b3023446c4f5b84ea0c12421c82910853d6624984149c4f1c0c312488b89de15d44454de384fa18da6e8c5990bed36f601f844d0926356e219840e8eb700dc126859f0eb5016604387710f0a01bc05480f102da077a02bc05700b20c12468c08b08aa2342628c40717e720e42f84775811611540af803b0139020e3f187748103020400b8082969b1b4c28b4a578aee1d42059c08d00be09fc0594a5583360c124a0c4f10cd522a6454866a9237250409d891a9283341c09a8de28f37216c3cd481b903604e409f8de2903739ec0988e1c8cfb19f440d4937811a13ec0d08936927f089c039493b8ee21de642d87789273091c77d481d903a21043f94937824a00840584935926a356c09c8cf8926b04d40a08e2691b3062c46c49338d7e1c6a498c6d30be524b60178227012a3efc14e4215805e0852495c055125300f403c49278e1e0a0431c492591fa14b2491c153035124862b58516923f1b343698dd0923b11dc33545478ae2151a424c8490ca920be020814b0186036a3d3c82f0f4d246e0988cf684e70b9c7e48272923300dc2cb875a922f145448ac8f3100920de41b885b100901d6240852e80e701d400080728c5f3ee42cb862e92231df43d681ce8f331e6442c87ec902b215440a433f857e0cfa3e3c8290f8e237a474c70d11d11fa627787e89217015401d807c8f5f1f8c3d749098896241e2f085df0cd523be21588ee816b023405a49058792072a478c03f08661042407c8f1101d240e047844a920303c406a48ff8e1a18e228fc51f089523f635d833e91f7157428b48f9877e0a62130c26113151f7e42087de8f031f8c3c048f7892614a247ac055121d1eb642087ac89af135c3df48f390b6206a477c22700e123b604688d3002e02c2475cfb50a2d23a62bb855291cf13bc38685730aa5239634386f691ab022c46a48e3827e145a470c42b08e1237e113829c91bb023c46cc0c30fc9235e04688d580aa02c2469c455011a23460af809c919f00bc04a48c788e2231614e88b3912e202a44dc4371075226634f869b0aad225634f869b0a9d223e17a86690b6d171e019859d044a119e2e38406842b024c3bb877910b2216c3cc8771022e002c0384193842a064c44c846708ba117c2ac843f111e2314459488f842a064c21cc061119108560c9844d1132085444a845b08ce117422f8dcd1ef60184216888f0c9e26d20c9c899112a116c22e845f087215b40c98f04911f110c13e80b283271564447819300c23682447c43f095a154444781971ce21154682488f9b82115467241938ab2024422c889b087e12b42a8854f0842064c0cb81990d3622cc58587130b6616d4182810f1152223c33548a9892a1a9c26e489b887e360473b8b4f169a12b42a8854f084206940d387130b6616d4182889b0cd61254353810b09b9226e21f888f8912031423f44399132085422d845d08be10e421a8559087e3d6c6e48bf117e63d947b0845500c2353c4478e79095a3f3c2a8854f084210c40b681a5034e068438985b30b6a32ec1828e1b005e04bc0498777092e042c42c84dd0f321a9c08b866b017211fa44cc21508b6119c22e845f0a06159c2b488a911362262454c559118e01844548e91119310b47e748a980c215644478f83085a22a2447c43f111d231e21f8ddb1bae2316256842d0a9e106431589b49127110c058479d805e01c2194c8410f39085610a832908ba156421f8893089a11546a688c38e1a1d92449c329095a0ca422e845f0ab210fc2a8854f0e1a224c2288ced118310b445dc0610835224e22e845f11250856194889508ce117422f8439086a156410a88ba8dbf1b7c374866a917f0a0c31e48bd84423f1245dc43f095a15442a7816d0e1a22cc030819703423f3c218842d197239dc70c802f025e024c3bb877910b2216c3cc8771022e002c03882251d8522ce6e3844d1b9d0856048845d08be156421f85030ad21164256842d0a9e106420d869b0e1a1c4410a806100c6361c58b8305021e22b635484e09143084c142483b8e120252194c89508b6119c22e845f087210dc21a88a108a2113445683290042005c023842d00b601846248dd31b9a33a401788b3107604b445cc105116f126c06a483b81261dfc3c088290fc620ec41085ef0a3222d62c98481082522ce2288ce9005e11346e6850f01261de442d877100e208946ca48af8da622ba458c1050936030c02280d4915f093c0a085f31f22025a194c49b0651229e43e881e87bf0f7c1f68304914b110c3a0c2c3058200aa384cf910be50ce610f81f6865310b420d869f083a156422183291baa0ce410980b28673305c2ac84430e12138c35483388e13305c221810f067322040584329885a106c25884ab0d3e107422684510b6616d419488a516210ca622084430e120ca435486a5114e0c143358dd31b9a33a41ef83390c721d3c13d86df1b6609841238a54867333a46e98441087e190c3a08db30d8e091c19c8dbd04c21b4c52b432989c6043c086830507be1d44321862d065222bc6248db3044e25b2457c881016d1c26384870f0cd60c14352810f09c522b622d846708ba117c45785691d1e22b46c148a78882110c35483050e1e0a0405b88a70c7122be2268f7b1b9a22b621688ab80c222a6452841c914f110421f87410d521a94182866b076a) (ReplayFast.packedGroup 6 0x437e25685b7084142ce85987e4a1bb1f5440c50db8a5a14a434386b70cd51b0627784ad0ae21084318854e876f1b041db8718a1b305b442f50d7876a04a286ac1a111a9434e12b809ea1a313fc27e90cf8b42168c335478b90861e2a866c16f10bd163624981d8842308442c681eca197167c84550c580aa3d6c11590c4a19315c429350c78b263e3a862c1071255422e2e785f082230444845509f89de114c2b88529092a122484f50c38d0a169a860c4610f1d3d6e0588f5b121d42fe82d8098a17b09fc14083048923124482c50bb834a069c1824f5b87723d6a809c55f202542e6133890ea16f053c85ac0c3025142ce0cf90b1889604a4361833ea15f1dc43bc8870a15b05b405b50ab8ef61fc47c350a9844a01ca853c17109da045a852c4b10609428e14080b4a143017402f830494ab067c52a509fa0b2112a84ec44f2015426e0228217889e085a84cc4e902de0ca408b5097820e015a84ac9071f49424e08580fd060942460b680a8a11f1eb43c4484f8212213a03fc03d00fd42360a7884ea11703ec182508980ca0c12843c46302ee02a2842c0c3210300f424b9080a10700f4840c10901a941fe254847ea0fb02a47cb80928943114c37884a10a5d41ee2ec8fa5811e3e9283cc52f025241de1da87e2a0eb01240375073806e165c838d05b012541be01d809ca0db115c12b80a0a0d708fc04a506988c605f4056468f81a61a3c06a5067832e235a832c0b31102235a831c5810a59418601b823f20bf167482ec09520b7129420350598bba176c335505781a603543478fdaa0ab063c09240dd81ba07da829c7d110494146227844aa09f12042bf8528a09b10a42fd48b7808a22da825c4cf03cd40de231903681bb0b1406bc0dd0036035a824c23f043e411e467893b0f3941160068f8ea0870fa47cdc10f03cd17ee0178225201a3e6c3ce440b889e16842d1840b128214bc2fd844aa08313f4335503f88a6182c81ec6f11282112a7f0c18b1fc140ee1d987e2a07340e404948b9808a22e281cc77b0ee601ba81bc17d015140d6208840f089616842d1847909f219aa819c32b0461401601f9004a06310cc03d502f8dca19aa816c45320571bac30550298b3a101a813c03f021a4012812c25704711ad63a987510d6a1c7a811c3b70d821c7a810c5870b6d407e058805d060940762ec86410c1d3f9e2328fe6a037164c3075019821a01e280bc48b093219aa80ac4e90235404e2738514a0231e04049500f8eee024a806c59d0852101a0f9c1f3080d402e01f849b1ab5402634386f8a00f010406d5005885e016c03d5003885a3e22800c70d0a9d3ffe07480eb00553ff67ca80a886530ca43c480a89ff71f8c3ca4ff98d16169a7fbc05b00553fd636585f29fe712b420c4ff181aa1a347f7c31f1fb53fb62c181e29fd71144021809c9fd30fbc0f14fe780923e9a7f2c137012d3f8e1f781dc9fc3050c46c4fdf84f20cfa436c4e902311f763ee886c9fbb011420a4fd98be610ec28b4fbd8286213a7acc67f0b0e169a494c70d0e9d249601f805b085e01f248ccf9309d2246408b486b8eda21aa48cc0130f1d23f62d887010c412366061812490e300bc049486f820224a2434c44d008a3d62430c27d121d217e02480a890b7091c46740f981f2040c182485984fa02d242ac0490155213e06180d4909b025400080aa90971b041db833e909305f43518845801602a2312c5cf04d21892115c22b045a0c12420c06101611f4e02487771f2a02aa0f4c1e90fa520ce15f892488cf0ff4233482980aa3ef2290c0850a41171e21485c690470ff448c475b885220ca37dc3fd0eb50c9634b83248d47022437d440587fa1012204c3fd0811100e1fe8402880f0ff420346918d221a8a253c697094d1c1e34987068e0b1a4c382411d8112047208ac0890229046e044811a8233022408c41178112045a056c08701590b1e15a82c685930ad416442cd856a0b32053c087014d02a604380a8812702140494097810a025a04cc08501311fae0a188d88fc70afc47e47dd8fd61f7232ac8550ca91db642a876c8eaf21543ab475f8fc61d7a3cfc7e30f3d1e363f1878c8fa3216c3e8401590b600523d9c85b0f6507a642281e88fff218442440bf90c202fa3fec86110bd014e43480528f7b21a43de47a190d21e823fdc82910e11f8641487e08ff321044374759909e1d623c7c8590f1d1d5642c87548fab21644114655909619523e9c84d0ca910f63fe843c8fa31fec21e47b18ffe10f23c7c7f908790b9e3ea82e68edb1f4c17347698fa20b9a0f4c7b103d102fe3c780be80a71da402947578eda014a00ac75700291d7e3af80148eb31d6400a47558eaa0052628c3fd0852165c0198c509f97051404e843f024921ee045887a85131a6c14447e5811e1f92465c69d1195049e04781268247023c0914129811e04a2095c08f02553e1e2148fba816f023405b47178d361c5a1a1c2bf06850d0615f83408e3f1a6c38f47198d361c62092c08f0249028604580a08147022c051409b8116026a38ec69b0e39223e34e8f868b6f1a742db41ed858207b2058c08d0161027e045809e813b022c04e46618cc2223a066c72101993f260458fca9f871204294483f8c4a14fc41f88279082209a7dfc05b020200f4218807a9f3719b43b8494189e625027b2c42d1105))) (q (q (ReplayFast.packedGroup 6 0x128c05b842104ce16c431341d383a62102923c197095a02dc210855504ce16c43808626a48b156c921c45b08dd064e236819308e1490622e845b1ebd456e21f915aa47f1b4c2e78708a47b0e0c37f417582ea217a91dc061247316cc20e523788ba11ba8e8c42523a2478291ac45704b20282919c3c9053948c62748133022d48be01d84511ab548b609f855f09ce2d32915c8370be148a601984270809489e01b8404a1e3139c3ea8f950abe421c0bb804721e117ee21480490bf5489622984450bf214ba911c6c90bdd488612380949f8704b47e1489b848e226a90fcf870b2e1fd443e85eea43b04f4808c5172022208290dc197108146ae420890f095a46ac21052198bfe024a90bc0611f9d4856376860ca36746cc04b521389de448622991208d230c2c079430d861a1a42908c02f228d42260319088a41f1144207476b82a61daa906c8490eed47c6213804908be1ddc3bd8f950ee602ac054807123e2037c1d2820124170c547cc5209826a2122903c0430829451e024845f228e01ba902d13308dd480e3d6880908d548061d781ad05de0fd2139c04d04e547fe024845f10be1e0c8f851fd825e434a8fdc42708d547e62268414a3ef1dec3f8900d807240328fac45f08d5371600681f694c705f442f4a4784920262521c45502be02824f7c54913db0ef438e49eb93d636442cb8d9693d716742cc8dc486c311540b480a286ab0d7c1b0835514c50d464f6834b13d60d1c4f7434b93da0d2c1a88a42948b093c5224a418092450403841af857a0b0c0d749ed93da29041ad8a46949f3f546914a499e5234f2522c2491d450d761ae8a4f148a0d1c524435d86ba291c1a98a4286bb0d341ae8a40a3e7089c1128b72a3e3109c019806ea3df00dc04a51ed88be02aa8f5c42508562afa803c2bd0586401a8f4c16123cf1bbc29551e5900611b2424cf931f2a118c42451e38ef2201423651e18b2e477e21284069f5718fc8b741ff9f5607fa8eec42520e300dc83851db8b6610822e3c3fd0b8d3ca68ed8f2904923ac28edc243047e3ae28ecc23d1a3d03a6074802a814f0124053482d8e5e20b28ebc45f015947568308d6c9f0b16cc7c251d388be11b28e8c7d708d9473e1138221191147361238241048a3452503c445087e18fc30545bd8b7a281a1cdc39b10b9472e01b86a10809472622291c78d3a1a6c31a51c58062470e0248070a38304d404b51bf885601248b85175884e45d28dec5970b322de28ddc5cf08ba1e3a7fec0491ffa1dda8dcc4710be2108c2c984128a8305b42518540a36f05b42a851b5908a045a03dc03b00f546ce7db8514a36310fc2bb88c2a35f139c22d87d0a35b12e420d45318ef61de43f88805080a11ac24085590a5714ac21f8530a357084c8d4c3b90509469e0978247012d17463bc8f950ba2024a8d2c0372291044603d807d041604428d1c03b0c294686381853ea33f05a412980a0a33b006c04e47098e1202628cdc3e3055946660a487e4a32f13ec0c78550a32b00fc21790e8a327207428c51918b060f9c0f3518f833643128c6c18b0161462e22b8fd0a3131e5c2374769820e179e16780d28ba30004054417b8bce145a0bcc03307fa13a404488051006201c33687d11f2a1dcc20285d10ba602a40378071090a120c3ff817902f60c541008768a30f1f5c2025185826e434e01b809286f3005c01084f502a604a43f280a30a5a0ed41bc87e28c2b115c869460d8c1a110430a46b989f6049a35bc6b70d72112a10bc045085a085a8c1c3a70e094606140917f832a02d28bec44d089545ee22a815f0a51447601a8599223945e6030890e8cdf19bc42bc0f310ae1a421e9c66f0e560f4c348517788b611a42248538a2eb3e1c62887f122e710dc403846ca2e3117c2369133015545be2ec861091f7139c47d516d89de112a8b5c035049a02528b4c0010125459e3208636a2cb10dc2f8516388ba11b28b0c55b08d1457e09e911f225944862be912090f321e42a783bd0e31435e86b88d8a2bb065c0f2515b888a183a8acc1490ed713d429443d38ed60f4a8abc5732001455602081650145454e244849520b1454627d914f829623628a6d14b0f2e44b28a5c02f229304f40495147a25611aa8a2c15f20d9450e27a8128a2833ff43b7513f8286063c46c505589f6415289ec7590ef544ee0cb80b0a273063c0f151379ffa200a89ac56902de117c898846aa2671e34406513190063e5442f512f82de02a2896c56908d544ae041880ca2531c34893c4ef0a9d005600a80bf817e1da2892c70d0aa9448e1f781e6a2431bac293511f8f2e024a88ec5f11f22025288dc7970129446627487d08f873e543e1511789f606c288ac66d0809444e2ec86389fe3010c7f851118d1a3f6a86ccf9521b1443e20387f50fee1edc041910d83f2442e0068070a15b099c85651098d92184a883c49b01b144167d581f8a20708641555101810601c287fc1a5016143f62c3866aa1f713e427b90ce8f6321f43d850f98072167c20450f78f0a43d63368f86920300cc202806f090224022a3c4ef02ca151a7f8c0c31fe220ba0ecc49b03b143ce46a83b911e943c629d84a3083543be13480aca1db04a483b8124a1d710c4874c05b083a20a420d50e780b610c47e74fa788ca3e9a872c45502a60272871c6cb0ad6146a870c58b0841) (ReplayFast.packedGroup 6 0x1bcc9828453006e01d497d861280eb114c2228074a60b4c0c3208bb4a6074c0401b86f30c1a164c229916f25f14c0697b918f17494bfe20392fd8fae458297dc59325f14bde7d18b00a5cb00dc049877f0fc20adc15a824903fa0dac2c992c38d9218328c7c5ff231d492e9698b2aa31f0154058890f07720acc5908a9d231d48fe3cb9268889310dc224510580724412165c72505950f4e127923e86270c4c1e9509982664262414c03b1051246604489188d63081c358484d88be21321bcc13724950d5622a837886970d541a5466f863219ba88ec24d22393fc67f89206915f0214457433980620ce28e0c24f23813f561238fd48ed300f43b4516784fa459a954c457255147a62c091e8a33f11548cf507f89ee41fa2a3c4550a8d076602281d897e72fcc20343bb834e0eec05b515588aa455244fc37f113d483e021920ea40f11449034fa3806e4bec961823b012a1dfc3db82b9171e3e8c5b452c3a586164c01b92f717394b0e97292c30de6114c30985d9176a111497292fd25854bee96192fb0bb22ed422292e525fb1bcc2298075973a109496988050ef219b48699227025a01d297dd2e50de6114c12a80370c2618442c9864125f32ed496a8b9ca5ef117c97952f58b3a41ae01b906aa5e71094978d2e708d94a0e2299282a5d31de440292e8a5df0f2c1b352ed89ea112a975c24916d14ba69698b9ca5cf1f5c20352e5972a2da42ce81fd806e09240fe8094a5c7053c84252e1825e04d45a552df884a14c296ec23b0b26184a961d2c317494b6e27a81490a59413e27a904ea5b30f3c14c428b875a0a2a96bc6f3255d41ae835823f03fb1dfc3db81fca5ab109420392c58fae458a961d2c525861fdc3c091a51f7e2d02969c42522c54b46273853aa59b1b0c2f1461d8faa14fa224c4e70ab6187492284490a7d4b0e96692c5006e016c2188fbf16a22dec8d2877f0f6e4b0a966d2c502124b32967c40120254b362ff92c5007a00dc2128405080e474c240859d100a1de4869812d01aa030c58e52c595624b145ce52cb8aba4682960c1372581179e08585e6a563090c958418d8286063443983ab03c14b262118316a58f0f840f352c588be00dc1fe808705760ae40248755227a1fb440192290a1a47ea961c2b9056a16740fd821900fd17fe09b91850bfe4b02427c03d109d4b0615d82b7202944f615d82b9006e44f486940ff81fe18d20f1c18d07b6078a95fc0c3004600aa447c587111d4af62ba8528a57710c403f52b98ace11ba0fec2b9056a00d40fe4fc3a44e3f0c86952b787fa148295ac45f07fa021c15d82b90092109c019846d0ebe203243dc04310f523760a788dc86730ae415a8338a5630adc15a813b25614ace27990cea5630f241b250cb8482432a864c4ef21914abe27a81550a5d4ab63eb8468a557051c19b818d02454aa612c809e862f00f418b52a7a4d21e5c93f52a580aa0c5a199c3330a7d4a8e7cb8a6280b3012402c516188b64582445c4ad1115430622d90c0a5430124843529f89ce145a94ec2471045453e21482270e0a3e1a859c01b216541e622a8165018613d483c914ea213145c2e69108a53710ac4da41f9801a07e294cc4ad1fe623f42aa510384ce440a89fc4fb227d4a5e23190f09ab700fc6ad528d844a10ac01892588b1b11342c6513188be44c4896476b88aa1daa882d105080d440610f9258a183158c235478d82ee118c2af84e70f193ff6061812a9fb712b426d48d788be44b23eec46301511c1688087f68d67139c860462f87fa18ba1d1c05510c1044602a88d7022223d2199c3a30d660ccc3ee87048147115c05148738186048a36bc5ab089e169a358c71d10e60ec41c9467781c203ca1cdc6770d621b5c1cd8332913f0c6c432c6891fb51f9e1268e9c8ce30584946430d8ce20c321d9c08f07651f261dd871c8e5f10a483846d988be0f567fe887085971abc1cf87c9113e0b2c39787e710ca1c1c1ea855f0db14a568999068a49713a492585ff012d4a4e2ac854ea52314bc947c59309021022946c6ef0a5942be0178049215e01c2945c59320e14a261d783f48d070c843418fdaa50f02641b587df8fbe1df2942c71b0c690ece1d9833ca5071bcc308443d8fe210f27e5c18b028a3f2c04e8021112504461dc8110888f00f422340ef8cfe03ba3c6c78d0a754a061e586cf0e7149fe09e8096a4fb0a5c1878298a4f7090c0a08096a4f300d4835525788be01241139256a4ef01840155275896216d41824fd182963f42939c23d246549c67f3826924dd47967ca91e494c7118c531526f8f860a5a936c90722d949ae215846ca4d315a4237526788e21f1e3e3880aa4cb067c06190b0a4c70184420841b02da128c29d48ed832e23b2924c06110164924421843b0c4149862569126a4bf128c210520b922a145a037c85504020124054802f00de037c1d2920a82e709f48bc404f809e05cc0545141a28201ba92ec049005e11b44028803100e1de47ca877310e202a4037812d02da03c40f04023804616a420e482b80b610723c6c82b0f1a02a292dc42b24b3117c024846d225601c292bc42b24ab11b4895879ca4a7198c38c525182ba094c04d4189818e0624092524f827e2412926c14d126d492e09b81169f6f3edc04b483f8162243c0b68267107d4926405880310861f5429f853902da)) (q (ReplayFast.packedGroup 6 0x12042ac84090fe2201c21284708eaf0ff40428b4717f62c9409782ad227a41c40b8804708463f3c5e3418780a62e742c98037030e07de3bd87f123bd061e5d291a51681014e03a81f700a62e3c22982b7006e061c5ca8243012a1dfc3f0819f0c2617741a08982833f090c15b82b50d921bac1b58367026a0f2c59d418780a613d40cf814908a6061c046857f0a5a17e4225419f80a607dc03a8037033e0b6e5df8ef505422d420cfc50300ea3e8c16e82bb0ca60b6c32882b705720ad42f2803707fa02143d1819f0f4a090c04a877f0eee1de43f08f930eaa20149588b1b25c2046c1b2836b086a0f2c36a846d10c6109c3ab47a585760adc01b83fd010a2d2c59392e1055a024c89e81710eee1de40238bdf1f2620143d2419f89ea01d43d18453006e030c0a788dd025224dc0cf87df048602543bf87790fc220149588b5908b611bc2ac88328fbf01d401b8b4b17be1aec402877907af0f5c04a47a385760adc01b83fd010a2ef45a3813b012644f43bb8779008e3e4c40286bb178e1e8c59287a5823610d454e846c8f472d1c01b80930ef2201435d8bc70342237235dc5632485014e0fb807500a61aec5df8ef517ea1e942ff86c916562ee47f046bb80a607dc0c38075006e1aec3d185ff0fbe2c9c12187a5012a1b3c3bc8b3b100a18fc9258b388fbf3f8489f843f088a184c36487a517be4914402877924f22dd23d1c1b51f460b7415d865305b2194415b82b50bca00dc5ed8243012a1dfc3bb87e11f261f7c5978135022a046c1b5836509da0f2c0c286d50ffa1e8a3efc18b006e0ff404282b905762f6c12180950eee1d540238fe1028610fc2228873016e40ec30946bb806e2ef45e19265028244fc35d809285671de41a1405383ee01d41598053177e3bd45a891a50fbe4ac2029c07503ee0acc2ff81871f46014c5ab8bd10efe1f844c68b2725622c6a4c6c1f717a21dfc44b8075030e2d5c1eb898d034202d41338299172a0f245a04bd1806e025404991a506c62d2a5abcbbd168e1b3c8d28bd70ef218fc4028bd1158b117493441f796ae07dc22986f302c2184c222879493031014437c7d708e107de5ab8b9d00ea260493281f70bfe2c7411f92790efe1de43db8805067249145529067166507de15d82b9056a00dc1fe8085170208fc93c877f0eee1edc3aa833903ee011c562821910dd499659285ff178526060ac807503163f8489f8873087e111427286130d920ddc9328ba5130249e45b4526597862f1c2ad9245100a23cc08285130902035a5abc18716ae114c379861302ce125c9124bfb892e4aba5abcb5717392ee621f84450c252d5e1fe8085174a17fc4cb8b1b2612469489e8779008e2014922887f16662a762118fce932f053449b898d968246944c0c779100a49145d446bb8ef22f1c1a1c8052489061e03a8fa322b6183436481870d760d0c1598053177e1e9477a4343868617fc4c087a51fc22c9a3d2c2b7056a00dc3d249819fc22c92029c2b7056a00dc1598053168e2d2c3d2c24302824a1a35dc60d0d9201d415b82b5006e1bac1eb80950efe1f845c78b9525de2ee21ebcb8f04862e521a1c2b7056a00dc5ed8bc3048602543bf87e106d604d47f08b2e85af023446e814f24c90ace01b8bdb17862d5c150c24325621f7c04a41878c1a061c8ad82a10bfe3f8459042a1854218320c3c6ed0de61b240c38c0517ea2d442ff91a5027a2cac3be814d1f6a24dc47d8bfa830f1b247d182a11682014e8d2813d0ad2014c3be8427229a3ed421a851680a717fc16e82d705b60b641fe8085234a04f42b4877d227a1eb47da851709ce1d5c02987a50f22061c07a81c885431bcc5d240759f462c0403a917881d74624049407581d601d41508279056e0ad41ff8b9525d6260c4c08967067e1a0c98a898d0b82262208fc197016903ae8bc80750c8a1904150827504f20a8c01b92fb01d62d0415b82b5153a0acc08f930685670acc0a3818b01f2077208fc34316421b0c35d85ff0c26114c5d240eb976a0aec15c803707fa021408f80b10042011c075411f953a0acc0b682ad16424ba40cd811f06090ab615d82b7006e04bc90c8114823f0b3c08f40eb8eb244f4403812d025e04f492587e5174901d603a82ab055a0c8c15980b5121e0ebc075805f153a0c1203ad2e507ae0acc13a8279168201d415883e9132e1f8c98b4997856e269a03ac07525f209e413a92e5132d4c5e98b833e932f0ffc15b82b5046a4c5418e833f132d4be697292f90c194c5e32f86c311020c14308805d11254c5632b86630b55407e440901ea5cb45e413a83d700ea2d041f1931505610f5e1eb92e4a5f30adc13c87e3134d459e02390b887af0acc1eb92f922cd4c5615a8235063a267a8b3c60d05664ba41ebc27d0bb2459c43082ab055a02d4075832307ae3e2a97cc593006e4be2989c4890a5d4c4634f80ed06094ba65da80370de64c44974411f871e047c1cb52e9a5d2024a972cb9502764b945b45311827a2e92987c59d25a94c3615582ad064608d2985c13b027a2f6a984c13d025e2cba982c4530de605843f44e2788c2389a074c055011a08ac03b80e8a60303ec4954075a5ee01d49808037260a2e7496988050ef2024c5ca813502762c843f58b40a60f26944cb8969065a17044d4530587462ed2981c70313a501d698186412602) (q (ReplayFast.packedGroup 6 0x39b47488011020f3c4c5ef8e9c80232e7c00880b311aa00ec083814b0186295404d876904b9041e56d820b2601004672690d521e602cc46a803b1f9206940b68055173e0c14083807904323a746ff8f0d0482318427481330022045c3cc8fb29d2b022427690530a753a461078d289cdb083c7884ddd89d246ea5efc5cf17bd342e3fa887d0bed31862cf910497f7165c4e34bf585ae37e25f9c59f177d2f7e01c859f04822fca5edc3cf0ada0732105c8f515b6082c177823097af173c7774bbd8ad23cf25d2c00524612b6e87981ad11a9295e3868a56950311b4537c8b3052d299e01c902890a3058c04d40fb807a03ec06080d4908f0534094432b8e021d2a186c17117390c1e6958d331a5a44a469842c795b6211a107c055011a083c01d874121d5083e414820f1a16347c01c859d05ba439c6b1420f9052083c6818d131f661fc44038ba4841f0ffc1fd805510522f5c218807f083a083c118832b06460c742cb85b1060e2a045378a67177a0f241e782c710a20c325ebccff17a33ecc01c859f04821fc48b98bf2977f173c5f94bbd807208842334ba5a182439c69d4b9d826224120d3c1a7214524c61228930972b10a464a4b7b89d22dea573c26722f120a60468829084a2b9c5c0c06100821d025bdc1330a292dd624b907885030a040d380b696db0f3c2b281ca96cf05542be91e696b3022427492692376200a5abd2691232200a5a8c4f50a5d14ee0b884ed0a752d2e3b087c49677030c0a580d4824f054c27a812685af022416b4b3989f63ff2599c59f048217c2597c841235245e2595c1550a5520a62118061083610742128d2910522c72593c3cf05392c9691586ba964311549764b1d8852109464a4b1b8276072a580c4f5216d2b262b58ab7879a072a558c13b028239ea556cffd02d52aa627481370a2d0e5e1f18396954b10fc2228610932f017c7ad498d84f202d24c1c061108206447ad492b8d3a1a7c030842090c7114c30692250c25217673681411d1120ce0c584f502921f9409380210ffa3fea252c099094a101203bc10d00ed1d563aa8ea48ffb09e40ca80b680ef01dc04047df89d2139c63047a588ba116c7bd47a38ab6159c66947579e3a158478b475584923bf236ac2550de61832329c0370ca3446c23645ff98f6159c63945498a92153426e440180ba43fa1d1ce950ac23a3a1cac55b0ace3a42116c07722f209e413a884100aa023401e930112561d0408390c5262203a634e842080ef45e413c88410746015411680e900ee107420d866101da3e2a074c22d22f209e413a884107460154046874121d24c44210869d0b5203a21bdc25525050dae09e901286cf114c30584450a4d0d9622e8468862f191413e85d911fd0b7697390c085b3116c16bc4ed0f1d0ad62119216855b13a42738e1e823313b40b8811883fb145c28d8435080211aa0fbc2bd057e0e520cfc2c3057e04a20c2ce3d026e377208ac5630ada3df203ac0b103363d6a029c05325ed01a63f1812880a701d40fb8b9d00a608ec01b80950efe1f840348115172a1bac36482b7056a4ac40cf836707961fac5b3411b884a11b208ac053047600dc04a82bb0eee3e4c3bf87e100d2114c2818fa305ba194c16c8651056e0ad42f281fd036a0ab45ca836b06ca0f2c36a885d0f420b5c590811b022a13b40c242d782920b5a156c1fd006e0ff404282b90576014c11d80950eee1d54023806908a604b43f48b95026a0b5c599845b0a62108c18b842715490a862b0846a83ef014c5c7803707fa021415c82bb047602543bb8755008e21845ce8053047600dc04a8779100a4b4c5da407580d20a8403a86f300a6114c11d803707fa021415c82bb012a1ddc3aa80470efe1edc0b087e9173a07dc5d4845b259214c2150c0690de6014c229823b16820a8459082ad067305b442042a1806e0ff404282b9057602543bb8755008e13d40aa92af0a5a12048e5842306f501d603486f300a60954229823b177e01d40b087e9178e116c01b85fe80eb014c12a8b6d00d21bcc229859d0ead01a603a806883ef2da419c8ab080d301a40fb81fd96820a845ca41f780d207f43d192f503ed1e8e4cb92f516f507f697a8b8080d301a403ac05304761e8c01b83fd010a0ae415d80950eee1d54023918c80d31e8c5c7806900a608ec01b8095174a0ff404282b905761ddc3aa80470ef220143be8fb5172a0b6c5ce8075231e07f216dc1a1016107f60fe842705b507f65548aad159207f4967916080d3014c12a80690b3a2db22ffd2df01290b5e27a8794854300dc15040539f46014c58041f7970217fc58e418789ea0b5a03ac14126162d2a034c2b9056a00dc1fe8085168e2f0c09e91a5227a41c43bf87b700d207ec5b640698846011c10c806900fe2ada029c07500a6164c0c38bbf20d62dea0c3c18703ee014a0c3c18717390f5e27f9040830f061c0298593006e0f5c22986f302c21fa4979845b17510f5e21280530b26061c01b84070fe2201c1eb87a3964217fc5d243d7a27e2e9416dd1611751061e0298075006e061c16d81f78b2601d42128037080e1fdc3c083d6830f061c0298b9d0de6114c2c98075006e1d5c3d181f7084a00dc049812d0b2641ac3798453080e1fc440384710ab214b42778b1d025e11b422d8b588f47164c3798453006e055427a92af0a5a) (ReplayFast.packedGroup 6 0x18b44a3432380220c8c475843101220ffc1fd859704be294c47ac24d1d2d23ae1918eec914f1dec3f88a668647004494e801108620244191443d806e47421c1c56d08e10c8e12f898705af08fc751420b80c210740cad17904262cba03cc2cf01ad004610580790022108c4538383172904768208fca820f118416b4079908200441058079031637fa03cc8a7008200440cb8bd104160ff403c81071e6e3aac79d8461087901e65e88011114e082c0598bd700f200cc1918157013609745d184e9032a05b444080f9059e0f8406980d703ce02e42408559080a1fb43f98f931f6a047428983310d920e42191c2c3057a02be082815701a501e65eb80b311d602bc64a810d254a01e45cf8ba306462202475c4e90166065447a890f15822b0c010901f01f2055c06a80d3090246a41678c8321f2079c77a87f30ab204e436988ea97af234c7864bd184163c4255ac197016d229e694820b884a082a445c5cf0c4520c645385f6870700ec952420b802220c41c1820a887b022427685cf08790e0e020838288d31204914438397a20e0c234888b08b63f2c1fe8bd7156a2f5c22d853311a63f2c1fe90fe9f03055c04d4bd1870622941c18bd11116005c89d8ea091170e0c23483fd1f96234c445921b1e42458c4018ddd1c01222e90d8f168da3128c0b692d087071b44234801722763e041c1888aa083005c8c6438388d21b4400b913b1f02116c23688050cda48a42408a430afe057c12e852b0162243c8f48383032a192c0f38285136a130c10984209f033b5c7c0904122c51b4623488d311161b42408c811094d222e22d846d10061f5478c855b00c221048bc8b2f02da084c92f92d08da3486c78f44698082222c3688468a1ff43fc85b4bf59f66167c125910488d3018489d8eeb08d22fd2832c15703cd11a62ad845b08d220143368fb31d2d2fd64698ee88da301044458bf5036a3e1c3fa87f70fe21d74041880708da11c421b86d097eb234c90d80330eb63c5a452c0330eb5222e02080331116486c78f845b0ab6139c8b0898110061f5403080b102da229496884a3016205b429f890f016646040da892b24c6108407c862d138225240eb84d101c226b44e7872b0cdd222e4698f1884170044418888b191e0044105883097bf0fec4e34ab5a2c22fd4401488b91162ad41058bde976711746684ab59936082e01d820a91172ecc4459225002e44ec64c918f111602cc8c08ab515664192912c8d31766222c90d918f19312ece5d98c9a97bf32745ef8c7ca3bf1a7c34d8554a35302cc8c082bd0636407a8c7cc9722c244f6402866d1f6631f2832d01f01f24192882c6d31a15222e02a810d007601e4059888b05e208c2445c0550076229444550f5900a4582832ca430afe057c0f383e104b92ece02a803b114a2ecc44548a5914a3f4a445c055021a00ec03c92a520ca0c8e18e83231115237e40391609117055c8824831884a20c242bc061227920c64188d22887b10f47d948318022237c4458d2f231e10dc0da90f50ee2201441884711a561b462b380331f0e165c11387f50b9601c4039887d0632012c2f786d110ad463e46f90b51a5d45ce36981390a2d44f625681970af215542108633016d222e46f80111a5e42d422d888b1a59446e21086330aa9237e46f8c24a21705641f082cf220b079c26380d6a1d3165c4c448df9f7e0042414c86501ad082e21892a4802320a4008820b11be3b9a851c8390be941ae1e58e829dbb05b446e48df992a3c442468e9c8f3309141e488de891b00cc7d9859f0482087c3fb91050106442a1d8c3b10e39083e246906a84170044414820f04163b743cc90a308ba323c731911b21d23d0288dc45d08b6151c7a250ff9e7a0b5c70550f3a16a323a874d0f521ab201443f479984161e64851845b1dd5428e85190b51db94316373926c8f33428c76e820b1c8e0184046879921ea201443f8ee8a16f1fb47c350b580664742851c20b191d3fee36183409e3b05c4276853e9dbb082c7764e918b6a10823adc45b23a1082e7fd8edd1d22082c236845b00c2089c3ad8f1d1ca1082e748820b1ff541e606181aca0834104402506b818a41fa7fdce531dbb3a4476e906b17a2018410590c110fe3fec768506ba0764304835887f1ef141ae81d806120d612b421085b10b8d41ae43f8ed2a0772014336900d1d453b767488edd22aa3ff611d91749ff7089c3ad8f1d8b623c7276ece912076115403090c122c600cc0468ffb044e3b7483587f50fee03c43db808300e2003424b8ffca0d7018404682271dba01cc833c771208319b4806503b8066201440387b30cda1dcc91484811d46087c039807101e200347fed15502ca08ec06e4ffb80c243048b18455011a403476ecedd0d823b5a7ecc4210b62119a254c4a920013e8e13380b702da493a748ce9118d137760448ddc9f17156c63a4e919d223df65e88c7c9d233a448608ccf191200e48e7859d08ce16c47adc0611e3b12b42104e91991239b6402866d14cd31862e785f295b70184046879891ab04fc7ec46c78e261b1a3ccc4550d831b048b64307829642d2107c20f1a5e0c1c0198d310ed311748e843078022309216cc08905b1083e68080110c2e34bc4148c2504164304238887f0ab215b469684ad060d082e87a8804834b19b491440119256083c773820f1052))))) (q (q (q (ReplayFast.packedGroup 6 0x1a7c26e53398afe2a4a99bc70313894abe3798453255d218e01b87790cda024c2038405025a218a957d2af098e463a999c7d525a14cc640588430c414cbe24b9120a31f1bcc8c741158ad2045298bc56b1ecd39a67348ef4a10b462404a4385870a04f40978c5ea0bf2cf409e8b829e97056437982b89d734cbc75c88231f7e417a708ce11026a05047144e119c2204dc7a54369879a0da21c3c38701b1417e01b905f006e3b2c72080950ef220148424489891211fa983c4ef01c921160b78845246139ae735813b02823a1a735ce6b027a3d2a912c45f1dbf00dc8f180929d733b7c41193331d71421686093169dbf4c1c9988edf14ce1fdc3c0859d20e2208c91290851e3246947295085825a394c0979084a66b125c7dc4edf90464c1c998803707fa390499a80930a421de424088051d9641dc8fa8ed30ab215b47dc8edea66b208c9988e41260e4894096813d025e42147695225a44a17ec64d522599123904788803724494cce1248efa9d73208c5228eb8a6633efc997d3071046326c41185fb1d450dce1b9812aa65b101c20288638b261204431532b9922092463e532985520bb4994528b88a61834552928b0a593fbe06d8fef01a94be612a92f8a6530bac1464201862a012442a80a904024c6a993c0c3028604a23d1c7a3198e15846664e699dfe15b42b08e68a57b13bc0ad92bca64b1b3c47d4fdb8af23f6a991c453160223741da86d5067e1f8c2ee860aa42b095490a5321888a14ba98fc45d1ba94c764678037127647c298dc0df074a3e6298cc6cf0a354c5e8738ed6a51704b4945530b8186050c06952c382de48c2842d0851c0521be437840683fb4b0c0fe51418ada33320e1c1bb03864502984c6f308a6184a1c2c38518e54c1e4118da8a6033e5442a52fb826e3792014c02925f5468623284ed02fa468297dc01d01a94be63798862a577016c95d5097807a01f484b808084f70ed40d8427784ee09ea5edc2c317b54bde0b68122a5eb053446c427b84f60c1283bc8d70f2e46925dfc13b027a32ba5a8c8dd160241dc5a84ac3857a2b0a411cbbf0fce208a874c577200124ee04a8779100a1ddc7ca845f1276217c0df91f4977f43a45df86fb006e165c83982dd025a04bc75092f3926e3792874c6fb006e43a2912cb9523a543a69218d8a97f71cb40494bbf8df601dc7194b9588be201440188070ef23e543b9887110be06dc83a419189f615dc0724077972a45e45df8423172a01dc5ca827904fa09d45df842317f64bcc1f782b50b0624ac4208061083a064433083050d521ad491285e507fe0fec14f90e8a44b48945df52f3993e109c78a52ef828e0772975c141026a38728aec50108953fb60c581471fd92fee5df84230e422e542f2917900c2107413e88cb0c8e2fea5dfd15d25d63c4c97780370b2e2efa977c7e725d74ba45ca8037243645e413e875b1e414ba622e843ca2bb05cc5ca411f823e09e42bc819723be44ec02f80f9203e0fa48ae52e590864b864059162a5bf116c32952cf8d963182915c42919892e567df92cf172a48aa967c4252455107e02d841ea44b489412684271d394b262e785eea28301248a0522ba4564b24411451389ce144a964d24b0fcd4ac62bf8a52a53f15648fa4829820a056c24b8829057101a600d80689a17167c6858fb29277233c49d9074a50f099c153505d8b26417293ac15903cd1d4634c869b0ea149b622f86508e1f1d4c3a786a90e1e422420d9275083949968448fcea4bf173c628524b806e490e22f91d0a4571bec6c55225849a31f22fac5930be9461e8c3846c87a705041e951158902445290cc16d03c1479e2cf85f49f871de43368fc283e312540f851a9827a24825b6c12f02e22db2490c6cb1241129601b85270a5a120409684a4a31f13d40aa852c96a3053c5a8518d8f2e21c2894c45d0ca1037600680dc8a77118429d51258abe4a7a595c6ef1655446e0a7852aa20b059c2954fb982ce479a191c5cf1f71004619180111dcd43fe2c1874ea0f3030483c504184ce228a15cc57f092e14aa0f4c2b903d13f2e0ad852a9f8304142bf815b0a560784776c89f01ad3056845883d0f02488252aca5501691c1e09792191059004600887070b2e0ffc1fd82470122097c4c44c13879e073a5edc2bd01b12f5e2bb912489d7175c275878e97a313d4095482d825e429a383cf1106471094191456f8e0e20b42b749479f824882445c45d111523ae084849709c50c8e00888eb17a23bb4191894717ae11747774947806e3e1c8e887f108b6201c2388559128e3baa191c32311d6323a5e8c01111d62f425ebc01111d610f47764bd1806e21047768e470b2e41cc16e812f1dd606846fc48eb80224a74475494780c2251a529c1610a5523ae008832311d62f4416b8a5297a341846444ab5808e2ad2529c037012a194c3bd845b0ee601840da8227125a228c3ce8073073a0c44133804b009a2ad460a8c131f31251e0cb84ad22362ad2475c011064600dc8bc826711d60b5c52948eba2f2099c420816d05ae251c07888ea95870c6c1824a53812a1de44029163114633524c3c4c30841251e01b80950efa1de43d6880508da116c45184710ab231dc6678bdb10fe12b466b9129199123ae8bc8267006e02543bf877b0ef2225c3f8880505320a5c2038471044e16ec63b81c71292) (ReplayFast.packedGroup 6 0x2a40b682bf163e2ce45c2533188be0afc54f8ad715da2b8c04788d7269a200c0238f95210e02a4577816d16714bde5508af9170300f40478f90962f4b3458b804925ee2bb45c08be4a5ef117c15f9131229a4bda58bcb0b15f22c3c56a844f229a117422d8b1720f62c4297bcad702da05dc59c8aeea59b0bd417982e905ee2b7c5819077174d32065c88b43062e0afc1618257234632045598b03259a2c8c74a8ba72262052c97b52cda26a45545d35147a10e05b460644698ad200cc57c88d7228e010440280f10cda11a45ed4c8199020ffc8d191ea9903468c22b8c8103b22afa640c42b2346095c8c68b0b157e2f9c898915517c92f9e15f82c302da05bc0bb8b2919022f9a606c2bf05862cc46408c0ca31b115c0ec5039808616320d7c165035d0c5e5a183171f73023416082c300c2305e022802a9703011415e82c3005e126c06c80db01e204b481c41f78de607da18bcb811f722e4418b8b9897e319a417a85590ada2fc4256900121bd0c5e15f83171602023417982f717b2463460b827d016a06b42778bb11fbf114c7d74c179756018433482f521bd303e5b58249172d2f6617a82f3170f0ba417b8ade862f08b418b8aef153e2b8c03084ad084216c42e38ad8862f08b418b8abf17ca452c3bc8805045a47ac43f431797b208b418b8ac7234a1dec3f88aaf23d6299a18bc3fd084e0c5c2b4813d234a4534290877b0efa10d422e84810fe21eb47da85170d920af40308bed04fa02d40b681c9039603c41df80d7170e40345c24b87857e0af49aa816b071e09548068b8697db19a417a90df182d0c5e213866905ea0afc6068c0f26aa2cc409788710ef220147ef8317070630425ecc22d00462f645f28ac706462bb25ecc22d057e15a49668abf17ce2b8c5f6914b26aa04f43be8b291f6a13a455489210d921b4c5f88bd90c860f9438685770e9d4b3617a82f305d20bdc56f918d845a47ac4114b81811a2e027efc06121bd3ee67dc8fde9fef04bc9a488709fbf0bcc17b8533035a21027dccb91045a2acc5c88fb9174e3f7c22d914d22c22014336808d05820b0c030802b008a010456c900d15c53f7e116808d05820b0c030802b008a47aa7dcc2bf16013ece2158a9e9f230b041618ff69d2b054c54a4e1585820b0c01e8ff69a9301549a64c8189f604aa5b3c155152b13d40cf4a0382d21bcc12c81f686cb035418f80da85f33e44845402385f201840118a951902232411685e50c2e30ac1fe8425140611646178b670ad2307c6ee836499032a54011806105f223242f28617140611645b3806108ba3f3c211846d100a19b46408b571f0e3522640cf8719e92a56011806105f223242f28617152a280c22c8b6700c208b47e784231046316c5ab8cb4952b11742f28617247e0c8c501845916ce10ac70a846d025e4632501c0610b9e11747e784ad0ae2108c210912708da16c4380933080470be430b8c81004608b45018c2b1862109486088050cda3ecc6114a03952a20143b0845d1d2a42d45014e95a11616642cb8d169903185c0118c80820f04bc0834c81845a3a547dc88050ef245ac6404987930e1072640d37319013ee635d9163084a32da74ac5cf06463a5435d88050ef245ac74d4e95a23a3b025abc45d0b9e0ce40998b5696cf49340d08b39259a02d43318fde9407280c68b4a958d76458c2138d4a8647109c41142f9845a018417c8c2d26ea185c1918023808a01840468022864708b465f84610646173c2f28cb307fa208c21188bb09464ddc65e8597092e2a5462e8e950ab215947dc8cc4952b125c65f861716022d9c81183fb152a33129bbc3fd010a1acc3bb91a4864701841168ef506464dd683c88c919650c8e1168cbf06464dd47b28cbca6eb093c09d80850b9e48b440c88210d661e040038098864708b4127813b196600dc04c877f10fa0c8a423c7a90391041e7c981070026429a19dc0c30676211a17cc2f91a51146e09f851a952b191c3818a94a59b023427d81a116724b342255079856a208a17cc0610b9e0be44648fcf0846208c9ba42f980c2185c0469377008a008e24d842d082610740119021119600ac17c907901694afe2168061008a023495f5377805e173c3f380950efe21f42f8859726eb447475e523fa47e452a2c5c58b0b6d4dce2128822a6e31de4402926aa6df117485a536d8852208a064c4ab01914dae1f586b4a6d300bc8944ddd9bba200a9b3c24d22514d96211909a8ff31fe4404536380822142244d1af21e903260648488a6c3405c207535f834202da99fd33f0ef5154627d81a10aa14d663229358a6bb19141b3535b8de6218a1b3c57d0dd6114c1b391530c15463e229918ea447164c91152b389e24aca9acc6eb0c194d5e2bb8752a6ab068459c53538186211a9a8c4e9026624821b4c6cd06d142ce4e989ef12c521ae22a808d21ca13d40a990b28a371b4c28d43c7878e21aa952c03f08664a929a7c14b1fd54d3601f8740938f16644e3534b826a291a9a4c779100a1aea523c035148d178e2c485e30cae169a9a3c56d08dd4d1640291629407093469349f59406279c0fa89f4a6873bcc1248e9a90a3094c42845058a0a100a962d2c51f652fce01c8bf295bf2b7c56e8304a68300e4987533f8fe2102299ec45d08b635920ffca670b3a07fa0c2c13d03094bbe0c592eea677)) (q (ReplayFast.packedGroup 6 0x58c17a82f305d20bdc56f806b022604ac57d8b13048e073c4028779012e469c096819f15f1073e0e7812b15f61aec58882c908e221fc15a84ef161d0b26873842b15410ad62ac856d11862c620e7c113056a073a095c45f16860b243bb87791f2a201409586bb00922eac8738ab28593044c5a1806b1762091c04a91a7000216945914285900a200c3bc8f951099073e035816302260bd417982e905ee073c5d8824715bd073e0b18113051e01ac17a82f30506097c4bf408185960b22035c11310ea0a1403581cf0efe225c04082b5052e264c4bf86010cc2263c2dd8990856b2edc1348b02839f266444488751686044c04b9279071e04bc5b38b1e81030a148bc406b8bca22241a2828500d61c84376863f057e0af44d3899f132627441d0839a80d72224089828f05e60ba415f82bd07f20ad43798391025a2eec43a8999012e1de4402877d0f5a1dfc44b82851686044c2b683cf08e211bc14e81cb039e108c22f821902da03c403580b501022a8215ac113051e0bcc17483f910ea2d0c32e838f0efe1de444b88050d76181c22f854d019e0ad42b683cf08e20a742e285c3149a180453a42b59822306c58c82b510fd15365a1838f0ef22014303845f0bb20a1443a81130cca0bcc31c87010e361cec6088b1910fe02d403084230a9a106a39dc779100a1dfc3fd88970ada0f3c39d84710b8a0a72303c46f24d215b4608438f933221d43038112850b058c17a82f305d20bdc56f8113168621d4133838f25b21f143bc8889050a1bcc303c09724f2417a1c7c889050a1bcc37686c910ea2d0c0b18af7182215a409e927f0efa1de47da88050a2e10d4934428585ea044c14782f3050a099c0b189850c7e0e3c5c688bd15ed0e3e4c28889057e0af4089828f05e60ba417a82850c7e0fe41c786010c0e0e44096826710ea2d0c0b1856d25b21f1444b87791016025c238842508562b8c4788a9e930b26144ccc2f505e6058c5c3498590ea2d0c0898985012e49e4096812f20be2a5458f498585ea044c14782f3050a1764141826710ea2d0c334865d0efe1de444b8805052e01844c283ff0b56182c2298221084a21fc5c14985851e0bd41798283011a099c11088a3155e4d345bc495b916611c2298c03720e2025409685308f871f0c14a488982262d0c5cb83c9051e256c17982e907e2222430289ac92b7044c5a18875051e0bcc17483f1172e0f244c2487582c60bd417982e905ee2b7c08986d9847e2daa246c42b12d908be213931c82c725940b1412b857e0b0c84380a9025621d20b1c22f02c6044c5598b9916d6109c2468bb1062f0104954422f82260a3c17982e907e22d0c5cb83c9045d06ee0a8819e82c71b640b18316836f06ec0df81b713f106ee4ee81bb13b1222615f82bd1332268c1a989ae90eb02a40b78b2290a32b4410f8b888db3044c5a1828f05e60ba41f882f516d62e5c1e482310db108be5b5828f05ea0ba41178ab3043e25aa36cc22112d50c5e24d900682272e4418b8b431616044a2e8c4251d71044e0898b0288d3126c90741af805e10ac3284113835e044c5b5824d1761045e40285d11005044e0d78469025e025c08b845f02de1ddc7ca80a9008e0bcc17b8113035200f443a8740822f11a40b781af025e1ddc7c9845f1f2a02a4005811709ca011c3bc880510921b6417982f7022606a45658a9d08be11ac75c895f085a2fc22d2c45f033e04b404b87770ef23e5440280a9210e05b42d29269181911a65918469035e067c42887771f2a04b455982bf0586012455386d890a304b44388097159a05341278abc88d306bc234877710a2023c0cf812d012600b47c84851966e45ac58f45a5857e0b0c5e844699f2a11a48438b8121ce2cd2234c46917022cda234c04708d24d340478b2288d3427423485a50b3e38540478b1e8b4b222470a44698cd219742d241af90a2022c6408ad71f2a256c0d7845f08d22b1c024914710bd11a60d7885112b62bb40a58468954f421c095c16d025613ec5d54469835e2144553846916522bbe22881d895db067c5988aa71fd62ca4234c42708d12b5e4ad8851035e200c56b8aed033e2cc4553842b11ad2bb6998814b16612b5e4288965811632024aec5a71f11256e42881af1d2a2c8a428c1af057e2b5c5778b01011e117c576913508be217c70a8a9e835f117c0d7885115da2f9422f911690a30bcc17b81130352022c0b7845f0cca197416082bf057a0b0c97b803b12ba256c015804701523e54401933110a21bf44b28bdca663117c93452f782de117c02092f7158e15a409984e917ca1ea440c81c90a2a03c42408bdaa5ef05bc22f885f259b3e54401926aa26b3e5488bc80324d13f7e215913492cb0d4c4b24c8180763e420d7cbd9008206ba5f3c803246d2c2e5a1831705ea0bcc17482f719022c2c56f8b0317ce04bc5b5803501261ddc42490e7175507de0b381f697cf04bc0b786d915652f967ca8f9310892c2e6408b43062e2c2a577c16d057e0b0c56a8ad702ee04ac27d8aee833f0bcc17b82bf0586048c88b819e962f13d40478fde96170afc5858b0116452c2e58b8b0b084a4b349b28abf15c62f945f3813d0db14b362129365213b2e045944b0ba6ca2c2c21392f6962f2c5c9668b0326624d24563909d17c94d2622f88d7027a201440187791f2a024c0008035210e) (ReplayFast.packedGroup 6 0x199c33185008b5b195c33185ac8b1f07b433386630b1e457282fc17702e235aa54bca97055d40d681a8e410b3a39d281ac5970b3238e2818c17d1481401e0248ff58066453a7f8c45f108a235a0bcc46d02f245c27e2c49725793f062ec905097a315a4470437f8946118c09e8bd084f7056c1bf40c791ba2c040a780c704f53eae0978faa9f7300048e84be7a3762f9a7d5c8490eee47f27cdc32d09c50dfe08285cb057215fc54c81df06fe0c6c1d783f29e531bfc4e148a7914e291a74ad0912531125624a90c894ef1f7409b920c94eb419c8e141d7875e075c0d8439f94ea29dc1cf8a7a80fb016c217803f200a01f425d888f083d38568609133210d352684391330d750fb62c183ec94eb1c0453a49f788a627da44dc23f113501a68cf806899030ad48754c1b892e3f02590c08f16410e562b48394930724ac4c14c1382963fc2312c4650c492e0e2ba8b82838b05740e244fd8186435a166c67b0599032627e80c89823073c8ca4c0f8c8a485215cc15b05712d4e0358b5297fb02045fe483f88c220fa606c08f21610856044821497e311849244bed888a436a5f5c6bd08952f964f787c901692f762148eb894bb29743e48a9297b71cb48694bd1a1e21e343bb91689777062c4204b89885a041424d8fda91d313ec0d088e8970f0114082849b1f792e160829064970713bc8bd4b81820a01047de4b6f8186052c27d816d0249111e218844696b7117c024913723f52d0e23180871f2a1e3c007908687db0fb47cd4b378faa498a59ad1b30efe1de4240887d100a46e2598c3ef21fd2116402884510052ca622f8b23884a39b408d4b1f807210942ce886e9633099c11d8296962700c410f8070903b101c40e8516911316cc4444b118c8a1bac55289f6961f087c8e24b0b88da44ac83a4b058856474a57dc45f216907ce01987730fe207cc8e1493b805e24ea57cc6670b4d2bde07f828295db18d407f893295af12d445d4ad5879e3bfa566c26911792b2e23290ee927f10a449f47e58c5a232a063c063018e106c07687e4958f00fc81845058b2e173c1fe87610cda1f4428292c8957b117c8e8800122e12ae612382d6956b05b409681de954f381c797817d1b5d2a6e7ea8f2894eb29dc53a839f8e560e7a53ac72314f10e7e3988a9a86270e7c1894a53806e4cfc04c4a4da4de02aa51ec457073527e6038820120e927b62b2870312c227b44e2452989ea053c294433b89fe0cea4fbc6eb20c5227e54c815b0b96227c15c49f38b26481a4f8c49306ce168c2d08941224127762c3901693b3005c00f9034939b2ab435c48458f363e5442249a380b61074447807c933f173c49849999192005c2c64991805e1de43ee498f8342154a494c57b1251261624081051fb525fe27b84f9088a1c3431f8fab0c1e18d437290fc928715dc35548c380764aa2455c24724fe1dfc3be887d1f6a3fd421d91a886b323c47fc8d5a861704dc43842cd86160b321a8c351048608fc75a43519e4e0924754434b86a20d2c1ac89f1069227ca1acc359069e27da44dc2491dc522262ed85908997132c8d643b9921e0ee405845438a86112a43ac4530dd63eaa428c15720dd1f7609b809283c715ac609406982a613d422a857f11a214b40f180688e7701243ee4729806a49b236cc42b156519ce5b580810c5300d4126911d086e1942303c0610839172e0ad810505950b062288fd2810302041608b98871b117c42a42cb892e035a040cbb101020e341658c0f084a0b2c01b80950ef61fc45338b6a871b01ac0ac82bf057a0f8c12a838c85972b74035815720d904063798a52810304045d882c1010102be15e82c3008202ba040c06b059602042e18a9f15b217169468ad48103109401b808124da2c148308afc859701ac2e1842500d619a432e85ab05962dbc56c8aaf0102089c45192df208e099c55a8b8485970bd41748237084a01ac33282f30072299c2ce930f0fea1fc43ae880708da11c422d82cb1476172c0308bed0c7e215c38d8c1b0e5228f2165c2250595170e22b8fd28b4b057491a454d884e458c8998fe6820300f408045218bb2114c8b6410192ca01ac15e82c30202034c5ed812d09022f641fe84250a410e861168010838b0afc15e825303890e6e0a2906e85830b041c88b6b251a2aca1c8d02700d50e3e1108aae8597088455c42c19f722c0a15ac2c10586023493b41c587c60e320c9c04901561e1c3b9816388563ec2095c5c324d9044e15f82c30316051c09140818db22e42035c113051e01ac095808d002202045f58163008a1d020b1c06102550206089828f00d604ac00882b50102073c5bc408182262664123828f00d604ac00882bd058602044028779012e233c04a812d157e00b424d80da8103044c14782b5133201ac095801102c6458c238846d0326116c21b8247011a0bcc17b806122f221043a08267005a025444d877f10fa225c2f8927d05320a5c33988511156020421082cb0c52112c2a58b5b035a130c0e381c50242250a165c5bb1399020615f82bd0c5a18cc4d3899f13a60d1c040416382c6044c1478999048e01ac095808d084601848bc841d0e82099c2d8802d012a1dfc44b8843052e222c428862d04be262a15ac12b22f2044c147806b0256004415a82c9839e2e6215ac1131332099c7e2821f1565073e0468d488257))) (q (q (ReplayFast.packedGroup 6 0x3ed440491609443173c88e46f7848e1bda50fc77921a928760a784f511ba13f40d849f38a7e099c3808638939309044d5c21f24e126a6113925a934b08fc7194491888a128424849a18ae643aa4cec427009207cc3c391ec9313089c93841ad877206b24b2c0650b6a10724aec4252539236e2c9902c8f0701248e187831f4d1f662c98c148fa71764320837a8ecb093446746fd8ace11c236cd1611ca11a4636990108cd318fc47f4665a55a3e1a1d4c7250751198619380ce859b0b3446d86908cbb13e42a740f581c203d230fd0ef040e1842301c6d318c117e621591628b4f117495c451f890227ca1c8c16924690e3e22f845d19d90d761f78928859302bc16443598b261022057c0af071d0d2e2e784650fb10b2611b8b98815f0b245c88077015e2b7211bc23707222e7a179c18b10b10ba62d8888a857f139c2ad9010857b3e5c39d42a59f2a298a151c5770ec908de36c8b9f0cd2197404085e50b4e2b720e2ca21038a2e7c057806a838b2dac0e28bfd049a2b720e2c1c501020a945fe8645180e0ba432e80cf05e6199411b87190cc20af477a825506b208b4560899d05ea08d45be82251446289c512861f0e5628741518a1e857b0d140e28359011a0a94332865d057e0af48bc82a3053e0d741a58bfd0c8a17e4301851f0df107161ac82a5038a171614f9178838b17941528359045a267411b86650cba0afc15e86470fa617144ae806b038a290c1f786fd131125768f585cf12ba208c6288a9e92bb2b8c9b48abe8b8b0a941ac822d0b8a2f8a3e9c359046e198421686068ce71f4c467435986b22e7a2e2c99d054a1914560925f17f90d6603580af06b217140408d4115c645d454f45c58b8a0d644ce80810b9e19cc4ae89650b26422c43e92e092cb400c56c495d81021794334865d084625747d946738ce602022e2c359133a02042e785c50ce72abc33945c581021794334865d0b8a169e2d390028b8b0d642e28a9e86b302042f2835912ca267404085cf00d60a944d289a116f126964b2899d0102173c15289a50102173c4d0806a934b447457149a180ee2cf24cec237176d26261ae8b96907b157c96846f78b9e17c441a883d1f2a1e047d3800101290bde134846514990b0e2139258854b08dc5cf80810bca192211bca2117620b24174865d046e190c06782f7058619a433282f5038a1bdc11a85a7054a16644d08b8d16ee1b344bd42a5857e0af44ce89a51312272c4e482a506a62b7c4d549a1857e0af42e08599135226844ea835316ed08de17b8ab305860bdc5c882e905ea08dc1138967160619a432e85a715fa2df2581c2270cd2197403581b50b4e25cc585825c95fb16644b94adf8e623bfa17bc96505850b260358b9e85870b245818b9f17820bdc5ec82c308be020421e8b991b7a439c5d3924517550b0e040806b057a0b0c40287792442025c016812d1f590bde17a82f305d20bdc56f838f173e0b245e08ab30856216c01792570efe194457e887d22c93f5e22f81ae97832f0436c8adc9a8347ac33946d9973e1b643394aaf885644745574bc197822ff45c88add173e01ac03b8b9906b300fc1ac4afd8b322bf2164c2c902e62e42613c45b0ca12f062f2864101022f02164c2c9144317941c7c081173d0b261478bb100220b24334865d0b4e0e3a4bacae711450e3e17482f5051e08dc1c7825f144216645b545b992f225d42dc8972967b2b8c212862f00722b621acc66906b2110c7c84b0b8b3246f459e815d1fd50e3e113838e9573109c4dd4a398ace15ac73746a19cbe46e472e4409806e1a842044a3589f64d4a519c72312f9281684b928293ff451c2d549fd9dd208fc74f49e9848e3ba24f2cd410d9634f24f1cfd7048234424ddc45f161514d60088f308a1f26ec29a450b93d22794287850b13c527a651a8a390a1a27a24f2ca3313c9265e55c8fd6929f0c044cb46af984e08946894653936e253a2b7c4270ca514d650289fd0a1627fa1d4c6af0a6a0ea42b751b98abe156c72d4a8b89ea149a543c4570c152a0e5418a87026204d46804a8799e204ec6ef4a839a4a37ec0978e48937726ec286850f150d26ee5418511151526de09689b7137546de62f8c2f026a32ba8d6cee3028204e46794a339466144451c4553887e154a49ac9351df1469e77f8ef90ac23bd28cac0b105053a460328e9095870f6c5614de1827604d46f0509788824c8248dc91b1de908ae1159096a2f71a6434d87489413093c78345bd941216f44f35169849e3bca8aec8231df526de288850f136d453e2bb874880bf017c13a80b6929f26ec4a8850b129d26ee4aa89bb0a1a270a857c5cf115d0836261841c84130834104406f8066118c85780930ef61dcc3bb8f9500dd451e36b840e80f7043402d843100f5211e0b78849108d2e560178b94a26b17842254fb99f723522893c429244d42ae01b90ab0fb943fe0438f950f1e02a427291b6a0b700cc82d88ce9223452c09e8910a1fb00ec04f50f182ee2b2a3cecf950ee608043ce4209841200aa877c6bd0e2d43ae22984ef0dd6484c2968481025a4ada4ecc8c9085a2764032858b1fe5436e09b8d6ca1af02347d750b18b024276375852aa0df15c427784ad1f9e039489387cf80c61f3a17cc2f9012d419e018806ca0cb418c75682271909418e11082251949196632b86588ccf) (ReplayFast.packedGroup 6 0x176431f8634a38b15dc8e284dd0d5242ea34bc6930d2e45da201c59b090a100a9cad0170e261972815c4530c7e40aa289c55b0a254e4e8999244a2e713a48b953538bba4d4a9c8c63f0b0628da9c7c1351df14e3677c913f1add1e9e13887a703054e2e89f8db2a71332c41168dbea70f2e1c6f3482988a6125c2948828a247160c891509d8afa42725c6c03517194e1693c8ee48037006c876519b84aa466a9c1cf95040109261248d9ea5bf176496f4343a35e0d0a7d9cfb301554e062b4813d01d54dfe3cb9160819b0334778532582824c92334c5d90cd14df611f803526f7159c5ec5379848e1942122c2451de543f622b90fca417139c2ad920b24894dde0a28fea91db36844768f04973315fc5cc537580223b9295cd3411ddd3f162ce82dc8a6b14d46da46778cee310a60dd2b922c120a67e28c1b036620a282ac14520a94d9e0208614a6cb225c9395357802230fa9a9c4f908954d362e69118a6931b945034ae38066496244cc4fb21d1147e44c851f0a35238e01982dc91331b4c57188e286070c0c17e81a911314cfe46e8cfa9acf15b42b18d66a0571764815533b9d46148475043678dd645ec1b34ad595aa3bc41e68ee2a6631c9c4e95321a2a6149a98ec56d0ac63e0a24ac6f109294c662b685631db54c4e08480c3029a22da987d30f087e3f4246ac6d30ad249a440288f30ec22352987c14b018643b44aa4df382da37ca983c1511fd537ce6f991511dad180e125860291c71b4c47152f78dfe1b3c4e14c0d8296030c27e8c0ca393472444a4ad587922b527d4d1c71f52112a432c13f0266316218fcb3b105e0c7c432511981124462814c42520514b8601b84250ca12cd659a80968dc7190412a86e322dd0dce27d837314453a2e1ca8e8aa5bf096c3075193a326100a6eecddd22c54b662b08a4d116611ba963d13322c14af60848b3aa573212440152b38d9e159c90591f490db169c367856724150ca6194886c86831b141a0451789ce156c28b52b184a60d82956cd830ac23622954c03114e94a5637790d4a51742ec05b515789de455a944c23312ed27c631f89f0a4fb089456f527787960a72895d12b22c12d360a08b4ca4df196c2804c138936304a462c6fd07962312817c6db205d4926271891d09c1305e3bc88db900a17e2439c0c3182d14c60a18872894b1bac229928b04761294298844511b5276e0be8463026e41f20dcc9a523dd06de0db81c1037a06e44ed491d8d162472923c16522aa13d40735235900a2f42418c6d31061489e21286fc85ab3cbc0088db281cf030c0208307024a13f40d88b0b01ce1a3c16a80d2a42b1c9c39589d493db14cc0bb89eca41b114c96b8b50a23f447c7e64beb863a4442145cd43051524ce8119357076d1c6e4998beb0e351cfe3f7812f0e7d1fbe3f78ddea40f01848bc826705d210828f8c227044a3aba8f5c3e70ea5133606d84cd01a522fe09e88be957300cc55c51e390363bd28ecc2f105fa0fe28e2c699267542fe3aa8d30953700dc85f4a499df62a6c8ec8a48a37b3b9c1348da290f3111443c435d8c860d72338c5730ce119de1168c9086330c6433b51b9806e101a8b2c571260d2cee0208b3a8e1f1d443875147806647c289ac061248d442e278931292ff10fc4bf41ff807207fa5f6c44117d92c462298b109f9b11749a34ac9806a4d9a011c1b500450616281818489d711842754aad820a442a3e0c13f15910fce0be8dde87570eac18d836f07e51e9e3d387c087eb052c0a6814f07ea4a241d58aac9413349c5048ef285130ef41444fb39f663682793cfcd1e4e0f3c7324fcd87960f3472c4d4385da3f321a8c3511a8634d411e8d169ce319fc2d54a3994723d3c2b68e70917f05dc83e43018d3a0bf4180869b117d21162b488448f07089c3c1510f811a43ee27c913494eb08942148a7485f70bbc17d46b9831e1ae2847c5672631241684789048543116c150507f802e12ac20d4afd83e241fa4c7ceff04863bc24a3c22712ed203e57e844f08210e1e06c83870d05121e12382f704d200044a342059846208c6444203840a080c3ac447389f6263a07ac47301ea203c2435053a0a614fa875c0ef0c194356249852aa153478c04b50a1a1121082842c6810cc102de85080b6a0df1a741098304a0bb18d41098638a05b00d41248094a037113c207484588be21142374fc1847e349a7d9cee504d23c224cbc9e3132e34ba4f1c99713c53eb694a9244906313a409c824b1062145a6a0d21720dd31462119060982b173c41d4bfd806e4882248c6f309212816240840889234a0c2488a0483c3065c0f04be38b26303a5ecc45f21092f065478a910e6229c25dbc493256120ae21885b310552ec68c4927897574624910435989020d625d3cf950b9e1e3c0078fa69733407c07c92c6972f1a7c34e841897234acc5dc4b8d847e19425bbc5830c8d2dae402823b10c52cf6320916e96170bbc17581b096071bcc5024387870e035257ed0fb1f812b8e21d85ee95bf109c56ec033221d2b6610f80310f052b0621590a8957f115c7e848e58d6e2392557c23b20352076308860f0d92164c40e4a9f806e1bcc941860b04764172526c3cb047a0a6220fc7031c4e189c21d85b10a72128c20f467189de19c2513c45f015244cc46b462f884a18ba512c2570145288e27d81249013)) (q (ReplayFast.packedGroup 6 0x2b042238c3e82c72b0446f8163251a10ac01a839708b6256c5c682171b5d0e5e112842b088e08cc4b6839707be10b473843dfa1b641849c54397844a0e5ca0389770ad2159c31f8d88872f00d42f280811b662c1c6be91490ef61fc4806880f1b5d058e21588df158200d42f280810bb219048e3816308b6156c18e895b22c21f2c024880504761de43ee8da1089e40748688d6a82c71904112842b11be00d422385d902c601248e190470ede08ec7ca838d04ce18dc2da930c82c7089446f8ac1006a179404083971b5a2aa47388163205a1f749c6842d0915058e2ec8641238e1794040877b0ee6058c023880f0ace17940408dd7085a106c20e85b307bd2aa66d682251ce2113c2ec8641238e00d42f2808115521f7404a823b203a43446b94aa9889e176432091c7044a10ac2f280810ef61df43bc87731f6a20140b1846b001a10d47c7823b167a407436490d1155235ce4078d729f1f190401a85d91f1e164c80e860b04aa1b24554901102824e32738cdc3085615e425691971ae20c2c10a877902da20145eb86fd1b9136b62ec8641238e17940408dad0ad239c26d6c5d90c82471c2f280811b5a39c66c0880f1b0536b63208225085600d42ec9149027a457c3bd8779086a1dcc402901102c61bf4364800d008e36b42278b3d0c1608ec8634dad9b86372425685770e1a400450391db1ce21d221cbc2250856237c5608035201a167482687f50fe241c456e800d0f6e201c096813d028208ec0fd86fd058a35ec9d083970dda36b226bc0f309ae09c2a02c57912e12b0646f8447282650342ad845b1256237c01a85e5010217644ad9409085650143e5846b229a08ec44d8805100e1de43b987dd01262b0409680f11c8e3b946fc80451fc24f5c061844f21a2034ca0ac37717710f7e25584b107bd503646f8447281a504e0b9917904ce22f46474215826e13a410a540d844a10ac46f844702e608cca07842b22f2099c45e8eeb1dca08942ce907115ba04dc44d924d1bf1237e46f8d2a8a73128c29c48dfa81a111ca05842b044a05cc11988df281e349aa08c0610c0e28c4316890ea81f10b44b648df963e15a4680885711bd01e60ac8078a81b111ca06940b08560894119896d251a25dc31f8cef0ace2c7c2168ce4a81b502ca06940f006229d466f540fa51a3392a06d40b0bb219048e385e501025034946880f19d15036a05842b2816458440387730062089483fd1c319bd203e464842d002e007c40749f388be3e543ea89f323ad1b8e09c88488917113c2ec8641238e0954371901d219e16842d1848b20fe27faa05c447184950262158b8ca80f49e43cb88e0a80b0c740238860a807451c1855401809222fa895c17d0ab62d6a00ac42707fa00c402480870ab645845ad8805100e05fc0c0866d0ee648a420391c30906088c10d81ef00290c760b1842b225508c618e8230a6cb38fc4d292fb88b64b82901c03708b6156c97d80ea943f287c8d24467807216742334c81807632020d6c1ad0161237e2128a670fe2237c69642b3856649e25cec4251f8a480c6ca8d691b1e116c2b18b9ca407109401c859d2052088416e87f526ca3be25cec17117393f162128d8d1f8a36ca8dac7ab0f521e6c7ca91b4973b480c5ce4e6d884a3fc446b8e6d1bcd4ffe218841aa3ab10949ff91d51ad14ffe212812f23fa41c454d87790b3a20141c18d9aa7fb00dc6bc8ddf20521fdc3c09279269635f43e98d7ea5bb114c2ec86f325b94fee005907ca7f308fc5ec4fc580723f12223c05b088d4fde01c895aa7eb109416e537f8422108297ed37f21a5256e21292fd20511b6e4ad923283fb164c0fe447d8c7e176422593c90c161b6c23e850108f63a429f6ccdd19ca33a467792e78072167421292e705414b7601b845f084a4fb496e92f0a1b7167483090db20e14fce9138d9aa7e3226c6c782431b194fbe0a080eaa7db00dc212926ca7d7109422f93e9806e40be2ce92f09d6f226c75682431d6d0f7e5cb89650c7e160c1ef902f0e1d0d761ae8ceea7cf1dec3f89028922f156c2738917248940162179005124a25947cf4a9ba05621d42c9823b15354f9611281fe976f1bcc5db53e38bb225fc22553e1828204dc6b746a382721a8a9efc59326452ade2b28ab6a7bb04e467b53db84b24a0a1f9c17707e50d6622986f325ae0d643054f9b8afe0ae42e58105092e1bac7cd53d9893a0b4406c53d7831614c29eac0c30286415a7d4d0fb1f514f4e1e7856b03954f463ee91491bbd4f3e0be8328a79b057483650ad827a49fc3bf877d112e1eb41e78299215a072a9e5c23f1d394f2698a93c688fb14042c7847d00554f1e33385010cb616aa9e2c6af0442308a9e1c0c501861402433c08f10cd2bde57b8636a4df1adc93786f8a1a3023c868844aa78308844bb506b9dea2b548358e5aa7734ee464a53bf8b3a1c129dec23d1d394eee22b8041013d4ee611382251d551abe11386aea76f4edc69a470580661c1420353b79f82345a9dac24f1ded4ece8608ccea52b15f494a51b798aa04dc8db53b1826e31529d7c4530bb221d457690d6a75b17740f853aba6f2326a9d4d2571dc54e9e9718e0ea153091c85453a59dfa050478d53a3827a04ec7a653a19b7604dc9c6539f84863bf29cec0111b512bf657e866aa7372b549ccc3f713594b5e22992d6a72f) (q (ReplayFast.packedGroup 6 0x1ca2357c03508b6194415fc23f191d0926066803502c62c5c05585e50102111c32087d304921abc99582bf0fa62c5c04a8777042e311462d920919591abe2ec91c70a4213bc0138495004a0ecc64985a30b42147657e86e10d8d0afe3e98c49265649b2124c7d3006a4fac8148c3918861fdc3c0934a819b058c0558453088e023449590d702e6148427984f1019a092422d85e501022e344bf8ca08493058c223817301560234290845321ae13cc27882bf019b24ac2f28081194e41844bf8cb6815710ac055845b02c62c5c0668031088e092428e8ac104661abc4b6842d15752b0628e82490156058c06685d90c82471c22d8b17006217940408225157627c456082a1100e1dcc83f4ac199de40c467e4abb99ca40c467a451d8492033455d816308a6435c27884f30bca02040b9892b011a176411d93b7219e2e4481e851d0b6647e400e85909577058c49585e50102114c86b84f309e225fc22380cd015609240b986af046634d41ef8d4f05422226405889715ce0a5a1efc63f12ed0926055845b164502ae21583df019a058c22380ab04661abc43b8248815717940408641044a337c22f80490062470c3b78f950156099c24a8d2c87bf03340b1808d049314846964185a3ee233a066c163088e061412480cd046610ac22d84530bca02042ec83df044a2b04a0488770476226c22586f3251a36bc5838b90819b10ac0b18185088e092422985e50102176411980cd044a21dc225852109e613c4444823f17962aea444c2251582222422f859310d2370a066c447046600c40668a7520c236ca066c521134221dc10f80cc8493058c0c282490856116c22990d70bca020449583df28122b0411d889b0de62e447724ac180621942554c45325bd09260b1845321ae13c4279808d0a421794040892b030a17641248abb08562aa255dc23b047e226c79790cf26112aa60b18185011a14848f882491112164c4348f0492ff433c4344249811a148421390611dd506160b9818508561f4c946845b0062092432841858bca02040b98641030a148400f80270b262a743e9822511124a341244889a08a411a24ac521004a17648e38453222618dc38985b3092a2bf2013c521004e00942ec91c708a6182c37886e111122bf246fc049015205b48b241858fa63be4215902d0ef61dcc01882252386369a0b1c44702c631f40b181851d3d22fe402877923f906160b181851a21218622f8049005e22fc2ad842723f607f69088803270649620c2c163088e06140fe88df10c2116c2159161229a20143bc830b12fe495c6c5486184662644554822724ae25dc31f8860955326442f2808116e618ca4c8ceaf24ae365246fc1fd030a058c223842b11be116c8b0914d100a08cc3bc830b12fe089ca08842d1d3525fe75493871c69237e750917904ce237c23888050ef221c4185812d25e5237e49585e5010215a431988a310ae2692319c80f1d5107f60c2802f02c61794040864102e607f422d855b085645843e588051006201c11d87791f2a1dcc1858633071a440c8e146338bb219048e38d911ad2113c868901c83fb058c0c2863303f9218621585d91b22366c22786fd1f4a20144c88d688c6718cc21581730bb219048e3802f0bca0204245845f229a1794040880f095a38e476285790ace465c07581371bd518ce33482670e1a05cc2ec8641238e1794040848b071a1e143bc88cf04762182245c80f1b2107f60b18ea0830b058c02984270916061422d914d03fa18cc6c542b3a752363a0fec427005e06148b088050cda101c2c9922909021de44388141025a0c2c22d855b0f96453411d853305664d9490181fd1d310ace71a8de71dc607f6082818b0a623f84a0a80d6830b111c0c28ea1046607f411d80530bca02042ec82b30c7e1c348e3886192fe0a8a159c427143e0acc319c427005e117c92b89bb24b24b345b88200856736346cd8d79044e159ca0241fd919e04ac3bc8aff100a0acc9f94185884e00bc2f280811d42218411d917900c212b442b84210c5a18cc16d93d1030a1df43bc90711f6a20142c981fd22b64a4a430d17904fe099c0d38061084e233c45191cb0ef2120440284ad0802489c210906f1de2042c8e291948917058c2ec8641088e05cc6c5845f259a0e3413386370b6a04ac11d930c82570124213802f20b604ac82342b38e1a4e5c2d98427005e179404088cf0ef61fc4256820f0aee101c800865d0cd6164c9a44163888e058c64b928d11be0acc1ef845b281208942158163088e122c119940f1e59122e0b181731b490f7e21582bf88b64fa2159d28d11be058c22382b30856089411982bf1b6241844b6842d1b810afe46f816322f2099c45e8ee885670acc2ec8641238e179404082bf02e6203c6e042bf82e63732159d04d008e21846d2416391be111c5608163057e08cc1ef82b3191d0f7e2f28081072e4fac2458423172e0f7c110937d12b625dc31f8cbb101e1e8a4adc03527f1122e22f85e501022e3455d83df994e203c6504397806a17940408aa31882312493c877b0fe240a44078c44857f058c46f80350bca020422385d90c82471c1cb83df0ab6256c649844f091608ec307916f21a21b249d882be891700d45ec43df87be176432091c70bca020464c880f19250f7e2ce842520e241dc09b8c55193244fc634439782c6) (ReplayFast.packedGroup 6 0xc7a0fac031084e0924159906324b207d218fc12b063b08ec781842b251a37246d788c51b710ace21380310b3a21bc978855b0ace117c6eb412b8082052c0514121888e033400e82330c7e006404584571f5e13ec08e812b03d503fe0908612804b24ac030802501fd07ae2c283f7044a0acc5168ad51e4e39e2095c019023a007431f808b08ae3ebc27d8031084e04ac2c9886f25e204541ca845b1d0904ae00c808b08ae3ebc00e863f09fe04845dc9009063d048611d8248804b13fc27d93c300821a3c7e38211130d007600c801d063a048400c808b08ae3ebc2ec91c70bca020400e8593019a009c012812d088e0f5c2c3812b0c120282095c4570bb208cc308823b24fa2bdc1128e9112ca12f425b850b1e05048600c801d063a0064030808b08ae3ebc2ec91c70bca020407fc3d72476476c25b84c31675007600c85e50102033401380250bb2471c04584571f5e2a1c00e81eb07ae1a1c18f401d8bb20064543812d0116115c7d784fb019a17940408447023a007437286890b0a0fdc1198225145e28dc514835b1cd100962ec91c70032022c22b8faf09f6033427285e5010203fc3078aa50b261a1436483d70b0e18dc13381210256009493e899d03eb36ec11e8db08243018491d91db096e0c7a07fc5d9238e006404584571f5e13ec06685e50102111c09081f50466182407f85b307ae0c76346868b105d03fe04580ff0c6a2bdc38d82ed1d22259425e84c10ea60fc40a285bc83eb048400c85d9238e022c22b8faf09f603342f28081088e2a1c0f583d70dca1a2411d823313ea05142c2824903ea0ace08a8a391cf107d64cd897103ea26fa124c59d24f907ae2d9859103d62bda090c0190116115c7d780cd0bca020422385d902420924304801d0d1208cc4fa401da38e0f5c2d98591003a0272124c0190116115c7d78121047617640668447150e08cc124906313cd0926215824882430484420424989f6164c018824922c220143d9822503f20c72124d1f113cd033600c8447019a1794040906d0116176432091c708ae095c7d78aa50d6e183c34286f927c609249e3808b08ae3ebc2f280810bb219048e38257154a1adc30786850df24f8c280847902c5092609684570c1e13942f2808121a20514649860f0b2600e41248cc727ea31ca124c20d084a2072106c5691f15033600c906d025a006404584571f5e179404085d90c82471c12b8aa50d6e183c34286f927c605cc36480cd0256064e28084792792058e216920e825717648e385e5010243441eb85870c6e099c095845f032504ae6e08dc30856202428b40cd8bca020404585d90c82471c22b82571f5e2a9435b860f0d0a1be49f183ff278e115c2ec864104ae183c2c98031084e101c3f68f950bca020404591c71f5e2a94342817309ca0f5c2c3863704ce00941c68da4804b109c364919309020c7a00cc02500323a72055c047084100a62d98634804f10b401340258032009410b8f00804f113c2ec91c7011e4344828860b0822103400b8687083a16cc1eb4025803234a4012844700323252012c025003240343fb878124f23b9a012c01902e617ec6d1401981563444055844718fa02ac0b18b170bca020422385d9003208cc0128027005203344c8852110ee089c8f98632819b08ec21585e50102116c236880510061de47ca8871025a033415993090256089c92b887712da364457f840a8257379c5318d8c819b090c09a8de6805310ac01785e5010249b43288aff08b6122c6ca402788a61794040808d1256435c29084f309e2009c11d80290de62e4474d40298bca02044bf8350804f10ac01785e5010225fc6138ec0804b111c0b180ab003208cc2158b170bb20094013863f005208ec06686f325ba218c8ea8d9b100a4ff415093051b29033615982431d2d00a6215802f025619446c6845b044e365443b8520804f10ac2298a9f0566251c6f38d8d026a04ac5579070804b10ac01785e501021764046806112561484012863f004e00a411d93090b2646e4978886f0fee116c98c87811d5e3d2c0dc4029885600bc328845b1d41009e290842b005e114c2f280810bb2009c11d898f019a116c150856125e2461c40280eb0b261204431812d207a16cc2c891db041a00a2066ceaf04863be2013c42b005e233c328877f08b6225c75791f11df249dc76d4025811a148449584530bb22a7c554859323721fdc3c091ef047618449d785b32079006622985e50102176432087d3238e009c1d9823b10ea2cf480e86f10dc24d0c06685a1219e09244a0848f004a00644ff847f082e03fc94243b38bb219048e385e5010205cc46787770ef23e5440283b3019a12541c682670c6e16cc12480190b19125621585e50102365415089f11b350ece01385e5010205cc3208b171b2237ac1c68a6304ce1254760402782e61f4c320842b162e114c2ec83ff004e08ec59e901d0de2164c2d591b920e2161c3f686371f2a099c1c68d69026a363a013c5e5010205cc3e9864108562c5c467812b0ef61de46b48d8f0fe2201409a91b91536164c6cd8027054236521cbc17702762ada15fc3cb0ac2231a124c4530bb23ebc81f85a3128103363e986410bb214842778027092a00942d185a107661472055c0ab2816111c066842302c602ac2128883192503360558447019a09243578397057e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3a5c1138249023640e474d411b88b6176459085e50102009c2158e9700c200cc08d92f1101620342c988970f5e40ac152890f1632290a152ce991bca3a9c719856106190926045933a81c7006400e839105660064045801d088e1794040802701c608cc2908c9104420b444bb863f0492088411e82a5196e0afc65d42b38032007422385e50102009c0718c8e854b2c8c22d8c9881c7006400e839101c50a0e20e8203896e1082071c44700321794040801d004e08cc101842b044a006404585d9003a2c842f28081004e00c429082d10506038c0f48ef312ee18fc15991c30ede37f41528f048567370c15f8dc8850710ac112803105060aca168c01920720072159cdaf154e117c5204283806229d46ce42038856006400e90390032022c00e8061088e179404080270466148411280e31dca07a44a3890f12ce25b4300862d0b72130421041e9847a3bca071c2250062167456f92f108b63be411e8eea804f022c22b8faf0a4217643208257167a471c43a903d0b662bb200ec019062e0072012c6c5067d007600e844718fa007474f801d004e006401285e5010203fc9dd842b0116115c7d7907b09ca179404085d904760c0407181e9044e203c2158203118a366c0f58ec48407363c75a81eb806626a20f4cee31b1a07ac6f34027803a111c63e801d004a006490d85e5010204842ec8457011643ec7d780ff088e08cc013831f034e24ac27b8f5b0b6a16cc316866b016a152c0fa40279d3e08ec2158e97044e009c71b88c51c89009e2b48ad5004d0096012801d088e31f20b1c48102c5009610b802527760062012c44700320074141823b004a3afc75690651da200cc4d4845b1b26222408d4025804a006411d801d050610ac04584571f5e0104168831d02ae0d049e483b3140e07a42ad85671db507a6215847110160cbc44b80b927860acc3568e9b085611c44018f95009247b404388050cda203440383fd006621bc4c084030ebe080c4d4859509062dc40f4434182ae115c020823b0856022c7d785e50102176406183d70c7e0cbc92286fd1db50cbe21588051016201c33688970ee60acc02489011d350ace6c68d8f0566366a18ed18b157e35e471f812d1836377a168c569157e0b445ce8033135239b2168c42b1d523ad411386da804b006404584571f5e1794040802506b50ace11392768507022c22b8faf04ae407409593c883ff15a42ff401d80320c5c00e40ff88ae1764045844b21f6190412b91c7075903360248e14802b44ac00a40278856231a00ec0ff004e033400e85e501021764180880e81c718fc141401d804e12b47488447019a007407f801908ae41ec1ef823301163ebc27b90fb09ca179404085d906020d0464b838901c607fc2bc809f01f20acc2118ff31fb613842d986810cd50ace11e8221118a327a0ffc3df07ee07fc124c425192507fe11e822112d223144b58cbb068e07fa071cc571882038c0f5cef102724aca07fc0270872111c066801d004e03fc64b85e5010204842238f5b0b62485c21181eb047a088446284671975048631f812083eb127420083050d4e0b4408584dd065e250c06b41eba436111c6508c6b007216742b4886e81ff486c6578c6d0ad22c7c21c8cac804f085c22380cd003a0064013808b08ae3ebc9e48c9705660f7c0fa81eb0466325c12487a301fd092631f93911476156c2ce8cb683eb111c00e80cd04920c72013c5e50102006420581f5004d102e22380cd003a092422380cd003a0acc1ef8019063a102c3d180ff163e32d207fc0ff047a10341e5829d112e202c237924508be3122206ccbb27ee334a205c5d90c7e022c22b8faf0bca02041eb43df98862ca465643d7a38e051402080c3020a1a3c82b83d705da16cc57b431d888e0334119801d07be0c721f8c06108150ace10b8447019a007412482b30032022c22b8faf2792111c066823300c200742ec83f10f4649bc543917912e218b4205c607097a108218ec7a3063a0fdc2c28ad514590fc6045845700c2010423e431d98e631bc9fb8c74856700642f280810116115c0128fae849341940f5c22101ff32849fb8ca681c7109465040258296009204fc1990e2a155200ec0cd03d603fc2f280810bb20c04407801905664eec30280cd003a07ac07f84ad0032022c22b8faf0682111c159863f044a08cc02085d9013e038c0ab82490145038e1fb896912f625ac4b88733069a3bfa04fc0410062115c04585590af215142a183f7013e12344b7896b12fa255c18e842309a2134c0718ad5242a26044bc866f12890eb69f1831e850717648e3808b08ae3ebc27b90fb0cd21c3431a905d0b660a0c33583ad0dca1d2c33f8a86871319a41c48bd681ff085c07f42498476092418e43b38d6e49bc28093c30dca11e47f7435b88ae022c2e1804106b507ae10b82b30c7e111c06680190116115c7d782331256179404085c307ee03fc0d3910f09ee3d6c2da85b30c5a4a2c33582d102161a9c19740ff856618fc06680190b86111c04584571f5e007411985d9279207ac93780fe86b701840598841035a163c7ff42b3819a111c159431f8c1e227455242b3846608944bb41218032022c22b85d90e1a4e5c2d98fa90dca2a1c33f914e803b007400c812103eb08e430090028243007431f80190116115c7d784fb019a111c09081f5044a) (ReplayFast.packedGroup 6 0x15c0ed80f7003209ac7758da708ba1c8400c82691d4208fc93c8bb10efe225c5268299234e1ccc379828714bd09ae7af8ed91652375207bc56108b603dc135828d05250ade54983b114e10a4e5d88cde851b2ca42b0845b1762349a135c01900ae076c149845304d63384381845b0ac21c8423788030faa4684679857f1526081c96d426b81ee006402b81db05261c0c2b08d9d006a114c390828c81ef006402b872103b60a4c381845b0ac206d415b830919ba03dc134846f1016200c42187d504d50c266c5845b0ac211bc40187d51f2a202c42188050ef21c0c2298721003203dc1348fa7109a389c000823b0b9a4a0c30783510b26107c21192f0856f0a4c381856108a61c847548d131b1a00dc146c28d17b10a4e22d85611d4a0c7c2b0829312b62ca46a64293a5ce3cca0edc0570032076c149845d1d420adc6d98ce91b9a159c5d842b79dd634b49be8f1685273d1476c8d651ef64df46ea41db85264b9c0ed42939b16015c39081db06121c0c2b081b500323efc07b426b8862107a07bc9c113a61c7481183b1040e1f244f7839901ee269c4d6834d1326258c4bb8293056e0c3c1e8826b02fe2dc42d7430980324b9c184431f9b6e2ec4676431d97a63d0400a8caa86132ed46908ed51b322e2c4308fbf1915076e2c88019248211bc40287791d36015c9c28d2680af170c02b81db055d0af615e88ce855f15fc414428d8476187c99c41db88a61bcc0b08255154a1e520eac6cf091d064e9a08d1c80af111c02b40ef8ace4fba02bc721051e0b2402b81d5077e064c390801901de076c58f8721084a11c4402880b100e1de433687fb0ee60a349f68d151846348468e8d1b0066470c96a87030d9e170439b428da3de434c8dc823b0b2618343648739051a050476887031da90a3677c87031d75064e77a81931e9e351c2058f510d9e139c2de848e83ab1c8400c81d50c0a0d1a0edc72101de49042378805100e1de4479877303b60abc01a902d051a0c7c65691c31b710abe9f6928d18550a3681682251959076e75a8ec11d7e4c9468b41d580321c8406783890612075417682eb051a0aba02bc01900ae081c1f181db06a5064e64a81931d39076e1f1825500ae00642d040ef8f4616442b085671b9a4aa4768405781de076c02b42df84664ee44bb41db80320ec41eb844f0cc242142d18fdc81df0d1c00c80cf0711015e00c8057068e0ec41eb405781de006434c80cf071227444e9832707b21c9402b82df138103be0778019046618241a383b103b60c744a9906513a20ecc28889b88c1308cc00c80cf0c120e244e883b312ee26e41c090650a22254a304c60d0cfe19841c440ef803209541f1860d262a1c5c1cf867f01dd181610383528bb3270426889b48b7b00bc01b8cb28b57159c2de9011086a16aa2dec02f006e32b43ef886d197116ae2b380ea8b43075499483088b23159c2b08f56876727444e987230e4a273c26489c0852725dc4d6829313250cf601289030679033e38e871705d6195c06741db83b60eca254c5770951163e4958a5483ff140c0ff454b812246da2a2c42711c50d9e2be83668a87024439f4491868a42fa1fac14307e907de0fb849087474c741d14521a746217224ac69f12390bd617a84948a3b023c4394501892e441220fc461083d0aee0438ba6817f0aec05f44ff901e2762279c579226912460b3849089e317944f144e18852199226fc425157912de22e8b588697021c1a5449585fe253a08acef9022a3bd2247c141202111ee1e5834088f31a6c35f866b08f611e426f40ef8cc203ba245cddf02fa3942206c42513650e5602d9018803b00741ca840d262e39f223fc47f1b8639cc0b78e1688ff0fcc6c081711ae10d6e547835b152111f64b28b970549119e0ea8352881b15942ae8e7a872b15b41ca85611d0903be07782b088173d3c2ae8f508807100c2ae85671e6d100e79e85611e690f7e350856317790ece1d989c087af273c4e9872313a10ece4e9872513a10a9684482a4803b007478a43ad88b64b34531434d935a269c1a689d0871326b499889d086b71c8c5494353935a273c39589d2868f27444e7873113590d065358a6506a629e207fc96501fd0cbe01b9010863f0acc77a41a7834e48ac7aa431d92f628cc4bc430d884212f420e4301893a035a074c69f01d1080e03082030c0d0b461688ef484933bfc18082491ac10c060a081351c590b4697593dd1aa10afe3be87ad16350ace215842519590a96852841a849304e467e41f5895a155a0d3c42b084a32ea08dc56318e504562b1855b1ccd03fe98890890835007608a8e8a8033006400e816523150076223801d192a006418b801d1d3a085c223811b01fe00749dc8f010852368c02493be82430fcc6d1411b80c2046c54e8019003a03fc5cf892b088e4ee4119808b08ae3ebc2e1811b21f6069c09084f71eb641ac1fb85b50b6628ac335841703e9046e08d835b0031064e9548da282372afc00c40ff80320c5c00c828f0592022c22b8257167a1adc80e8faf01fe064c00c80e384ae04aa013c8852331007600c8317088e038c63e80190116176400e8b210bca0204013811b01c614842158e97044e0b44124845b054a37ac6c891e514c50a962158227006649646c542499d822b8c6ca411b81c6111c63e80e3003200742f28081004e)) (q (ReplayFast.packedGroup 6 0x4cfc67d803d1616030c82b429395ea0a4a0b4d3db02d209648a98b02861f095c8aa428d87ee2b5453841bd95260adc38e902307621c5c10383cd07860ef453686ad178228540b881bd066a277c3ed84c5099e2054544832515090a2e22d8561004e006402b828b061e0c7c1a3803717aa398c23780eb100a04ec3bc8ee3051a47ba18fc0a50ac200641a3831e83df0184381845b0ac207ba18fc03708b6395414c80eb027604bc9c48e1327be1512187c28b00ae116c2b08019061e3ccc381831e861f116c2b08027003208b418783478e06116c2b0831f80c211bc0f7c80303de2fc43ea82670b6202d42a08420861f39dc5f78cb9005e03ac09d8f49052709540fb428b80ae009c145830f0e06114c22d85610e42006423788050ef247bc11d82928533095401b846f01d62014096866d05310c3e013805705161c0c2b0872100320c3c6d78e5913820c760bb90b2861f116c2b08027061e392c2378803101a3e543ea87af063a36e409d8ab702da237423f431da54246841cb93a719590c3e38184530e420c2600c82550527187c4e9428b88b6158400c8293006e0a2c6db8bd51cc603ac5ec813b047607dc771428b806e116c2b080191caa11bc0758805100604b409d812f0ef219b47ca91ef04760a646df8e1325424b8c14542998daa4a3c581429388b639dc6e38bef08de35240bb8117000204ec5ec8f49051b08ec0fb428b989a32c407bc39702762f6a067ca930762081c0678bc080af009c39085850ac22702013c0571e1e009c5dd8057004e0064145828d01ee3be41e58721051e26b46a18b2e81ef015c14580f70b8634ea07bc05701ee0a2c8a28d2c851b1694696428b80ae009c00c828b1df20a341e582431e0a0a648f7428d9df23c14790828d193208b4775428d884e458c4028e010ef204d4438428b9e9603de02b8f0f004e0a3408e80571a5a015c78280f71df23c5c01b828b08ba03ba07bc0571e2e006402b856701ee3c8422e8bb11d410a3602b8f0f0032009c02b828d0526170c69642939df2024449a82930796090c04b82998efe225c573829885273be41498f211e2e117401b80ee8527024449a8ef91e5e3d5c11686cf0b550a3602b85a51a5a015c07b828d006e0a2c22e8293176203ac6f881371da10a4e2b38f16851b3d5c70b813702b2254a07bc02700ae00643908eeb1e0a3c5c11683e32336159c64c87c901ed0a2e00c8f208447081c175847b2222182a0f7c0610ac21184381880b10062fc442187d50b62389c210843b0a71015e0138721003207bc981805683df1c743e4917e830b0d8c1af8738830308fc0c24057817e015c00c82230302116c2b08ec303de11bc4028779273e47ba111c05708b6158400c85a503b62ec49738d4c84371bcc23788050ef247bc11d842510c5076e00c8ea480af006478980270032158402b81db04364b9c111426b884e1f32111c45b1e663d241169145092232e46a688cf00621ddc3e587d508462eec93184ed1c31086e013805703b60064784821b00323bba10dc45b0ac200648a28d21004e08b400c8c9d084e1d543e641db8032060400c8f091d66076c0f7c5c31a41076e116845b0ac232748fd88050ef24e9443840578032015c0c0d2e71e1103de21385d906a5015e00c80571d661694390801904aa0f8c8cd82b10f92109415088050cda348439091b90b26119c306405780323b0a013c0271e1e009c02b81db01ee060438191bd0e4200642d28ef5079607bc3e4828b14f507be53083b114b5076e0138da3004e03dc0c08e9d159a34a20c0c057004e3b9a07bc027017f0064789402780ae006407b8027017e1dd42d28ef903023bac1e581db1b863654624823d084e087c14e88b322c5076e0ed854d1931076e7608cb7047a26aa0c0cf5f1e8a3b646ea8cd10072109c88040bf804e369c0c0801900ae03dc01380bf04d20a1c4c9418180ae009c77540bf9ebe3d1476c8f7b1baa159c22f846f100e01ec3b98cd1084e2c3a013c0f70ac2116c0ed81810eea169405f80271b3e0f2c237880b112e362c11e829d043e30fa013c5a50eea057c22d856104d207bc237880b1006225c7ca8acb20d205b410d83cb25b20a64629823b004d086e3ba8c9083df48147f340bf80ae367402b80f70302076c0f7877508b6158423788030faa468474b80bf191d07be02b8ee48303076c07b818103de1694381845b0ac211bc40587fb1b3e4a046d241ef8e06116c2b0845704d216940f7846f1016200c3fd8f951fce41a4591845704364a046f7839b1909086e63f8a3d1bd107be134870308b607bc96c82691e8e3eb49228e0f10060e6c7ca8fe7195907be2b08ebf1d6a49143fc92808303015c6ce805701ee076c74b845b0ac20064135846f10061f548d080bf191e28f46fc40bf88b611bc402866d100e00e41fe8087084e01245ad922925e249640c0817f0446086c0f78759172611d405f426b88b6158422b8f2d248a200c7ca87d52342381c1cd8ca100923eca0edc0f703b60c5c15741db81ee015c00c81db1b8e4b9c6cc41db8ac2076c5da845b04d63c24237880b112e169414683cb047a0a7410f807b19390a367a68be1002a01ec658426b9daa4914402880311e60c5c75d86cf0dc6144c6fa84811701076e5da84571e6636dc7598851063903de07b81db1a9633a45948d1c83b7) (ReplayFast.packedGroup 6 0xdc22e81d7025a030c991859325e2109c8408c7482470a3c16482550245049e08c828f0592015c0138019024e078c77c81f71e42088c09d813119f1088e696821b806e447a0fbc3cd0ada352c7af8de1223e3f34017880d196e1ebc116847f1635078e08c825503c604b424b8b0283c7006402b8119004e0a3c164812704aa078c0fb845d0ada0a646964207884e4bc20fbc6d50b2647746b241e397d207da093cd091d1e39cc5ae8ddf08ba049c2ac81691df204d40ebd0d3037b1de40dbc80525a505a622986f304aa0dec5529320824f00dc14c938f01d50466013872101ef161400e89c0817f009c7288057804e1c8402b8127017e03dc08c812107ee1c8456a8ef508a600647898703036e3b9a090c6f3140605a434c8206823306f407b80bf08a6049c02b80270e42006409087030232075c77a83f715aa06dc0f18d36836f1c840db41e39dea04ec3908ad507ee114c00c82b10e420fdc0a789fa83af1bcc96b918f0992078c11d82071a522d9c0eb42078e420bc417e869b07f20e7a0f1d18f25ae1c842648b670de6114c00c861f024647641cf411980ae009c09380bf01ee06f40908d2908c21c0c77381191bfd048600c81211aad06de4d8871d204643bc111412180323cec0908e23079e300c6008721036e08ec9cc81d7a5ae454c1ac41b7879e1c840918ef507ee090c525412388a61bcc96b815525061834885868b20b104865b6872d23f904662b28b6d09da05c430e87a881ef02fc18780bf004e015c09381bd01ee04640908453030d04660908ef5079a159448d811904760ce46948037057e026208cc1211236006477a812308c21c0c1e684530aca1c8430f81e3036e33dc27681710a7e075c41292010f3627ec52881190a460d5c53e41b78e42118438181211dea0f341fe8565003202146ff84530c3e05c40db81d70b9a4804308852313f5078e00c861f14e6480450b81711bfd03de02b8127017e06f401381211dea34a407b8da283af114c30f8a0f13c2148c3088a1b1ff60d5c5084123879a15946ab813b21a61df43d68b1b02da05c446e8e2282431b541bd85db0bba173422987210032095430f828f05921594091870308c204840eb893d07fa06dc59681f683af4b5c9578495117506de276817120a504863908019051e0b24091870306f6176c2ee845304aa187c09092d7255e2e5c0f84121824206ac50c412384aa006460181f6817f049c2b280270e421614091828d024e015c01387210b0a06dc12b87210032115c30f8565266e02fa0dbc1bd024e015c0918ef5079a009c39085850aca006410d856500323dac6ab84e7027e1b3c197412380ae049c01387210b0a081c00c823502461c0c2b282b7079e3b9a091c56500323dac79d84e7062e355c09e81d7234a1b243be87ad16da4f4c0f18e2302da03c40a680c325ea06dc0918371154908d62b287211e563d4c1e7821b8e060ada103c0270e421614093856500ae006412a82070e063dac7a9821b062e355a10dc4e70e06159401b813d1402086c6e5822d1986452c808877d0e4e1eb40a681cb02e2388a10dcfab029a388a103c721056e2a4c1df82070f922f0487582a883af00dc90e41bd80ae3c02093c0271c9a015e0138721003201ac11a828f03ae086c1e780570e0606f42c2812704b20fdc5f28a7a84b34f6c0b490ef05e20bf41fc8a7a824f1614147801907220fdc53d902313de284c093905e80af08d410d83cf03ae0a3c013806b0e42096402b892b02d24e6212cc23504360f3c0eb828f0ac2009c3908019138216141c883f704b2284c92381aa84b305c40bb92471aed086e2b0821b0516086c381802703ae08d42b0806b0e42006414282590b0a0e4414983cb1afe09a42a68c6d086248dc405880310861f5420f4293851e0fdc53d87c914b609a46bd425988ae1c8415b8a9314ba0f2c30f826904b235fa142c28f004e1c8400c8d81169e09a452e858502d20fdc7938a7b0f92296a10dc027003239520ebc235051e009c00c8057050a0f3c0eb82930d7607bc10d42fb88a600dc8f790d3047604b43068aa52521086e35d88050ef20a3c1e781d708b6158400c821b05f60fc400c819485f71c8415b828d14e21c04379918f06b633ec193817107f20ebc50a421ba3de086c9cf4293804e08d4147805700320a141e781d705260bae0f786ba8527116c2b08d4d17623b0a0ebc5610e4200644e089ad05f60fdc1d881d70de60f5c4e98963097e14dc4de428588b61584142829305d60a2c68642eba31206e2149c561051639da142c45b0ac21c84142846f100a1de40dc8d0d19b61c0c13489d30f92264a142cd051b0239dc4d28269050a48da145c1ef246d08d6013828b00ae08d41498e4708a61c8400c8eef07221c0c77183f715aa29ec158c71d204643bc10382eb0c16444418f42938e42006469f8d030e0606f41a38d03063a338211ac05708a6009c3908293066a095c1c886150142005c0a9822d22f221040d6827524020bbc11a82b0866b0a2c1498347064b0064698429380ae0c3c14943099f3a129a149c05708a60a2c013872100320a4c38183091a024c0c38e902321de0ec410382eb0c164444692831f879a0d020dec5610e4206f2184c45306110a4e22d85611a1a33b42378d4902ee203402487af186a0a4c6a283cd156e0734096813101e2))) (q (q (ReplayFast.packedGroup 6 0x20847ca87d516861ebc843804f015a14fc2e981cb00a2460c1d383c680fb000c0d88ef1021a097402184511dce022c03e82930b1a10b46528f89241e12641118db1251a3ab2149cee70ab60b7c215829286e3199c48442df808610b4907808b08a23e2424c822300fa3104043842d241e3e242ad84e70b060e2c655829304663fe451b85b30b7e2a3212ec2df021a06c4778800306e20e7c796838904b90e7e773845b21e50dc608681b105be0dc4772439590820fb444043719dce156c22d84e1191d0b7e03d80038362000c69140cd819a3382001c2df021a0e541b881b11de2111c001439982ee2d6a001c1f707320e7c2168003253632921cfc42d253631aa1ccc39f08b6000c1cc439f9cb239746358037084e0c72001c13d0ac6116c95380eb241617ac0014381a46e1e5c8b542df821a0e541b881b11de20cbc16f832f070234e216fc1b105be04341ca845b073e32944f481ae873f0e04778439b885a05640228105093622e420984e300423d6420e4399887a3cb218ec59725fd0b7e086839506e206c41648ef107320b7c6de8c11085e34e467084e70ab6021c57083e70b060c744978be71a7d0b7e1cc82c91a6a0044670808700b62b841f3858308620c7469f85cf073647a426582de873734d41fe8d39084a12221ccc39905be47a402d84ca8733409c164808507ce116c2c184310ea20c7421e8f331e5a139c2ad838a872f041493a439583623b9a1b8c1b11a463f541304059884e0162110cfd509ce156c17d41b1844206c41b88f0684bb0974521438b925e2f9a158d2a310b504864218120851b04bc6f08e0e83d748243bb91c0836300441468da903620a3415881eb19350b0e01982c28713125c8f44387800240da0d8c28d1e2103ee46c84fd01f606c21c0c5830ab627021bdcb3710050ac61588f1106e30a341108e9b07f6271a1b1c45b1f710d7e3c280ac851b088414643598b060d621adc46305310d660a181de8683120448b4221888e088218ec05b083620ac255831c853300bca004293885a160c53f4221844208cc8e7897684cb087c91940038006001c1a1422195de0a4c14c810d06820994110828b186d0886446889108b610b41458c210ac61aec4e08805100615f43ea8c2f09ce08848d79263186a173460e817713e50996086829906820994123845b085a26d42158c7b0ac64a9c5d58ccd005a1632132c247131601ac216826505160d64434857d252a1bbc2c989c1025a0e04387856305f231e21acc45b02362ec463392a719090d469538c688237156c08d434186820d4469943538b3244321a8c3410532043464f845b005e10ac9bc434d91761b4405a434782b222e21a0c10d05320d0424991e904ca47344c543418b0610b41a08247008a041424d84e308263d6420e8021070e262a1a0c233278a28c451b855b085630ba19ac42b188d0cbe2c0816107ce0b7c82591e8864f08cc4b342b5885a160c0ec849b020a259422084e3124e1aa4152422392560ad4111431f844e4a2218ec6df0e1d0bee0a08fb716990b7e2c086ef23d50afe32d8af88447018445d8607099612d425d85870446492203ec4511ab623c4802807c856f10cc9178feb0086022c02a890b158e3e7c065820885330b7c149c49b007e10bc209900513450966273813d0abe46ca110c5cf11221aca06ec0f101b9048e017921c821b3bac787810d024608847ae8259199d0886091810d04420a62091cf0f021a10b44da842b19310436091807b1e3e043478782931a590436091807b02463c7c01f92a5021a10cc6d3839504be13c41c588cd147e3e441348ea1175e3c8c79085990b0625944158a590cb240cc9244259802200cc4d48dd28247048c12c429987f608cc14c8a3a8247048c78782b11e090a662cc85971d810966119822112ed048e5778122844347c41108c8682473c7c787812305320adc6a5825915f630c215bc24712ba32dc92b88a315ce370a14cc1231e1e0a646a582b1884a10c44da42999e1e048c149c95d1e090a362cb8bde82473c3c091842d136a10ac11993c1190d0a2e216929a839b091c113842b1146459c82341239e1e36f4802828b124a086469682470246121c74781cd1ef50a2e21986070936214c44792ba850b24c477c42599a960044674423584d2222a111c6b7096a1d2435e8479089507de2be9334839b091c091845f254d048e6e68dd51b0633a422e92a68243173c13484650dee121c2dd8622819f1c8406740bf85ea407a02bc0571e1e1c8401381190246073405f81212735073605f81190246009c39085850ada1c8418b828c8233015c7878057039a006479081191df23c1469681e38276086a08cc01900ae073479081190de6078c7e688050ef219b417d8d2c83c7015c78241cd804e048c02b80191a123a3c72f8e73134a049e22e92e08247046418780571e1e046402b80270032049c0f1856d02463be41e6823503ee088c096813b01864c8c46e816d0b26117477c83cd0ada3f3440687af039a03c41038c31045a00f45859056840f00cc103422380ae078c00c8119024e048c77c82350ada0f3411181f79df2359401b813b01261df43d681f6846b0f342b68d4b1ebe3f3440687af03ef3b7458d4123851e0b241bd86d525ae048c2ee85db092a1a74957841883c7049c08c8057004e00646848e8f1ce6) (ReplayFast.packedGroup 6 0xd3e185802f08ba0d3c9c082171b090d3e017845d2702085c0178b6116be10ac93583f924b10c2e1858617059210b40cc834f19be173c2f286171a5a021c208c3430856106c5bb8912869f0b2430b81990b9e1174017844f223a0d3a0ccc42d119212b42bc8ff3172e005c03290210b6e1044331843f01ca153c0cc871924ca03e4456444f836a113c5d48bad0811113e216848f009200bc04285cf0ab62f64126844f0b0610ac20d448f805e17941f1845d0c2e1c849bd85a70c8e08ec4018f9510aa099c154821924b50d3e6ca855b01d604dc1a78d68889f3b6c4ed834f1bed0c2e185847b19bd0c2e10b830a84e3113c2168270861711741bd926b100a1de4185834f1ae90dee9468ea2869f030c1a3421587c6062c977805f01f21ff401092aa83f707ec1a7901482ff02fc0bf8215091e126472a8569085a10e424a83b1267a139c1bd8bd0893308541eb8e54892b10b421c8d650763181c030808d08a2010c907809d04220ec2247c17302fd119e365920a869b156c22d87770ef21f54402834c842b05cc10a82c11a610856215921b10822eec0b683a50ef220148b08ed91c5e089410a43a5861638120bfc0bf02fe119a1b8c42b092210242ad84e70d2d09c65cb84fe82ff123c1b8802f0092117c0da842b160a4a348df8491100649642ad84e71f2a08741148697015205fc1d282710f7e2da43b641fd885600bc22f856703fa1bf204fc09f085a2e5a248c02f0092117c2158b05237e201440189bb24b21de47ca821d061602a41d280df0f4d123e577847ba51a344220dc55b22c2243420d4467817e0dc457782c908f6119c00c8ceb0856006458a809f1ba645844028779008a041424d830b1f7a35d223dc47b19da10ac3148d9885f7093c17d435d8d921b2c1ae447b99be0b242168b97013e00bc6d3845b0ab603ac09b8045020a126c7de8d6a813f10b44b28579095a3fcc04f85b301f24e547ed437195de0dc423d8bb5091e34345b28409805e012422f842b08122c12247c45f247e34c2243c4ad0aee136223dcaef06e211ec243802f0092117c2158b05237e495440189bb045208747ca80a9074a037c26b448788be48fa23dcd01085644c40b685690a0610ac216929b1366190c2c284ad1fe618ac2ab843f03b10dc6577837088f3093c66f43719af60f5c66f42bf88a2022c2168f89241e2e5c15f868b1ff20fdc1b84467842e376221ec42d11923e2420ecff300ca40821fbc42d241e3e24228808b1fe643ec4ee43f19f12277490743ed9b0a00646c3433989f6303205fc0bf1925047623a88ba817f0fdc1f882c9083a103408e80bf1bfa3bcc21e8339023e3c1219cc6d30b9e04e422e851710320ce448c40bf823a4f34928815d002e1ff489d8dfd17363c1c78284e9017e173c2ad883f0e060fb4785443d8b863c1a20ec3f707e210f420e84671c9511d603084b1095a06b2233d3671bfa2d5c783441d9c960fc41fb843d083a368221ec43d01c63c1a21ed3631d36236c3b086031de50fde1fb8c92885f0864943441f89ce2d0a1fbc3f7081910767ef8dfc883746bc402441980323c1a1f8cd2719260fc4206ce9b251a36821f8c3f7081a0fc41fb440d8bf220143bc830b1c962eec6fe440b82820f2a204d25507f326ec9c1880287ef05cc784434da2c2108c1a643f188ba48fa1ebd14b0ef248d21e8d1330bf10f2e60b8870878f006478443c3a1961d8c56540f785be03da1d9c13f0abe0eca1dfc4fb13990ece0bb890521e10ec6065802a875b49b4328839988ba36da03dc45b00f50e2e1218938871322f4761432f848e1022180c45f248a139c15d880285bf193c00c864c85a7117c22d8ce88527165c437426187c20f64182425d826e0de400293fa846304e44aa412182421dfa0e8c8e722da07442928928822f1114086c4a9120d01f6169830080f7117c98f403b822e4912001c00303620434778807d007640e408681b11de2000c03e803b00f6398414c825d195100ee03d8e611e7e2bbc79c85351e620a64654803b1c1a034e2128ff0807700ec04592bb0212052c06182090462034a03dc07b207201ec79c853507121dd46548b75075a383203dcf3f00f62bbc111cca91e722f345e785351e620054758407d821a06c40018f391de234f403e8e6104c20a4c6548ff71c1a0a642be84931656088a14ccf390ac614d41cc8f3085273ce473085631b7a3cc42be8431081909860d880031e7234f403e8e61021a158c22d8f3f09ce111c654914b229a0a643bb8423166e36d203ec00303623bc403e832f04472924130407d821a06c4778800300fa3ce479f855b204e32a479c842d0b0610ac4d9407d9e723cfc2ad81b51a7a2f345e785351e6204142c18fbf1952109c5ad8ab500dd000e0018aef0362000c111807d1f923cb203ec10d03623bc4001807d04463b9c16f801107160a4a1d3c5631b620e64652438b802204340d88ef1000601f41118ee705be09741c5439f8946016a1c5c3631b610b7e72e8e5908b6097485a8c6a84bb10c42be816503ee042447586830595088e0d89375021a06c403e8ee7044609741498daf194205dc21591308527116c1b190b51881097622d843104ba36bc94b911684bb0d8c7e242239cb24fdc71a405b80b64ffa028c4630abe139c91680511032173c5a1405182ee139c916813f1032)) (q (ReplayFast.packedGroup 6 0x3f5c2bf845f22d20f8c92e416981d602a401d8f6502d106be72992a11e3d05a60b48da50812393a0b4cf651b4a006478c802f1fae08ec9da83e3070103ae01d828b1a4d02a601d82c901520aa46938f031e1224ac20d81af071a03ac0b4828d08220f2c20ed2af231e2b5c96b4411805e3fdc097911f1ec10f2e70b82eb1c350a3622e8e731cf207bc93541698c8a15f40b440eb88a61174495802f011a392c14684f50192112c2ed85dd20b207c43789097151604b42ac80ea851b0a341e5438d88a610420d7c41d035e392c0118f5d05d60e320d7c45d005e06bc0118f5d1df6158c09d80ea835f39d4732824f035d107622e8061153a3d6c1f8846d0b621c0440588430c42173c783441b93060fa454c4411811a13bc9a9844b0bb615c425681f1242621e2154c0a91a4e0aa46d0840b9c961026215819087e315c4930438d83ee3d8a154c0a91e1200ec0548f031a4e0eac2158da122c6200c7ca802f08ba194411d925904320e3413383f107c6497415485810c8d0fc622e8a090ca10eae2bf8f4b105102a620880a887271174075437d9176108c97292068557008c69842718c8a4daa054c03b0556266405482c904e23c620c8cb9523a502a605489991b4902a64cc804908be0df416483931daa1d943bb87791f2a2014054816d069e3a2486693471c5606447bf4393813e0e4c2118e9f0b9e012422f802f0eca09343bf877717b2210c7ca85591d290e4e8b18ac9172a38f21bec9991a550aae01d82ab06f90cd6226849f10d2488c29742ab9eca369469582ab066a08ec2f28647085601240179259220645c219ac02f0eae2f62155c2ab1a5600bc1f2833504760e0621591bf085e496219ac07b035d0aae695802f066a0aac6dd8dcf123e093c60a42ab9a5601ec2f2864708560124017917124aa1944133821904760aaa19acd2b070236ec6e7824f066a4da21c0cd2b00f610ac017846d137619444028803172a03c412787791f2a399c77c88710e760fbc2c1812d24310df610b8f651e310ad681186b10dda0e4a0bfc6ed02fd0a2e7b28d2a83db0fcc39d4079893e14a201dc03b191e01e401d8ee483a7050c082853103be07742c183ab2616035c00b837c80f300ec1458381085a22ec2588965247610e40308079035a07b428e407980c2243c0828b87093610b423488bb0962181c21c801912560b2485e862d00060ad42b380791dc61b3c0e943d7881211c21d8cef10d96279409b8e0c873704fc09c8dde87330654210411d885a04720e9c503235a1bfc54881d314150e06216820a86e34b1c531428b80762bbc14583811a460dc41eb8d7c86e3117c91f8617168e0dc21c0cd2305160afc91f8e4686833384679939314c50a2e1a0828a869f0b2404f43418c2e06d46918d9d171e0dc2145c2170c920a2a15fc45f0731097674b928d1b3905fe3228b30817f04fc233805080873e5412e403b817e05fc01d804283331de43cd8ba5229100ee0b9803a813b30cc0118c20808702fc0bf841100770b2401d809d193a06640218aa318760afc33b825310f604b421683f7241e0d0462442bf857e2a8c369813f24160fdc6244043833232740218253260e21ec096845f069e11bc40288f3085a483c5cb848107ee1f7c28a404388be06641a78c9d00324d3c021434f869e08320ccc19919390afe00c8c9a833300642819377057d058e216847c813b00ec04e8199184a326c61f845f18d2058c402926883330b2401d809d184a027c64d8c99248a20140b1c77922d631f204fc09f0331027600c8c9c8087010c04e8162869f15a41a78aab085a3fcc27c83f0813b11bc40288f30ec202720b1c67718da211462c40438086312a04ec51f0139010e63b884518c500ee01d816300850d3e2ac81ff112a0a8c2168ff30e160fc20b1c617087902768b98dde8087010c228809d025a32640b1891684bb05dc1d8841e80770b24612803b08ba31f401a938118d100ee12e803b041a10b484d834e807700ec216909b073615641a7435798960e0461e434fa46e20143bc8c7d22d6326a12ec617033100ee612835704ba309402286170a0610b424d82170816104c6258c7700760d3c667403b88ba05dc01d425d84ba140c5c3841b215e152c62c84e9083a156c5c48ef8883b021422e8be7000e03aa20dcc29183e1b4c09c920b171230c21abd0af192109765c3845d0a06085c6258c331df6318c708825d1712333a12ed20902fa1ddc40c825d0126145c0008357279d0ec622491d6861710b41d8417f817e05fc20d830a821f260c0878078867b0cfc361833c8837185c208d179085a181c21680450936232c209430b95de0c2a204c8370bdd0fe691b89150a350d3e20e88c886170c2c1fc8409005e11741a783d327023922205c2171cd5102622e847b19b6338c10b8ceb08f223521fcc30b05920d3c1fc8409005e0f4c6cf4409805e0f4c22e86170092066477c855b13b603ac09688b11bf50fe666f80870b9e179430b842d03321044696434f88360c2c216909b08163bea185c30b069e173c20483f9085617e4403877319ba3ec40238009001e12244648ce887f311740248d0124d23524405880310863e54054816d1a5a173c2f2845d0c2e10b494c83f92535102622e802f270235ec22e802f27022d145a08408869f0d3c20dc47b042e33aa1fcc5770c8d) (q (ReplayFast.packedGroup 6 0x6403d84271b06375496988050ade1de411d90d310c604ec3798ef883db4b3442f816d04de23740f6426f88123942124c42707563ae20d6c0df002a00ec0d68ce90492336c2a2859d19b9092617083ab19d506b606f803b035a01242138d2d1c2a34020d6c0df002a00ec0d6845300920b4c01984270afe11b48c3880309023e548ac8d2d206e33c20d6cd2f00760b8406fc015007600cc21380df1d7200644d081ad03ba09246c38ddb0ada0e0c4c0880509021de490691fd1aed0926213845309de4b4c40285711f850776229801909de15d47e1880525a636aa06fc0df002a00ec019842703ba33ac00c8453071e461c240921307e24594101c2892191077600a81ad88be4b3446f41a5834a201206fc03b06460a4c66f4029896619ac483802881ab3dec00c8f7881833c6400c8f1a802b03040b9803b002a03549b38f2526823a8a06ac0c102e6005406080d501be0b2403ac92b01d2018403a80610082052c061836510ce084410140e9811601040308841035a03b49bf8ffe81bf0354060803b01be09bc21380e90066109c2cb84070fe2201c5e88e5481d30ff46ee92c51bc9037e01d936f1e35035601d80d50029030606f80c101d200646d440e98182092400a803b01aa0c2c6bd40d59ffa05a2060c24901be005401d829301820064024842701d2077470a80d483bb00cc21383ff1d1a40d497f40e9884e14cc06ad2a905c5030602080330032109c0ab9251035e1014240810501aa448c06b802101821bfc07486530ab20c345ad85b502da2b0c0ee429395f600ea124c0df002a00ec6d2804908be00640198427055209248e882928553117c00c824904da2bec7438e29259a4332136c45f0066109c8a8816d23fe217c0788785222a2cea124c01902ae06bc12492a91da509262138fba835f117c01984270fe219b4403929f00b1037e12480150076037c0d7807b0552095c22b8033084e01042e18abf144a04b4177880505ca19b43228407003a164c1368d6a85df45848968d8285cb115c1fe88050cda101c2c9860f269a35aa154c07b006647446d441af835e36aa136c3fd23f609444024229828a44e20d7c21d04ae115c0d78041157e2894096845d0066109c1fe82290ad244b4402866d080e164c12893411ad1094647984e922124462114d3411af108769b78da8835f109c1fe85c302d244fc11d8da917e637746b440df8492005401d82a901be012401d8427035e087470a8ff1157e38020d7cafb08be4b340d740df8076005412482a915f6037c1148427157e09447f892a91be909469548e428453109c7498ff122622dbc718421d8092117c96682c315724ad45a2825081bf00ec00a824905522bec299804908be109c95492cd05862ae495a885f23da08a410e80df04da0b8c1728ff1157e3792172cb3f1f310b8e7208ff11be644c2154cafb0b860dea149ce871c2a3de2124c03b01de373c9a08d9281df4aa474f4015807603bc00a8427003205cc75c401581de05cc00a41bd8066109c14941838eb6342200ac015007603bc00c8183049200ec01992430616336a00ac0ef003200ec0de82a905c2005467542e185a642d2154c2d301de006401d803323a235720dec0ef0076060c00c81bd049333ac9548d1e837b42d421b845f06ba487a0c1c0ef003200ec0198ce724863572077c183055200ec16482e105c60b9407781bd084e287c72a41bd884e03bc08f892b00c22eec4c187fd04e206f44028779074906f68b092271f0503be213803308ba453407781bd04924b4c40282ef062b07bc72842ef8cda101c2c98c0f1cad092622e842705de05048a68e48837b00cc137810f837a4f42077c45d084e00cc495806124362eec4c187fd04e203bc8c38481021d03be22e80330492169c0f780ef1df1092612481d685df109c22e914d21a61de440286d885cb3c94171842708ba453417293411c810b961718bbb03ae04dc70142e387023c6a170c03b06aa34c2138c2ed05de160c354827084df018416d41838076060c1378f1b1b562ed422f92cd10be05b4954842720ee390c5c581fd228e041477090d3025a3f8a100c2c304022ae2137c183007633b49548d2084a30c5410e885f263647b20c1c45d055200ec019842707fa0d5c0428eb900a64b4c9a092d50b2a166c402880b0ade461c3bc884321a60e048a691850282120c28685070fa2175c12887bb0f7219543d087bd0d261a5417082e305ca1a5c0c1862716b609ba1c0d3411d3d0d5e01d8355a682344200acaf115e6347c00a8d62855300ec154832326de357c85a933d24363434185cf870fae2f42154c03b06460e3c85a40a989662fb201dc03b01523b9201dcf65007602a477441a985fe06a2054c0a90552324a181cc4d187631242b18356855302a401d8f65192d0a364cc8cd0813b307404e8c3483e31154045916d21f615c42ef81f10ed502a6054828d15de05cc206428d81520a3401d830b1f923c0a146c0a900760b245778f031b423c24145804905520bfc1468e4a85ff054c27a80c908aa12b42b88fa506aa22548708bec85530a2c22f81a908fe0f4442f428d9a923c120d4c455011612b4277830322ca0fc42258735077a42840d482ff0b150a2e22a8fd282d301047c040eb8ae2083c84988a8815302a40b980eb015200ec0b48da1081610646d08f030856) (ReplayFast.packedGroup 6 0x348c00a802500b200ec0878e5d1e7a0e9c00880191e824d04756410f8066109c1ff810f003206dc8a68e61063a397a087c42703c645347234059802a009401d8059002a348a02cc42700b23974087801900223cfc6d889e91275043e72e8f41021e10246d8410f80c20b6c96988bf1c1503862a190d280b300cc213810f0022046415f8059229a15642bb80e08233004421383ff023241dc09e90730a69046630b8533092235f202cc427057e01648a68b46821f109c019801900a601642ac8119143e398c1c9806105b61fba02cc427021e016408cc2bf229a47ec5a48d7d1006201c024879d242101660198427143e0164731410f884e00cc2b48e631692117402c8d7d228e434c286918680b312b42a8810e804b005401d80251de2016420181271a7234ec08c8011068233840c18b5a8233005477881190075049e00a80251de20164201803b0066109c0938f3d08b647ec402866d080e063408c8ef0824f00540128ef100b2100c0da803b07fe06b40db91fb024e06920dbc45f08b60b52093c0850066109c1ff83fd04d647ec40287790cda434c20385070fa217a429a8bcf179a07f2070c64b024e26d44c084d109a612f424189cf129226f40708811063106b601d8015004a3bc402c811987fe00643268118831b165c79f4059802a009401d8033084e016469c8ef10ace15e40da84ad020a0b7c58f89df151226040708481059a13741968a6880b3005401d8059031a3d0400c88571e7e492c6d8418d978a2f0c0da842708ba458c405880310863e5427982011b6101662bc8015004a3bc401d83ff0ace016422c8887024e43ec2bc818d227e04140ac807d12a21bd41d889c2831b3bc497b8ee2824f192c4e040598ace00ec2138579002a00cc00c8059057e47ec40287790cda434c202812d0282120477180b7936e0414776839680b3005401d80330af2065c02c8ee323be0b24082840102b2078413083d907c202dc1098f5a80b3159c0ea84e501c900960d680151a460054771803b00b2049c0db801903ce3d040eb81351c16160c0828fe127ae063401241e783c6109c0a08ede83c7117422d8f44836f049c02c80150af6065c00c8061095a45e42aa84210e222282093c059002a00ec0d68127084e3b8c0db8db119c236cc0a092fc836f3b8c0da8427036e014c0f1814121a61de48a3880522c22f220f1c053178a3adc11741b7884e34e469d855b06e22d6c679818382da074a093c57b024e006489f81831b6233846db93e103ad060e89f8ee3084e060c8d692251a45060e69c8e0b026a489202cc015007601640da8183035b0f9c2c183968307004421383ff1dc6060c79f8d3d0a6a2f3c5e68f43028201ba0c1c03324863b8c6d88ce1044236ca02cc57b00b2049e1f3839680b3005401d81b507fe44fc02c8f3f1a7a14d45e78bcd2806383202cc03b002a293c8ba4015802a3f2402c40a18c8a1bac9ac857d0c222a948bd85270b124eb200dc45509ea054c872801b0a59016602c801500760b24050812701be00640c181ad036e4c740c9818788a60064213826b23f608ec40288630ef21bcc86991fd0276061c70941b7884e06dc17581e31f9a3be4402825526b506de0198427036e1de433690d3080a101c096813b0902164c97c8efe835b006432281ad08ba064e22d8f208307049c06f8019030634c400c933d1ace47ec69681ef1a65060e06f8127125600649ae85930a8a064c6b241278032106c72a80df024e060c20d84271cae0c548b14183803219140c181ad08ba116c74741ad8dd6109c252855923f62dac135412781be109c093418380c224ac00c89830ffa09c2093c019024e106c6848d0d1a1e07bc15041278dd6006415c8cff2682343206fc01912560e32050c2c90076005402c80a101be109c0938f1f20764302093c8a5064634b206fc0df1ca60184495817313061ff417683e90afe03e40f3812d1a5e434c3bc880525a63c9208fc16112562e6206fc0330646060c19187eb02e634c42e78d2d19e20ff416c90b68143005402c80a100760b24495806101be059c09381ad023e3c920d6c6170ae20fc48b281f705121402093c015059200ec02c80a101be059c030892b0646008c698811f84fa0a047ad85b525160b3c84982ca81bf0184495811f1df634bc09380df1e49049e5228126823f01844958323004634c406fc27d05023d6c2d985b525160fc4256871301d5028602c803b0592047c72983231a01016600a80df061e028402c80df002a00ec1ff81ad1b4e27ac2a241ad835a08ec8ba8da8835b290c6c288a51b05028606f8015061e012402c803b084e028470a8afb25523b5a050c0df002a00ec1458afb2552390202cc2c90076005406f805909de115404585710142061644a81f10ae213bc07286c10f9e0fc2050c1a900b311548a2919f02be2e0c2ba80a10fd2120411d86c924521fd4336887d00b204346d58c611b51043622a815f0fd22e0c343857509de022c8b68895021a239202cc03308be016206fc0150076109c06f81ad1d72006403d824903da09bc0c28d872182158c40287cd0ef208ec869886302761bcc6df4185884e3ae4137801900f6114c01992d525a6164c402880b0ade461c3bc87fb04761204869935910c61bcc14981851fee04ec5a88d6e830b36246bf870303090a4e2b192ac84df))))) (q (q (q (ReplayFast.packedGroup 6 0xec00a802500b20224069804302e631a464880c309f6052c876813f017e038e3698954817f04fc8a8816d0032312c22f8075884a06da021c0d3011201640128015059201d463480e3026201ec0218cd519622b4c5678cd1017e3132021d269100630fc0218c988263005464e80e3059200ec00a802500b202240698c6900ea13ec8a883070346212c19f8c9122a2068c0b6814b0186010422e84fb027e06dc211813f0cbe070c240813103920a8c66b41c98ad20fe20e1c36524c906de2b4912d100a2034479866d0f5e07240788b3b0902146c2028c4b0002289a071c08901a6038c01241318b4e2454847407580c20b6c03a40d380b2005401d80d318e630bc01b8bbf21a61dec3f88131003247846644131985e31cc6658bbf03ad034e0448059004a005401d80d3026230940c1c0190ba104c613e813118da30a48d28061069a4d7c77c41318262309409f827d003205ec212818282f7068405a413184fa30840c8814102f5034e02c801500760ffc0db80d318da30a45df82b300d1034e01d80150262309409f801501a600ea0dbc059002a00ec1ff81b718da30a4658803708ba0acc8af41b78112016400a803b036e070c6128015007646943bc8805084a05e20e1c4fb03420efc0dec84b03e906de6108c790282075a098cc210282034e21280688113005464b801518aa00ec00a802500b204c40448c6901a630fa044d36702e631a462a8c9d09d202242b483fd17ce326a098c03b002a009402c8131035f00642128c25035b208c64d41918032308483c8c76826304c464b8c69084a06420d2c45d22bd06462b48c9d031b117423588050ef2434c61241859872312c25b8c4c8307208c8698cc9069a333a0bdcc2118ea0d348694179841a45845d9846a826305e46578c730262317a0bcc39b10ca31b2014c029191501a60eb8ccb189a41dc63c4059804a005401d805902f201a4212817b0fd604320bdc45310660aba0bcc059026b3f2400a8c91002a00ec612842518fa229c09a8c5480b3005402c8c90824f05cc61f4059802a016401d8127192e326c21286d302d208ec6858c7c824f00546128059002a00ec01280771935043675c8c2481db092c68540598b86005401d842500b103360a1880080b303346128c9700b23be49fb8c7e80b300640a08058819b44fc612854b0032075c65888a71915016686981d70ef2332c87a8cd0805332342d38c84804b323c00ac015007600cc1ff817900b206dc076803b07fe00540bc8059036e00a47788025006603348e8815f08aa00cc21383ff0a6a3d0c2b091f516b620140be866d1c1a413c20240cd80760ffc00a817900b206dc014803323a20ffc0db8ef11a7a3d0c2b0826b07fe06dc213846d100e14d40f98eb080b3005401d81790022009416484ef00b2033404584550ae20614008810c819b00942b8803b002a05e400880291de2016406682df138215b46be924b1a05033621383ff1a7a14d4730845f172a15b48fd4029802a00ec0bc803307fe00a406681b701db47440bd40cd804a005401d8179002200a4066845501160b2427785730306049c47391570e1a45b444a80ed08ee12e42ef90c50e9a2fb41d78922830700942b984ef019a115404582c90a4e1b9c093916d112a045a093c025019a005401d8179002200a4086c2c90351033600a803b02f200440148721004a00cc21383ff021a06dc00180cd230e11b4103856f090220143bc90d3025a049c1a286ef0a561d1439e874702f617b44d789d7062627520bdce6105323d0a086c02501ca00a400a803b02f200440198427057e060c086848124524adc3f8880723f606340e18e6326de3982093cee31faa04ec730410d804a15cc01d801502f2060c00880290066109c1ff81270a561bbc08683ad03223f547304127807600540bc818300220afc213812d1dbd04360bd81268053005401d8179004a0ffc014810d036e081c2ce85971d61043622a80110066109c1648b830ce2120408682bf230d00a601285810e42005401d81790066109c1ff8029036e000c8c384811f961d0c54c8024805300ec0bc8015004a00a424080e524521fc44038011084e060c95b812d035e06368b18db68053009400a817900521924072c4ad22ad00a600a8025007605e42c082c9031a1b9c36e80e522ae1c348e4802881cb00ec00a802502f247a42778581002200cc21383ff057e060c23683ad1006039486c817a831b13bc2c08011084e14ac293812d088611040e882bf1dbe060e69f936f1a7905ee6708fd50a69049e67093691b6d0466019842702ca461c240909c819b34ec0668d02821f0064073c4ef08a60fc48b2932f092e080a012c10f004a005401d81790022039c79f8afb1b61039e00883ff024e0f7c0db91fb100a039c21380330cda101c1ff81b700220ff408c8d7d02f635b2073c04102963f4404d843f01cd049e01983ff030615a4093826d0319049e2b483ff024e117c0c6c1bd0a69049e019842707fe0ff489688050cda101c093817b91e615a42748ff1026644640bd8534830700446be92431cc105e600a803b00324ae474b410f802a3ba402c8015007600cc1ff810f036e474401d83ff04463d0a08cc11907fe06dc093c03323a2383208cc04907fe06dc213912b178e2f240bc8f42821f170c0124059a436005412e4025802a) (ReplayFast.packedGroup 6 0x2cec70940d596ca2d8c7cc40c1802a109c6a28d0d079215a493340b7813a009c2e183248157109c8b188050cda403474c409d884e005422e917900eb089c1338a8080d3109c22e8033230e120c0da9163100e1dcc103867910060ff41e2859511de24fc6968009009603cc2ad84e709d61e4434b82c6804f005400c802700d201d404e80750066109c00c85e5119e1de4402926d01560fb48608dd513420e0c6ed40ab884e00cc936801903ba01ec2b740758066109c8b1854d2252201411d824310c61bcc6cf4069804e00542f28081003224ac0348075071a3c8422d80b70156269205bc033084e00642bf9187090204049cf40ab8ac6061a03ac975002901a64958027002a0a3c01984270bca020400c91632252201411d824310c61bcc375898f03de0e3477c4027802a0064034802700ea02766d5842708be474c161880305224c0203ac427003200cc9368d99119e1dec3f8842714cd009e1478033084e458c2a69129100a1de49f88da5229606e42139163100a1de4438812d100e1dcc22e8033230e1204894823f0a9a0a3c1ff8075127e03c48c882df004e366a03ac12d0af202da034c0150bca01d40348975134a03042138a1e80d301d42f280c100ea02740348015015608fc0ed40ab884e00cc00c88cf23961dfc3bc84810f6e20148b08159020a035c76c82c5043e37148244075802a0a3c019842708ba44a403a89a5229a27f203ac427002a00cc894809d051e27f40da8427002a458c402877910e2201c3b9880b0eba11741038033230e19e4894823f1006014c04283fd0906141c28687d10baa175c11388ef127e012c75081ef0d2e19bc3ff85c91026129c03a4069802a006403491791082099c0b6809d01561484438877d0ef21eb440280d5022a03ae12188a281ab47ec22d87a51df2493c74740ab8066109c22e9129048626948a68ef6813b00541478061003246aa034c015003206d4034809d01564e7c97d40ab80a6109c00c85e51df2035460c927b0486089c496877b208e0f141e08773009a012c1738767127d027601984272252090c77c842722c607bc403877310161d7422e8033230e44a41218803036a0184042822711de24fc025866f0b9216c421084a31dee01d61fe86b30ab6139c30c917680d3018400a828f003245e40cb84ad0af2155421083bb114100a602c8043004a005401d802900d230940558c250de6095403a84250032218c40290c122c6334203ac6f304aa109400c8c7910c64d12034c015184a00ec00a802500860164014806900ea0274212810c813b00ec0148025002a04d48d24075a6e631da034cc25084a00dc00c807501d602746638ccb00d2311c390858513d903ae00c8c792682319a03ac037003231a403a809da34a1e5c0bc4075998e332c1758069998e33345f182dc80530164012801500760b2401484ef095a45940b6810f00d243a403a84251d7204946108c1d186e000422f9137070501d62568e9107e21c4c8b283bd0d36018485d91db01d501a608783f10e0215c425683fd00d217446198c35013a0e3c2e792d31016200c42190ff00ea1882034c4ad014a01842a8809d153a208c63b8cd518c622fc8b1402980b2010c01280150076109401440659f9e019400b8021172e28d40a683370bce0a92014c4ad07fe00a422c810d00d2040c75c8131184230cc2cb88991f4a15a461b85cd0d960f5a098ceb9183a30847f88c1e8207064450f8c2480d304340348c21186630d404e845d010e235c282880480d300dc4118c77034a3352014c029192e4934612801900d204f46344029803200a46398c2f18be332c0978102805300640148c21186a307c2b48133031900a600c838521a641c43bc8593100a303c2ce8028821b30bc4118cc88207086c8388be3199902fe22f80be80b3010c012936300b102fe22d8c4880b3010c01280150076016405f842500322eec08640bf884a040c5dd80bf0409040e21282551776051c1f1913f00f60ad40bf8131100a19b45338c7c80b300ec21282c900760054012804300b2054c00c81030219054e2128103021a0584379930504aa2c44212807b18aa04c440288030cda218c7ca932d183a0e1c6184131a5a611ac668856119b1040e0309179077209d408f4059804a005401d81af00b102260ac8103059e410c25a80d680b3005401d805918aa30940448c8a80b3005401d934100b1049675c8c1d248630ca05fceb9186a3ae49628c328113075c09b8c8480b300e461a8ccb18ca4f9c3ee40438086022405f8059002a00ec164886b024a324459085cd02620bfc6348153187a0d8c64341538072092c3174131803231dc64482ff199e158c58f41258086022401280bf00b2005401d82c9192221ac0928c690352326c63e824b0b3e32742e78b251931049622a815309ea095c442812522860ed419e40898262006405f8059004a005401d83ff011230940c1806104fa4d7c6348c25003204ec86981358ef220142128823276504c600a8c910076005402c8c69184a327409d81d681a74ba462540bf826a010a044c2b3011102ae21281ac811345746144043802a010c64b40758b6202aa021c0d30112016401280150076010c0b980bf18d201d4098867706c63be2098c019084a30fc22f813f036e05dc64c407580323bec6258ccf027e117c0bb8074817f)) (q (ReplayFast.packedGroup 6 0x1ecc113824100620d4a055c0250bca002401d828f0c920052051c0091e0901d60048e9a804b01d40128c9a80eb085c03a408188de48dc03dc45f189901d6012800919250096004803b051e009402cc42d044e08cc24640438e1a23fc31d8445082e4002014c28f132e097c1138326804b002401d802500523c1c004803b0032010c6c88ec30092089c17b823b2775010e004803b078e36842158ad88053106474d821f1f823c249388da0804b002404080251e0e00240218e9b001200ec1478233044e3c1402c8e4b0ac600a447040598032089c030828f0b4a06540f489470416259c2108601098216e2021c00900763a6c00c8f0924360064113892b1c960e347818ac50053202c44b9273062e3bca012c0091e0e002401d8019004a490474d937100510096004803b003201848bc8a9d04ce00948b183891a9900a693c8d26804b00947e08e9a804b202c44b88050ef2233c14b821f1a2d0056147831e801301647e480a3084a01ec0048043004a016403a845f0052030495840098086009402c807508be0054004842500524ac4016902f1911016600a8c97084a01640518075002a31a489e88d680b3109402c80a3002a3df2051c015015501ee03a845f002a11b4402877917fa309203ac00900ea0a3c00a935680eb00540128127002a01d464e4015806600544d48009002a0a3c008803300f6028c8e8845b1b4d028e2138033095a3fd42cb8227008e3f6203dc0090146005203ac07b00ea0a3c004801101b902a67e78ff3008e16c47d3878b046901ee03a80b7015101d6021807b004a094c22e80a900ea0d84060c02d23a101d603a8c970182021c05485cf00ea0ff41a18c9908ba01d402c804300f6034c06080d5084631a493488031f2a05447e78021008e424451140d58152030404380d48183030406ec075187d034e21280590182034c0438075192e02a406ad163100a117428240d380ea185c00483fd1876061462340c1808601ec0128253015203040a8809b005a1da2066c11b041a331a060c059015211d41be40a9815601d600a800900e9028e147939c80f7028c612800900520a3c00880a300f611741fe8085006e02a42e7937924422eac211877f0eee210c8dd84e50242117461d856d0ac6313c62482a311fa3fca054c0091936028e22e8009084e00542a69163051e20140088779014642d467540a3851e0044019842726f249e46cb407b80120164147807b014600440548c33183a02de13484de8153140c0da845d006e02a405582470b9e48845d5883b0efe1ddc4218f950c4a0ea456540ab8012326a054c009051e004406940a3884e458c402866d0a9a0a3c00880a31f0e33aa051c54d0066109c147801108ba4de46d4407b80120164147801100ea028c03d8c33185e307489f8301186101ee01b80a30012016403a845d227e050c03d810523221e8c5d88bab191101ee0518037001201641478075002201ec1c5826923de2f643bf8559019a225c47c40a380b2002403a83fd014630cc6178c1f084a3772051c425006e117400493aa80f730746258c47215e310a03ac28f0022153410e40098032002464e8009268231f2034c5ff03fe4502013c703132900260048027072201d40348015084e0064054807b015611b44058807112e1dcc75280a3161e03ca055c01900ea02a403d80270012057c03480150066109c00c93bb047611b405b91868153009c03a80090bca020400c81a908a6022c277844b0bb64d4c0af857513ee21e444a80a880eb009c0348009002a02ac03a8033084e00642e1816522aa0e8c11d898108e202de2408805100e1ecc3b9809d1d4901d649580090bca020403a40ab8bca020400480df00d200640c980090232009a03ac0190719009e013832500d301a400a854d016d01a600a800900ea01a411d9154813b087c58980dd00e501d62139163006611748c38481040e164c0048027013a08ec49585e5010200641c68d2d03de34cc3758bb9224101a622e8061084e01d4487404d95ce2a02004c009009a01a411d802727760c92051c21f047a0b0c6df4069804e00542a6823b2776337a004c009062e006403480271a6101a60048317004e0d52004c009009a005400c8efd003208f47524009802a01340048ef7047a3a7a004c015009a109c8b180090b86115c22e82070b26201411d80410256028c09680ab04760ff411e8e331bca15a41284009802a00248bc8267084e458c4058897004e089c14d93411a2a0f2467f4009836a109c00a803308ba461c8b188070ee6202c3ae8843112e200c01383fd09e6089c49f88ef1a5a002402581ef0d66349433780690b92186c14d404d809a030406a40f3803217946df83ed04ca366206ac01901aa117c6d540d5884e11b44038773002a006406a8b0f1d49035600c8daa818300542a6804d016f4d046c5404d8032027478d80b7009a02740138019062e00542138d0d22f221fc113826714dd013604e8061002a006405b804d1e9a3a2406087a5095a10842d885c71da903061e484270f8e11b2026c09d002a109c00c8227009a15a458f88c707923aea026c019002a027405b80270182013422d8e8f1eb616c42e38e42809b089c019842708da461c54088051016201c24082670f36225c3b980b5053a23bc49f816d073a002c026804b01e20c4406a92332462) (ReplayFast.packedGroup 6 0x2d3215ac1c301021b346e842b39f7e0302157c23312e50ab636585ee8553023c97642a589ea023c2259153241904ce09993510cfa4f4a151d00701a90a860978126853711042f085df202e105214cc793012d0a5e12488ce852704cc09e81f2826305bc098429182f209a44d28672851b2884045428b9f2e45aa144c16d06620efa142d1190f0a44ba10ac59f21f2092c85141a5834a07f204ec0310139044e089821483630a3c0d84079889a01e2140c2ed05e909ce23282ba84e305b446e83f2834b07a403b81a484df078c03b810e84db093c04c426b879208f414a413182ee04c2132c21f1fce0f2411e87c280030004168426180024ef212fc0012771097600082ac84ab00049e54253800246f2128c00123c5092600087e6848b000455842358002206a117c0011ee5088e0008b2c844300045ff421d80022fe210dc0011de9084e0008ae4841b0004574420780023552102c0011d01080e0008c068403000460241ff800230220fec001185907de0008d0683e7000467b41f1800235620f7c001181507b60008b5483d3000466041e780023b2a0f1c0011e2107860008f6e83bb00047ba41db800239fa0ebc0011e7107460008f34839b00046a841c980023da20e2c00117ed070e0008f6c836f00047b341af8002354a0d6c0011cf906a60008cbe834b0004659419780023d3a0cac0011ea1064e0008f5483230004737418d80023dc20c3c0011ed506160008f768307000479b41798002396a0b2c0011d0505860008e7a82bf00045d14153800237fa0a8c0011c4104d60008dec8263000470f412780023872092c0011c4904860008c5c823f0004704411b8002325208cc0011dcd04560008f0c821f0004780410d80023c3a081c0011e2904060008e4c81e700046d140df80023c4a06ec001174103560008cbc81a7000466240cd800231c2060c001194502fe0008ebc816f000476440ab80023aaa054c0011d9d028e0008c828143000471d408b80023a72040c0011d8d01ee0008d1880eb0004766406b80022df2034c00116fd01660008d468077000469b402d80022baa012c0011a51005622980a08013086495d4001888e0002003c22d056d00060008009002a324a000c00708b610dc02c8015004a00ec4cc8007002a0004016806900d602fa000c00708b610dc02c8015004a0004035803ba23a321a000c42d000e116c0008009007601640128247002a0a3c2f28075017e331c63a80610c0e45e4856862d000501d6003845f00b2005421c88c9188e30ec00b813d000e10dc21a80090076016401282471669001e7b2800700d202ac035c015014501a62ac8001085a2e5c00a806b00d2033438688c9095a3fcc15180170cba16cc21f9360805b10e4055400788de001c5c380090076009402c8247100a1de400a8c551fca022a003c0590116002401d8025048e00541a84001802a0204000845d00f500060408009007601640128247000e000403a80c10b1a21a401687d880eb10b400a80090076009403a809e8003001c21680810002016400a80250bca002401d80a910d226642c986f7060502a6004803b004a091c00a80cd015230ec9538c46800f000400a800900760a3c01285e515a202dc63c809f000d02de00080090076009402c8247002a4a9c2b1828d1995020605b845d010102de0008559004a17942168607016e04b4069886921aa161c86140d3887203060558000816f018404080592172002401d8025048e42a404b84230efe181c42182e881030054004803b00020a3c01285e50872001e66885610165000600a8001000e117422d843919a1001e0008009007601640128247002a11bc0608805101610ec27287790ec2225c42185f10be6025c284812d016e2b9c0694001801200ec02c8025048e0054040880510061de43b08f95012a025c0008007025a10ec27285f30a1202dc7d38335188d02de19a8cca800f002401d8025048e005404088050ef202540038085016d034e004803b004a091c14b85bb11150306004803b004a01645d58007010a005405bcbe7193902ce32480028157005464c855b192d028e559809e8117005464b407581522a8202ccaef184a005602c80090076009400a8247005e216c3bd87790ee6201403a8227085624b492b88a311de17e40398311161a2c241ce804b04e501d601280090076073400ac059002a00246934059801200ec1478058809b13dc2544015802a2bbc9468074802b005457780091b410056051801515de10ac004803b044e02ac012824501162b6c059845b009902ce052800911da39ca045c0090076028c00a845515de10ac03080ab0116009436080d30012009401d8245085643042368ef91d8210dc3cc8b4b1f19028e00a8aef0856002401d80ab004a030456d80a308b611b405b8b791c724604059811e8183002401d801508aa2bbc215822700c202ac04580250d82028c35d880b016e225c8aa81f704762c9c762401595de10ac004803b044e009400a82450182486c8bc8267052e2a043e2843708b61d841428f5681832bbc00a80c10012392a060c00900760094060880b112e1e6477940d3901602dc44b87991d690056004803b125602ac14780d302ba02cc00a81c5072a0b7a069caef0012392c21580090076009406080b71d3503060048bd11e0502de4038773100a))) (q (q (ReplayFast.packedGroup 6 0x134386864307ca47243a786e90dbe045c16684af1f09020e034810280c704f400f8237044604848a583d5119207643be843500c611047da91a9059a0492034c4e9027a15ac36591a9202220640028f932585016e00f89990229013e00c81e3008601a410d8077010604f42818091049e49fc3bf877d0fc21eb40538043009e1a7c44c81ee809f01dc041801f008601a410d824f24fe1dfc43e86d3011e08dc022804f00b617342fa829a809f034c0ff804e814f0da414487c080d3010c00f823700d20bc417e816280d301a400f4097827a08aa041c07700860064041821b011e011c0e480d5049e233c3bf887d095a226415a408fa1ce010a041c043003e045427d857102aa23da03bc01f15de0092036c01f00860094983801f08a20ce2034c0c30936011427d808f046e28d40a692f5076a0d9445b80db033a09dc849836f06ea0824153405b81c22262028c043008f266400f4043820204340218019003e02940bb804700b606ac0368051025e3d94093405188c6252c034805080db0d6c08d40698032059c10d81e308c607ac1ea812080b7126c02280a501fa016c09e80d503924a84145808080b7030c0bb846300a20d6c273855f03d20bec10d814d116e028c078824d053101461ea80d4808f010c048801f1b7a011c028805b05260a82028c01f1b7a006402881c880b7007c6de8051024e21243bb916b0101011e00f900b087e126c42984330212010c0228019014a030c98980fb01b2086c0968beb00fe011c84387850ef2291404b4051803e10cc1bf805a8087007c57780430032185c05281f7035e081c1068213039a118c0bb84e70abe01a40f981ab052601b40fe804925420b5419487890e42209c028833280db07dc0e68069052607cc033855f09ce05dc231801f07fe21248da884705a620640e5879b16f6449418892310cea002c07a878c80d3006410381f7003e030c03481fd00924a843c2878711e61dcc916821b029a22dc03d80f1044a419a034c019040e007c989821b245a23cc16940439eca007e0878069003e010c00c806d009201dc82681e680ef010c00f8069003201b4873913f00ee029c04190072156047a053c0e504f501b6873809100da07a41598597253a0cbc211898480d3010c01b801f003201a402480a7113e031c0f081d70392276c0a881d302da0b5c15e40c780d2029c0ca804300d2029c00f889f018e0334024803713b6054a066c1b703a20ac409340c783a605b406388cf057a1dfc3bb818310fa3e5442f80b7086e2cca063c24711e9029e02180690032029a034c019003e010c048806d1f7e01a40f4406d9f7e069200fc01f021d013e8a5877d1f6a1dec3b987771f2a1dfc3f0813d005e012412786d3115e10dc21d83d502ea013c17d8519038206fc1b6806d0cf61352053c0a517b9007e2238019003e038c0f4401f8086029400c801f08463ae4077401f818e111c021809100322e5c0cf8459014e3fcc7e785b3003e43ec034820f006e0a3c41180ff015e4f44335877d093a3ed406681a702624d441184131a6da0482066c6a5090d029e0cf80c7088e029402181ab0262257c0d480a70eee020c0d18429019906a605281ab0262257c01b828f01fe4f443bb823103474a5c21481a8833f111c05280c71a8206ac0988b1d12bd031e0218447014a0064063819f08463ae40dc419f8032010c04880a5088e031c22c8b9712ca067c27d84ad1f4a3fcc7e788990c62005c03185570346094410180af038a22ac5a94251841e030c84a830521264f62118c2cf0199067e08080190086029422380c700d203fc8d287770ef64a5c3f88f87035103fe9b680d4818f006406384231d7201a2063c14f09ea13f40cf88dd092e2e5c4b280c701fe424c1f8854906420b2a115c92108760ab20dcc083253a05e409e907281fb423407e8a1c831346940dc40ef8df64a7405540e1895e0b32053c03724420382041c2a303a1010e0218083014d03b600c81e2814f3efc00c81e3057e046a041c10f0032010c08280250082055c46892512246086c37f808303c60b0c08a823102a5020e00c804111a24944082815722461bfc10d8fd3087e05a411d828f05924c2c9ea932709fa062416282f120860cfc11585ad0236020c0f3842927c9020e16185971395010e087801905a2010c0f182bb05b101a62cb82ae80870b4401282dd03c604042a38069022a4d8c10d825102a605bc02186431f0e1fcc3d687c10205010e256821b0da6054c274816f00663e1c2cb84290fda1fcc3fb91931f2a1eb47da80830902029c3e0917320ea099c081855901e2010c26d406980d2038e95481e680d345440ce81a30186052c0208547051e02bc03481ed02c210a42568e9111320c140b285e70d96086c07680a080d345440ce81a3029601042a3828f015e12b4748889901de01a410d86ff027e038a034c0c30bce0c14954806885bb0b4416cd0e7023508ae95e84c704550b4600c810105a20b6216dc23304be255a168c10d05a2078a16cc44702350b562c2801d12c10b4e0bb8463104a0e7c41e42d1a1ee4a82167d36d02f10b3638686430c72417413b83eb0d52295a157c3fb04be0aba098c13109150b1e7df811a85871b3436981c2832b06548038182857f043c15dd007023102fe2cb8599017d0ade369824f04da1c243be843b1f6a) (ReplayFast.packedGroup 6 0x9e1168118800b4f440028035026a429c05b401b835a008c0c64017a33e006a007c06f001e3f2408a4013802620e47c3400f80de005c00785c303c5005e00b8077001e01443698069004e011c2e78017001e1194043816902ae041411d9123021a139c3598049106a4b3c0544069801e0b040874027801e0b041fe810e801f005c03b8027008e11940438345001e04fc1cd81db0b9e02840348c13032101a636982150a0e0122007c00f020101261fe87b100d5003e02486d3068a4c3c023800f02a5012601381e28027165c964400f80fa003c232801300f9009e0208017008e11942f2831704ae468c512821b025604b408d80490202054c03684e902de04348da83290abe072c1a48153020213a42f2804708ca02940b791b50f82040c322806d0356283200bc047023209a40208465002e030c0a5808300d213ec8a8812902da02b43c28761133e086c01384cd06ea022c43d83c3021d01a6045810d0232020c27380688107005c032cabf03c5005e032806d002e0432032c01700ca01440864065808e04642e7826908ca04040328152802f054c00b80830a66011c08c808f0f12209c232817d009e02ca041c0470232020c047c2691fce2b2c83481211f7e0fca041c119008e0c5c10d83b30a6609a400b80a50f0a1e6c0a9817d0d4602e408083170082055c0829057050e06cc4ac407d89d2173c23282850696002c3cf92c280d3090402385e5002e09cc41a92cf0c9206c2032c069001e004e0099098804f01bc01380a503760192036c1e300de0c5c04580270202011c052821b21ce046c036811904a60992036d0e70236022c03790252552043a034c16f22320d7a013c027004a014603681190af2005c028815300d201de9b1821a80d315e40348b8480d7092c8f34069868a15e4023846500d601b40578503010e0fa41f78069090204140ab81690b86035c91e91110a1e078c2cf808a80d30fbc09c84e907fa01dc1ed83e921ce01a42118405006600e405140778fda1fcc3c78fb50b9e146436785c303b901a65cb926480a3063c0a280690d7201441db855280db005c163806b085200cc3c192a900e901ae08782c700da011c1a789c900d6027a036c01701be01b4037c027004901b603681e3204a0462036c989047621ec0ae8261043501a61f7822880a305148ce9054804f0144223802700d2011c30b80e702290146223811b008e11942238027009200bc028806d020204f483e816d02a613ec59c92f5037901b6028844700da009a028c02f0fba1ddc7c992c1008e1194024813720fa05bc3bc806901ba0144211909b0852043a036d13f02a501a60f1828d008d018e86e804e80b7090c08c4051805e01243b8878513f1009e028889f00c60434052805b02fa009c0d582da80b7022c086811b00c6298c3c2877902fa0144023828f059211941ea934b119e04b4097821b047601a4249844d00b61bcc5db852f03da2e42034c04900b641347a5819080c7009c0a94051804e054c08d810d005e298c53b878501021de43b281c9042e043408d802f14ee0204024904d032d009e086811b008e11940138051092e09c439d87850ef2018c96b805a80c7086c1ea902d0276028202dc29703c501460a484f51602172c15c84fd06ee1f8a013c11502360d6c013821b0202046c1ad8141005e024c3be8fb5264a014410081ff170e064c0d3806e80a3046c1ad804708ca05041ea816d005e024c3bb8f951fce1df47da932500a2050c23283d502da016a028c1791de204141ac402782360d6c023846500a20a4402380c3014a185c0a381052556464438e8617050e040c129802680a3011c30b811b06b601440b6806302061c0c2ae8069170e022c2fd810e80d3161419d87171389018e080814700b704147f14051823601441ad810080a3011c08d84650e761e24413804f0206185c061833b170e4aac38f817f04dd013e27392ca809b439c0864047802e037a014c1f70556081a010c0450082016200fc21f00621dcc3da81f91625005e00c81e3003e005c5c4810d00ee008410d81eb0051008600f8021002d00a601481528043126c2168045082604140ec8159068e01f401092390dad010e16080248053005c5c3801e802f040400b804d009e0064021801f005205440eb816f025e12b44cc81c903321eac0ec93d3087e43a40ee4029808e013c048808f003200a408d4047809e005c0268043003e047c4cc81d100d207648d88ef0802f0404047804f009a0064021801f002e075c0f48051119212b401781c9004222648a4813d03ba0b7c3be856b079e254c3d689c1135a072c355816d06e5005e021808f009a013c00f8047002e22ac08184ad1131005e09e80c1229610b446484ad0efe1df400b889910fa3ed477890e3116a08aa023c08f009e010c00f8063008e216c123877f112e12b44cc8899044e2c9c0e14047809a010c02381d0809f04040278aef003d013e036804d0032013c021801f040e00ec0f984ad02de04cc0f881d9087e43a2027c043003e01440e6821d038a0fda026c10100ee010c00c804f009a016c0f180910a0605ac541821b0032093c131894c80c7266406a404d8032078c0218077009e016c00f808f009a05b40b78121229610b4256804509361dfc3be8bd7082621f47da81250b26025a026c05b003e08dc03180830aee)) (q (ReplayFast.packedGroup 6 0x4e4369810522461bfc5054017801e0034074807700da078c04580df001e092c116811b24be10e40874015851e00c4012400d807e0094007800d007e00b410d8015045a046c01780170032006c087807f0276024c3be87ad003a05b40d0936d03ba2adc0f0401d801e216400b401b85e6003a00bc00f007e0a3c164806b0316057c00e80170052006a00bc00f003a0034035818b021e057c0d0816d045a046c017803f005a086c14782c90052005c03f813b17f62ada014c4530549007600e806b001e00b410d803f031601340b680df0052018c08a4029801e0684086401d802a040a006c00f17763d9410b800f005a005437f821b007e0134116811b001a017410381db03ba072401483cd0d9e13944aa89af12220fd418d80f101860114883400d801e00542ac800d003901760078015005a00fc10d822d02360174011805f0b0a068405a827d01bd017e00a802d04360b0c794405d809a07dc0b0802f056d0136122804d03ed00fe5778abf005a086c00a806500ba1bfc01f405d801e00b4435403f85860fec05f89ca805b4d8c012800f02e600b401f84f500be0174087405f80b621a42f1917c807f003c20e802d822a003c00a802d034213ec01f827904ea01840fa925321bd00fe0bd800e805b003c016815f022500b60078091002a08b408d8585003a00b4323801b002e033c2738703040a08bc3658122805b017c10b810e8037003c00a816500360612014c02f02821a440ea81dc8037008c0ee4017801e006c0f04015801e00fc2be8017002a062c0a48fe8802b00fc2be801500f2043a00ac00f007e01ec37386dd002a0a3c1648083005a00a432180c90cd6241c2d98de28107005402ec00f045a017408d407b807e15f403d407f801e08b408d828f03ee0b3c0ed407b892e446a00ac03f051e0b243228453002a0d9c2fe82a880bb4db40f1403f80ba009401f807b021e017e007822d02360454080914b0ef61fc4806808a807f003c02e8083085a00fc02f807f11d209f40af828f059223044b280b5094612c42c783eb02da1aa40128115021a003c124822d023600bc04a877d1f6a1ddc3ea810109ce04f42af91250a7a1b24195408381da01fa02fc00f051e0b240c583ef0b06017c3a881e5131a03e203fd2bf001d01f621c800e807f003c21c800f0c8a190c02e807d07ca3fb401f800f0202008c06f403f801e088410381c9022600fa03ec00f0c8a190c02e821b170e00a403e803f039101f60078245045a046c00d802f04da1df47da807d07a648b4102407d801e0584011818680f72eec007403f801e08bc0f08461045a046c0ed803f229623044208777094605b4999405d80ba003c020814b0b8a026a02ec28f0592057c036805d00f60fac03e830526c6042c0a58fd101862cec354843f21da205c499830680fb003c116827907ba2a5a03dc281001d01be35486b480db05cc007400d834202d413e800c80bb003c02e819b0161018e367846100c623ea035c841001d01a6030800e80b702340074055820e403a01dc00f0072040428180070076011e0968937052500ee2818007004a10e408790e7023600f40454039a436003a006d355076e11ca003cabf0b8600348c6810f0076054c11a8007011500c602086150231009e02b8102801b0c5c10d400b80c20e62003c0310b3a10a4112900d15ba1c143fa87ed001a002c3db8f9303f5001601d821b0236003c00288c30742001a002c00f0076086c002924d004a001408d80090902011c0878039004e095404a877d1f6a04341b592e30229011e012811b001e08b46de81150232046c004848104aa011a002c11b0012001424b8114800b0094149811b0012120416c825d000a015428a4005836a20644108f930f02001202ac55f0219014608a836b021900ee01d808a8093016c012404784b2043201dc03b092e002408d403b822a046c01d800f045a0d14024825a8077003c004849b021e0e8409f848100aa08b487e8047007610c403f821921ce06bc2af9013103e208444b87af1f4609aa023c00f045a002424d810f074243f4023813f090216745294007800e043a026c13b027e0732023c345113608f401d403da3ee434a01bc42300a100d60348192801300d40078047006e086c01e812d004e012401a810f004a434c3bf8897001e08b47df81010792016c004829c806f00f40b38035021e0134013808b18a2013401e812d006e009c12a80990eee1f5408a814d02a6037c0078fbf0202439c45d810d0946157c29d404d8092009201ec035021e0124012803d022a420c05c884f1f7e054c08080371f7e4f443bb8f93105a013201ec00f0742420c06280b9109e0154046803d0e8201247df8453011a04040af802502a600dc383810d09de112c2509058804f009c007406985be015a028d21703190126640800e808f00641d0810e807f076c2af81e0806b36f4007803f00aa02340238049245e214c2198593081e406c220806900a218f4108802b022a022c007822d132e009405c816d06f200d404a877f10fa078c2c985f70da6054c989821a80d3003c11689971f7e0454012806b006a0254034877e80d702840f38075027a0be2034c1e310fa422c06f405180aa08b413f8fa080931a6c00781cf007e10cc0884047801e015401f84331126103a007c00f01e500e601b803900f5) (q (ReplayFast.packedGroup 5 0x3400c8001001e160c3908fbf021e01340168017048608fc10d80810dda142a00bcfbf009a046c042803307fa00e40da800d012a472c3bf87770ef61edc3ae8773013a01cc038808100ea02dc02588a30d6619bc30d85c8801f00e4020802680033efc01c8019000e003c0008041006a011c02b81f1034e0122007c0d1019601a400785a90045003e0348282800312042c1810503be46440068007002e00047df811b004a00bc049877b0fe2449c087400d801a3d9401b8011005200ec01c815b001e011e01b80110082015c023400d801a00a60af805b009e053c54a8028809f00640da804e80b700447b2810e809f013c005400d800e125c7b280090236043c008800d00b607dc820801480b7001c7b28497021e004400c80e702b63e6c85884230082015c0f88049a0c202a2006c00d1e96012410d400d934a07da003cfc9001a170c0038100801b2bbc0064007800e0452021c043021d003e24b90b0801b0044087400b801a002c0074049801a012201ac00d00690156006899680a700340594051801a03da027c475001d000e0068002809b003412f4047801a3bc2022c00d0416003a008c00f001a0042020c00d05bd00fe00681d0807700340bc4037801a3b92018c00d023100b6006823280570034055402380b600aa00dc90f001d005e0c5800e8027181c007400d801e05cc006800f002e0a3c1648983155a022445d400d801e086c00b828f0592260c1f480130122003454c8001022a006c3bb8a470115006e00780df002e00e40868461001a054c420816d051e0b244c183e900c21ff43ea8919009e173c08181e30c8a160c0374017820201b406f8017001e003408e4017801e004c048802303c6057c14782c90036043c0168017021900b6009800d23fa054a00bc00d02a6003c3be8fb50026043c04283fd0eee13ac3ea846100a6057c14782c9003608b408d802f025e05c401687070baa02ec05e80dd0062040c00b8051022a12142af830925a100c623087030aca3c7200bc28f05924d742c98016805b04bc02a401b801e004c08792170846208c0f1800f242e108c00d859d011500762ce80a08037003c009822d023600bc20387f70f0200ec049805b025a006c84f81608037003c02d8013012200340968047025e427c0934017801e004c116872f023500568bc800e8027005400b8025003a078c7e4808b001e004c00d810e8027003c9b1821b022a1b4c00681530202167c5fa88310abe004c0b98036803b003c012801722f20a7c0b4401b8b8a08e2009c00f045a004c08d4017801a054c00a8025001e005c02088d3022a003c00b81570082234c928821b03c6) (ReplayFast.packedGroup 3 0x18001002201f4087400380020044002810f001a0054028872100a6000c316842d002500160038001000a01a402a8fbf023600c445182670035001600080110086001c00a80010022008402c800d00fa126c21680510026104c39087e500050006003802500020034004803f0076085c002813d021e00f401540098002085c087800d003200240058181010100260008217021e046c0028009134a0074502400b80ce089c0168189002a002c12a80450efe1dec13384c3097a108c44b808b003e0a544a28971038e0072000c217000e00947df811b0002056410d80690036099c0758030800300c47df810f163a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32539 : (runProg 6 (evenMask 217) (s32539,get4 s32539 0) p32539).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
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
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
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
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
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
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z852 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z947 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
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
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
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
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24] (by decide))
  have Z1367 := (m.upC 26 0 [24, 30] (by decide))
  have Z1368 := (m.upC 26 0 [24, 18] (by decide))
  have Z1369 := (m.upC 26 0 [24, 10] (by decide))
  have Z1372 := (m.upC 26 0 [30, 10] (by decide))
  have Z1373 := (m.upC 26 0 [30, 58] (by decide))
  have Z1375 := (m.upC 26 0 [18, 58] (by decide))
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
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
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
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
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
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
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
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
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
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1893 := (m.upC 36 1 [37, 4] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1902 := (m.upC 36 1 [44, 4] (by decide))
  have Z1903 := (m.upC 36 1 [52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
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
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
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
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2405 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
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
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2555 := (m.upC 49 0 [51, 57, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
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
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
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
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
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
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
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
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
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
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3343 := (m.bitC 2 2 (by decide))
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
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3763 := (m.conC 10 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3974 := (m.poolC true [7, 11] [4] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [4] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [4] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [4] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [4] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [4] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [4] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [4] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 41] [4] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 42] [4] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 47] [4] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 49] [4] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 50] [4] 1 0 (by decide))
  have Z4033 := (m.poolC true [7, 55] [4] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [4] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [4] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [4] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [4] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [4] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [4] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 42] [4] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 50] [4] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [4] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 28] [4] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 42] [4] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [4] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [4] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 28] [4] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [4] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [4] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 47] [4] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 49] [4] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 50] [4] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [4] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [4] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 50] [4] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [4] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [4] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [4] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 28] [4] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 42] [4] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 50] [4] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [4] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 28] [4] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [4] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [4] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 42] [4] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 47] [4] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 50] [4] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [4] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [4] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [4] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 42] [4] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 50] [4] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [4] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 41] [4] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 42] [4] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 49] [4] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 50] [4] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [4] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4558 := (m.poolC true [35, 42] [4] 1 0 (by decide))
  have Z4562 := (m.poolC true [35, 47] [4] 1 0 (by decide))
  have Z4563 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4570 := (m.poolC true [35, 50] [4] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [4] 1 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [4] 1 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [4] 1 0 (by decide))
  have Z4590 := (m.poolC true [41, 42] [4] 1 0 (by decide))
  have Z4602 := (m.poolC true [41, 50] [4] 1 0 (by decide))
  have Z4622 := (m.poolC true [42, 47] [4] 1 0 (by decide))
  have Z4626 := (m.poolC true [42, 49] [4] 1 0 (by decide))
  have Z4630 := (m.poolC true [42, 50] [4] 1 0 (by decide))
  have Z4634 := (m.poolC true [42, 55] [4] 1 0 (by decide))
  have Z4642 := (m.poolC true [42, 61] [4] 1 0 (by decide))
  have Z4646 := (m.poolC true [42, 62] [4] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [4] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [4] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [4] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [4] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [4] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [4] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [4] 1 0 (by decide))
  have Z4717 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [4] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5902 := (m.poolC false [20] [24, 58] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [58] 0 1 (by decide))
  have Z5965 := (m.poolC false [3, 12] [24] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5969 := (m.poolC false [3, 15] [24] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [58] 0 1 (by decide))
  have Z5973 := (m.poolC false [3, 17] [24] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5977 := (m.poolC false [3, 20] [24] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [24] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 20] [58] 0 1 (by decide))
  have Z5981 := (m.poolC false [3, 23] [24] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 45] [24] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6009 := (m.poolC false [3, 46] [24] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6021 := (m.poolC false [3, 54] [24] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 54] [58] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6049 := (m.poolC false [5, 20] [24] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [24] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [58] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6069 := (m.poolC false [5, 39] [24] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 39] [58] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6089 := (m.poolC false [5, 53] [24] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 53] [58] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [58] 0 1 (by decide))
  have Z6117 := (m.poolC false [6, 20] [24] 0 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [24] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [58] 0 1 (by decide))
  have Z6129 := (m.poolC false [6, 33] [24] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6131 := (m.poolC false [6, 33] [58] 0 0 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6233 := (m.poolC false [12, 15] [24] 0 0 (by decide))
  have Z6237 := (m.poolC false [12, 17] [24] 0 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6241 := (m.poolC false [12, 20] [24] 0 0 (by decide))
  have Z6242 := (m.poolC false [12, 20] [24] 1 0 (by decide))
  have Z6245 := (m.poolC false [12, 23] [24] 0 0 (by decide))
  have Z6249 := (m.poolC false [12, 29] [24] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6261 := (m.poolC false [12, 39] [24] 0 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6269 := (m.poolC false [12, 45] [24] 0 0 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6273 := (m.poolC false [12, 46] [24] 0 0 (by decide))
  have Z6274 := (m.poolC false [12, 46] [24] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6285 := (m.poolC false [12, 54] [24] 0 0 (by decide))
  have Z6289 := (m.poolC false [12, 63] [24] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6295 := (m.poolC false [15, 17] [58] 0 0 (by decide))
  have Z6297 := (m.poolC false [15, 20] [24] 0 0 (by decide))
  have Z6298 := (m.poolC false [15, 20] [24] 1 0 (by decide))
  have Z6299 := (m.poolC false [15, 20] [58] 0 0 (by decide))
  have Z6301 := (m.poolC false [15, 23] [24] 0 0 (by decide))
  have Z6303 := (m.poolC false [15, 23] [58] 0 0 (by decide))
  have Z6305 := (m.poolC false [15, 29] [24] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6317 := (m.poolC false [15, 39] [24] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6325 := (m.poolC false [15, 45] [24] 0 0 (by decide))
  have Z6329 := (m.poolC false [15, 46] [24] 0 0 (by decide))
  have Z6330 := (m.poolC false [15, 46] [24] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 46] [58] 0 1 (by decide))
  have Z6337 := (m.poolC false [15, 53] [24] 0 0 (by decide))
  have Z6339 := (m.poolC false [15, 53] [58] 0 0 (by decide))
  have Z6341 := (m.poolC false [15, 54] [24] 0 0 (by decide))
  have Z6343 := (m.poolC false [15, 54] [58] 0 0 (by decide))
  have Z6345 := (m.poolC false [15, 63] [24] 0 0 (by decide))
  have Z6349 := (m.poolC false [17, 20] [24] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 20] [24] 1 0 (by decide))
  have Z6353 := (m.poolC false [17, 23] [24] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6355 := (m.poolC false [17, 23] [58] 0 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [58] 0 1 (by decide))
  have Z6357 := (m.poolC false [17, 29] [24] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6369 := (m.poolC false [17, 39] [24] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6377 := (m.poolC false [17, 45] [24] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 46] [24] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6395 := (m.poolC false [17, 54] [58] 0 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6401 := (m.poolC false [20, 23] [24] 0 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [24] 1 0 (by decide))
  have Z6403 := (m.poolC false [20, 23] [58] 0 0 (by decide))
  have Z6405 := (m.poolC false [20, 29] [24] 0 0 (by decide))
  have Z6406 := (m.poolC false [20, 29] [24] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 33] [24] 1 0 (by decide))
  have Z6412 := (m.poolC false [20, 33] [58] 0 1 (by decide))
  have Z6417 := (m.poolC false [20, 39] [24] 0 0 (by decide))
  have Z6418 := (m.poolC false [20, 39] [24] 1 0 (by decide))
  have Z6419 := (m.poolC false [20, 39] [58] 0 0 (by decide))
  have Z6420 := (m.poolC false [20, 39] [58] 0 1 (by decide))
  have Z6425 := (m.poolC false [20, 45] [24] 0 0 (by decide))
  have Z6426 := (m.poolC false [20, 45] [24] 1 0 (by decide))
  have Z6429 := (m.poolC false [20, 46] [24] 0 0 (by decide))
  have Z6430 := (m.poolC false [20, 46] [24] 1 0 (by decide))
  have Z6431 := (m.poolC false [20, 46] [58] 0 0 (by decide))
  have Z6432 := (m.poolC false [20, 46] [58] 0 1 (by decide))
  have Z6438 := (m.poolC false [20, 53] [24] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 53] [58] 0 1 (by decide))
  have Z6441 := (m.poolC false [20, 54] [24] 0 0 (by decide))
  have Z6442 := (m.poolC false [20, 54] [24] 1 0 (by decide))
  have Z6445 := (m.poolC false [20, 63] [24] 0 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [24] 1 0 (by decide))
  have Z6449 := (m.poolC false [23, 29] [24] 0 0 (by decide))
  have Z6461 := (m.poolC false [23, 39] [24] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 45] [24] 0 0 (by decide))
  have Z6471 := (m.poolC false [23, 45] [58] 0 0 (by decide))
  have Z6473 := (m.poolC false [23, 46] [24] 0 0 (by decide))
  have Z6475 := (m.poolC false [23, 46] [58] 0 0 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6481 := (m.poolC false [23, 53] [24] 0 0 (by decide))
  have Z6483 := (m.poolC false [23, 53] [58] 0 0 (by decide))
  have Z6485 := (m.poolC false [23, 54] [24] 0 0 (by decide))
  have Z6487 := (m.poolC false [23, 54] [58] 0 0 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6489 := (m.poolC false [23, 63] [24] 0 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6509 := (m.poolC false [29, 45] [24] 0 0 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6513 := (m.poolC false [29, 46] [24] 0 0 (by decide))
  have Z6527 := (m.poolC false [29, 54] [58] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6609 := (m.poolC false [39, 46] [24] 0 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6625 := (m.poolC false [39, 63] [24] 0 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6627 := (m.poolC false [39, 63] [58] 0 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6670 := (m.poolC false [45, 63] [24] 1 0 (by decide))
  have Z6677 := (m.poolC false [46, 53] [24] 0 0 (by decide))
  have Z6679 := (m.poolC false [46, 53] [58] 0 0 (by decide))
  have Z6682 := (m.poolC false [46, 54] [24] 1 0 (by decide))
  have Z6683 := (m.poolC false [46, 54] [58] 0 0 (by decide))
  have Z6686 := (m.poolC false [46, 63] [24] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 45] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 46] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 20, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 20, 45] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 46] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 29, 46] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 33, 46] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 45, 46] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 45, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 45, 63] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 46, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 46, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  intro h8 h21 h38 h52 h56 h72 h74 h82 h85 h99 h103 h104 h108
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u27 := Z1360
  have u91 := Z1361
  have u35 := (R u99 Z1765 99)
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u97 := (R u101 (R u99 (R u65 Z1698 65) 99) 101)
  have good : Claims4 f s32539 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3670,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u27 Z941 27),(R Z5174 u56 56),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1726,(R Z6622 u104 104),Z1726,Z1726⟩,⟨Z2792,(R (R Z7327 u21 21) u85 85),Z2792,Z2792⟩⟩,⟨⟨(R Z192 u72 72),(R (R Z4010 u8 8) u72 72),(R Z192 u72 72),(R Z192 u72 72)⟩,⟨Z1194,Z5776,Z1194,Z1194⟩,⟨Z2117,(R Z6796 u82 82),Z2117,Z2117⟩,⟨(R u121 Z2975 121),(R Z7466 u104 104),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R u74 Z602 74),Z4534,(R u74 Z602 74),(R u74 Z602 74)⟩,⟨(R u91 Z1391 91),(R (R Z6117 u21 21) u85 85),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2325,(R (R Z6933 u21 21) u85 85),Z2325,Z2325⟩,⟨Z3211,(R (R (R Z7589 u21 21) u85 85) u104 104),Z3211,Z3211⟩⟩,⟨⟨Z744,(R (R Z4800 u8 8) u72 72),Z744,Z744⟩,⟨Z1540,(R Z6377 u82 82),Z1540,Z1540⟩,⟨Z2477,Z7072,Z2477,Z2477⟩,⟨Z3380,Z7846,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3749,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u52 Z1002 52),Z5321,(R u52 Z1002 52),(R u52 Z1002 52)⟩,⟨(R (R u99 (R Z1817 u97 97) 99) u103 103),Z6716,(R (R u99 (R Z1817 u97 97) 99) u103 103),(R (R u99 (R Z1817 u97 97) 99) u103 103)⟩,⟨(R Z2827 u56 56),(R Z7374 u104 104),(R Z2827 u56 56),(R Z2827 u56 56)⟩⟩,⟨⟨(R Z297 u72 72),Z4094,(R Z297 u72 72),(R Z297 u72 72)⟩,⟨Z1234,Z5958,Z1234,Z1234⟩,⟨(R u74 Z2162 74),Z6819,(R u74 Z2162 74),(R u74 Z2162 74)⟩,⟨Z3052,(R (R (R Z7496 u21 21) u82 82) u85 85),Z3052,Z3052⟩⟩,⟨⟨Z648,Z4630,Z648,Z648⟩,⟨(R u91 Z1424 91),(R (R Z6241 u21 21) u85 85),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2367,(R Z6957 u82 82),Z2367,Z2367⟩,⟨Z3264,(R (R Z7625 u21 21) u85 85),Z3264,Z3264⟩⟩,⟨⟨Z765,(R (R Z4835 u8 8) u72 72),Z765,Z765⟩,⟨(R u27 Z1564 27),(R (R (R Z6419 u21 21) u85 85) u104 104),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2573,(R (R Z7097 u21 21) u85 85),Z2573,Z2573⟩,Z3460⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z3823,(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,⟨Z1108,Z5431,Z1108,Z1108⟩,⟨(R u101 Z1892 101),Z6736,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨Z2889,(R Z7408 u82 82),Z2889,Z2889⟩⟩,⟨⟨(R u74 (R u65 Z434 65) 74),Z4294,(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,⟨(R u121 (R u91 Z1295 91) 121),(R Z5998 u104 104),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u108 Z2257 108),(R Z6860 u104 104),(R u108 Z2257 108),(R u108 Z2257 108)⟩,⟨(R u121 Z3144 121),(R Z7526 u82 82),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z691,Z4730,Z691,Z691⟩,⟨(R Z1498 u85 85),(R (R Z6297 u21 21) u85 85),(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨Z2407,Z6981,Z2407,Z2407⟩,⟨Z3301,Z7676,Z3301,Z3301⟩⟩,⟨⟨Z787,(R (R (R Z4885 u8 8) u56 56) u72 72),Z787,Z787⟩,⟨Z1608,(R Z6462 u104 104),Z1608,Z1608⟩,⟨(R u52 Z2662 52),Z7131,(R u52 Z2662 52),(R u52 Z2662 52)⟩,Z3542⟩⟩,⟨⟨⟨(R u99 (R u65 Z127 65) 99),Z3875,(R u99 (R u65 Z127 65) 99),(R u99 (R u65 Z127 65) 99)⟩,⟨(R Z1145 u85 85),(R Z5583 u56 56),(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨(R u37 Z1972 37),Z6774,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R u121 Z2938 121),Z7431,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u27 Z522 27),Z4438,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u27 Z1373 27),Z6056,(R u27 Z1373 27),(R u27 Z1373 27)⟩,⟨(R u108 Z2274 108),Z6889,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z3192,(R Z7566 u82 82),Z3192,Z3192⟩⟩,⟨⟨Z713,(R (R Z4777 u8 8) u72 72),Z713,Z713⟩,⟨Z1517,Z6339,Z1517,Z1517⟩,⟨Z2443,Z7026,Z2443,Z2443⟩,⟨Z3331,Z7762,Z3331,Z3331⟩⟩,⟨⟨Z826,Z5072,Z826,Z826⟩,⟨Z1644,Z6527,Z1644,Z1644⟩,⟨(R u101 Z2740 101),Z7297,(R u101 Z2740 101),(R u101 Z2740 101)⟩,Z3603⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3692,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u91 Z964 91),(R Z5187 u56 56),(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R Z1737 u38 38),(R Z6627 u104 104),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2797,(R Z7335 u104 104),Z2797,Z2797⟩⟩,⟨⟨(R u37 (R u1 Z212 1) 37),(R (R Z4026 u8 8) u72 72),(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨(R Z1198 u85 85),(R Z5819 u56 56),(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u108 Z2144 108),(R Z6803 u82 82),(R u108 Z2144 108),(R u108 Z2144 108)⟩,⟨(R u121 Z2979 121),Z7477,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u108 (R u74 Z606 74) 108),Z4558,(R u108 (R u74 Z606 74) 108),(R u108 (R u74 Z606 74) 108)⟩,⟨(R u27 Z1396 27),Z6129,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2339,Z6941,Z2339,Z2339⟩,⟨Z3239,(R (R Z7595 u21 21) u85 85),Z3239,Z3239⟩⟩,⟨⟨Z751,(R (R Z4807 u8 8) u72 72),Z751,Z751⟩,⟨Z1544,(R Z6394 u82 82),Z1544,Z1544⟩,⟨(R u121 Z2519 121),Z7081,(R u121 Z2519 121),(R u121 Z2519 121)⟩,Z3386⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3756,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u52 Z1009 52),(R Z5348 u56 56),(R u52 Z1009 52),(R u52 Z1009 52)⟩,⟨(R u52 Z1834 52),Z6720,(R u52 Z1834 52),(R u52 Z1834 52)⟩,⟨Z2836,Z7385,Z2836,Z2836⟩⟩,⟨⟨(R Z322 u8 8),Z4190,(R Z322 u8 8),(R Z322 u8 8)⟩,⟨Z1249,Z5969,Z1249,Z1249⟩,⟨(R u108 Z2197 108),Z6826,(R u108 Z2197 108),(R u108 Z2197 108)⟩,⟨(R u108 Z3097 108),(R Z7502 u82 82),(R u108 Z3097 108),(R u108 Z3097 108)⟩⟩,⟨⟨Z669,Z4650,Z669,Z669⟩,⟨(R u91 Z1428 91),Z6254,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2377,(R (R (R Z6963 u21 21) u85 85) u104 104),Z2377,Z2377⟩,⟨Z3270,Z7640,Z3270,Z3270⟩⟩,⟨⟨Z771,(R (R Z4846 u8 8) u72 72),Z771,Z771⟩,⟨(R u27 Z1572 27),(R (R Z6429 u21 21) u85 85),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R (R Z2590 u82 82) u116 116),(R (R Z7104 u21 21) u85 85),(R (R Z2590 u82 82) u116 116),(R (R Z2590 u82 82) u116 116)⟩,Z3469⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3835,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1112,Z5452,Z1112,Z1112⟩,⟨(R u101 Z1903 101),Z6743,(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨(R (R Z2908 u104 104) u116 116),(R (R Z7412 u21 21) u85 85),(R (R Z2908 u104 104) u116 116),(R (R Z2908 u104 104) u116 116)⟩⟩,⟨⟨(R u65 Z450 65),Z4342,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1329,Z6009,Z1329,Z1329⟩,⟨(R u108 Z2261 108),Z6871,(R u108 Z2261 108),(R u108 Z2261 108)⟩,⟨Z3158,(R (R Z7541 u82 82) u104 104),Z3158,Z3158⟩⟩,⟨⟨Z701,(R (R (R Z4747 u8 8) u56 56) u72 72),Z701,Z701⟩,⟨Z1502,Z6303,Z1502,Z1502⟩,⟨Z2418,Z6995,Z2418,Z2418⟩,⟨Z3311,Z7695,Z3311,Z3311⟩⟩,⟨⟨(R Z799 u8 8),(R (R Z4891 u8 8) u72 72),(R Z799 u8 8),(R Z799 u8 8)⟩,⟨Z1620,Z6475,Z1620,Z1620⟩,⟨(R (R u52 Z2672 52) u56 56),Z7136,(R (R u52 Z2672 52) u56 56),(R (R u52 Z2672 52) u56 56)⟩,Z3563⟩⟩,⟨⟨⟨Z151,Z3881,Z151,Z151⟩,⟨Z1158,(R Z5634 u56 56),Z1158,Z1158⟩,⟨(R (R Z2032 u38 38) u56 56),(R (R Z6780 u21 21) u85 85),(R (R Z2032 u38 38) u56 56),(R (R Z2032 u38 38) u56 56)⟩,⟨(R u121 Z2943 121),Z7439,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u91 Z550 91),(R Z4454 u56 56),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u91 Z1378 91),(R Z6071 u104 104),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u37 Z2285 37),Z6896,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨Z3197,(R (R Z7572 u21 21) u85 85),Z3197,Z3197⟩⟩,⟨⟨Z717,(R (R Z4787 u8 8) u72 72),Z717,Z717⟩,⟨Z1524,(R (R (R Z6349 u21 21) u82 82) u85 85),Z1524,Z1524⟩,⟨Z2450,(R Z7054 u82 82),Z2450,Z2450⟩,⟨Z3340,(R Z7805 u104 104),Z3340,Z3340⟩⟩,⟨⟨(R Z852 u21 21),Z5086,(R Z852 u21 21),(R Z852 u21 21)⟩,⟨Z1649,Z6552,Z1649,Z1649⟩,⟨Z2760,(R Z7309 u82 82),Z2760,Z2760⟩,Z3616⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3716,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u91 Z977 91),Z5257,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R Z1761 u97 97),Z6670,(R Z1761 u97 97),(R Z1761 u97 97)⟩,⟨Z2803,Z7350,Z2803,Z2803⟩⟩,⟨⟨Z247,(R (R (R Z4035 u8 8) u56 56) u72 72),Z247,Z247⟩,⟨Z1202,(R Z5848 u56 56),Z1202,Z1202⟩,⟨(R u74 Z2150 74),(R (R Z6807 u21 21) u85 85),(R u74 Z2150 74),(R u74 Z2150 74)⟩,⟨(R u57 (R u27 Z3003 27) 57),Z7482,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R u108 Z611 108),(R Z4574 u56 56),(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R u27 Z1400 27),Z6150,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2348,(R (R (R Z6946 u21 21) u82 82) u85 85),Z2348,Z2348⟩,⟨Z3247,(R (R (R Z7609 u21 21) u85 85) u104 104),Z3247,Z3247⟩⟩,⟨⟨Z755,(R (R Z4821 u8 8) u72 72),Z755,Z755⟩,⟨Z1549,(R (R Z6402 u21 21) u85 85),Z1549,Z1549⟩,⟨(R Z2537 u97 97),(R Z7085 u82 82),(R Z2537 u97 97),(R Z2537 u97 97)⟩,Z3432⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3794,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R Z1037 u82 82) u116 116),(R Z5378 u56 56),(R (R Z1037 u82 82) u116 116),(R (R Z1037 u82 82) u116 116)⟩,⟨(R u108 (R u99 Z1853 99) 108),Z6726,(R u108 (R u99 Z1853 99) 108),(R u108 (R u99 Z1853 99) 108)⟩,⟨Z2843,Z7395,Z2843,Z2843⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z4226,(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨(R Z1253 u72 72),(R (R Z5977 u21 21) u85 85),(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨(R u108 (R u99 Z2205 99) 108),Z6837,(R u108 (R u99 Z2205 99) 108),(R u108 (R u99 Z2205 99) 108)⟩,⟨(R u57 Z3112 57),(R Z7509 u82 82),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z674,Z4666,Z674,Z674⟩,⟨Z1447,Z6270,Z1447,Z1447⟩,⟨Z2381,(R (R Z6969 u21 21) u85 85),Z2381,Z2381⟩,⟨Z3277,Z7649,Z3277,Z3277⟩⟩,⟨⟨Z775,(R (R Z4858 u8 8) u72 72),Z775,Z775⟩,⟨(R u91 Z1586 91),(R (R Z6438 u21 21) u85 85),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2594,Z7112,Z2594,Z2594⟩,Z3483⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3859,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z1117 u21 21),Z5463,(R Z1117 u21 21),(R Z1117 u21 21)⟩,⟨(R u101 Z1938 101),Z6764,(R u101 Z1938 101),(R u101 Z1938 101)⟩,⟨(R u57 Z2918 57),(R (R Z7418 u21 21) u85 85),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u74 Z503 74),Z4370,(R u74 Z503 74),(R u74 Z503 74)⟩,⟨(R u74 Z1349 74),Z6022,(R u74 Z1349 74),(R u74 Z1349 74)⟩,⟨(R u108 Z2266 108),Z6876,(R u108 Z2266 108),(R u108 Z2266 108)⟩,⟨Z3175,(R Z7552 u82 82),Z3175,Z3175⟩⟩,⟨⟨Z705,(R (R Z4761 u8 8) u72 72),Z705,Z705⟩,⟨Z1506,(R Z6317 u104 104),Z1506,Z1506⟩,⟨(R Z2430 u103 103),(R Z7010 u104 104),(R Z2430 u103 103),(R Z2430 u103 103)⟩,⟨Z3315,(R Z7743 u104 104),Z3315,Z3315⟩⟩,⟨⟨Z806,(R (R (R Z4899 u8 8) u56 56) u72 72),Z806,Z806⟩,⟨Z1627,Z6485,Z1627,Z1627⟩,⟨(R u37 Z2706 37),Z7162,(R u37 Z2706 37),(R u37 Z2706 37)⟩,Z3574⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3891,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R Z1170 u21 21),(R Z5734 u56 56),(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨(R (R (R Z2037 u8 8) u38 38) u56 56),(R Z6785 u104 104),(R (R (R Z2037 u8 8) u38 38) u56 56),(R (R (R Z2037 u8 8) u38 38) u56 56)⟩,⟨(R u57 Z2950 57),Z7447,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z565,Z4482,Z565,Z565⟩,⟨(R u91 Z1382 91),Z6089,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u101 Z2307 101),(R (R Z6919 u21 21) u85 85),(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨Z3201,(R (R Z7577 u21 21) u85 85),Z3201,Z3201⟩⟩,⟨⟨Z728,(R (R Z4792 u8 8) u72 72),Z728,Z728⟩,⟨Z1528,(R Z6355 u82 82),Z1528,Z1528⟩,⟨(R u108 Z2462 108),Z7058,(R u108 Z2462 108),(R u108 Z2462 108)⟩,⟨Z3352,(R Z7810 u104 104),Z3352,Z3352⟩⟩,⟨⟨Z894,Z5115,Z894,Z894⟩,⟨Z1653,Z6566,Z1653,Z1653⟩,⟨(R (R Z2776 u38 38) u56 56),(R Z7315 u82 82),(R (R Z2776 u38 38) u56 56),(R (R Z2776 u38 38) u56 56)⟩,Z3635⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3742,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z989,(R Z5309 u56 56),Z989,Z989⟩,⟨(R (R u99 (R Z1812 u97 97) 99) u103 103),Z6683,(R (R u99 (R Z1812 u97 97) 99) u103 103),(R (R u99 (R Z1812 u97 97) 99) u103 103)⟩,⟨Z2817,Z7360,Z2817,Z2817⟩⟩,⟨⟨(R Z272 u38 38),Z4058,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R (R Z1225 u8 8) u56 56),(R Z5870 u56 56),(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,⟨(R u108 Z2157 108),(R (R Z6813 u21 21) u85 85),(R u108 Z2157 108),(R u108 Z2157 108)⟩,⟨(R u121 (R u91 Z3029 91) 121),(R (R (R Z7490 u21 21) u82 82) u85 85),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z642,Z4590,Z642,Z642⟩,⟨(R u27 Z1404 27),Z6166,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R Z2354 u38 38),(R (R Z6951 u82 82) u104 104),(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨Z3259,(R (R Z7620 u21 21) u85 85),Z3259,Z3259⟩⟩,⟨⟨Z760,(R (R Z4827 u8 8) u72 72),Z760,Z760⟩,⟨Z1553,(R (R Z6410 u21 21) u85 85),Z1553,Z1553⟩,⟨(R u52 Z2554 52),(R Z7093 u82 82),(R u52 Z2554 52),(R u52 Z2554 52)⟩,Z3441⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3813,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R Z1041 u82 82) u116 116),Z5401,(R (R Z1041 u82 82) u116 116),(R (R Z1041 u82 82) u116 116)⟩,⟨(R u37 Z1881 37),Z6732,(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨(R Z2856 u103 103),(R Z7401 u82 82),(R Z2856 u103 103),(R Z2856 u103 103)⟩⟩,⟨⟨Z406,Z4270,Z406,Z406⟩,⟨(R u57 (R u27 Z1269 27) 57),Z5982,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u108 Z2252 108),Z6846,(R u108 Z2252 108),(R u108 Z2252 108)⟩,⟨(R u121 Z3137 121),(R Z7519 u82 82),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z681,Z4702,Z681,Z681⟩,⟨Z1477,Z6285,Z1477,Z1477⟩,⟨Z2403,Z6976,Z2403,Z2403⟩,⟨(R Z3288 u56 56),(R Z7664 u104 104),(R Z3288 u56 56),(R Z3288 u56 56)⟩⟩,⟨⟨Z780,(R (R (R Z4872 u8 8) u56 56) u72 72),Z780,Z780⟩,⟨(R u91 Z1596 91),(R (R Z6445 u21 21) u85 85),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u52 Z2649 52),Z7118,(R u52 Z2649 52),(R u52 Z2649 52)⟩,Z3527⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3866,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1141,(R Z5495 u56 56),Z1141,Z1141⟩,⟨(R Z1957 u104 104),Z6768,(R Z1957 u104 104),(R Z1957 u104 104)⟩,⟨(R u121 Z2932 121),Z7424,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u74 Z509 74),Z4414,(R u74 Z509 74),(R u74 Z509 74)⟩,⟨(R u27 Z1367 27),(R Z6046 u82 82),(R u27 Z1367 27),(R u27 Z1367 27)⟩,⟨(R u108 Z2270 108),Z6883,(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨Z3181,(R Z7559 u82 82),Z3181,Z3181⟩⟩,⟨⟨(R u74 Z709 74),(R (R Z4770 u8 8) u72 72),(R u74 Z709 74),(R u74 Z709 74)⟩,⟨Z1511,Z6329,Z1511,Z1511⟩,⟨Z2435,(R Z7015 u104 104),Z2435,Z2435⟩,⟨Z3321,Z7757,Z3321,Z3321⟩⟩,⟨⟨Z815,Z4910,Z815,Z815⟩,⟨Z1635,Z6494,Z1635,Z1635⟩,⟨(R u101 Z2729 101),Z7170,(R u101 Z2729 101),(R u101 Z2729 101)⟩,Z3591⟩⟩,⟨⟨⟨(R Z188 u72 72),(R (R Z3990 u8 8) u72 72),(R Z188 u72 72),(R Z188 u72 72)⟩,⟨Z1182,(R Z5748 u56 56),Z1182,Z1182⟩,⟨(R u121 Z2096 121),Z6791,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u57 Z2954 57),Z7452,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u74 Z592 74),Z4518,(R u74 Z592 74),(R u74 Z592 74)⟩,⟨(R u91 Z1387 91),Z6106,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u101 Z2316 101),Z6927,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨Z3207,(R (R Z7583 u21 21) u85 85),Z3207,Z3207⟩⟩,⟨⟨Z735,(R (R Z4796 u8 8) u72 72),Z735,Z735⟩,⟨Z1535,(R Z6362 u82 82),Z1535,Z1535⟩,⟨(R u108 Z2468 108),(R Z7068 u82 82),(R u108 Z2468 108),(R u108 Z2468 108)⟩,⟨Z3373,Z7834,Z3373,Z3373⟩⟩,⟨⟨Z906,Z5141,Z906,Z906⟩,⟨Z1657,(R Z6608 u104 104),Z1657,Z1657⟩,⟨Z2781,(R (R Z7320 u21 21) u85 85),Z2781,Z2781⟩,Z3661⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3689,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u27 Z947 27),(R Z5179 u56 56),(R u27 Z947 27),(R u27 Z947 27)⟩,⟨(R Z1733 u38 38),(R Z6624 u104 104),(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨Z2793,(R (R Z7329 u21 21) u85 85),Z2793,Z2793⟩⟩,⟨⟨(R Z193 u72 72),(R (R Z4014 u8 8) u72 72),(R Z193 u72 72),(R Z193 u72 72)⟩,⟨(R Z1195 u85 85),Z5796,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨Z2122,(R (R Z6798 u82 82) u104 104),Z2122,Z2122⟩,⟨(R u121 Z2976 121),(R Z7467 u104 104),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u74 Z603 74),(R Z4538 u56 56),(R u74 Z603 74),(R u74 Z603 74)⟩,⟨(R u91 Z1392 91),(R (R Z6118 u21 21) u85 85),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2329,Z6934,Z2329,Z2329⟩,⟨Z3219,(R (R Z7591 u21 21) u85 85),Z3219,Z3219⟩⟩,⟨⟨Z747,(R (R Z4801 u8 8) u72 72),Z747,Z747⟩,⟨Z1541,(R Z6378 u82 82),Z1541,Z1541⟩,⟨(R u108 Z2480 108),Z7077,(R u108 Z2480 108),(R u108 Z2480 108)⟩,⟨Z3382,Z7848,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3750,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1003,Z5322,Z1003,Z1003⟩,⟨Z1818,(R Z6717 u82 82),Z1818,Z1818⟩,⟨(R Z2829 u56 56),(R Z7375 u104 104),(R Z2829 u56 56),(R Z2829 u56 56)⟩⟩,⟨⟨Z298,Z4102,Z298,Z298⟩,⟨Z1236,Z5960,Z1236,Z1236⟩,⟨Z2170,(R Z6821 u104 104),Z2170,Z2170⟩,⟨(R Z3075 u44 44),(R (R (R Z7498 u21 21) u82 82) u85 85),(R Z3075 u44 44),(R Z3075 u44 44)⟩⟩,⟨⟨Z665,(R Z4634 u56 56),Z665,Z665⟩,⟨(R u91 Z1425 91),(R (R Z6242 u21 21) u85 85),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2371,(R (R Z6959 u21 21) u85 85),Z2371,Z2371⟩,⟨Z3265,(R (R Z7626 u21 21) u85 85),Z3265,Z3265⟩⟩,⟨⟨Z766,(R (R Z4838 u8 8) u72 72),Z766,Z766⟩,⟨(R u27 Z1566 27),(R (R (R Z6420 u21 21) u85 85) u104 104),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2584,(R (R (R Z7099 u21 21) u85 85) u104 104),Z2584,Z2584⟩,Z3462⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3824,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1109,Z5432,Z1109,Z1109⟩,⟨(R u101 Z1893 101),Z6737,(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨Z2894,(R Z7409 u82 82),Z2894,Z2894⟩⟩,⟨⟨(R u74 (R u65 Z437 65) 74),(R Z4298 u56 56),(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R Z6000 u104 104),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u108 Z2258 108),(R Z6861 u104 104),(R u108 Z2258 108),(R u108 Z2258 108)⟩,⟨(R u121 Z3149 121),(R Z7529 u82 82),(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨(R u74 Z698 74),(R (R Z4733 u8 8) u72 72),(R u74 Z698 74),(R u74 Z698 74)⟩,⟨(R Z1499 u85 85),(R (R Z6298 u21 21) u85 85),(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2411,Z6982,Z2411,Z2411⟩,⟨Z3305,Z7679,Z3305,Z3305⟩⟩,⟨⟨Z790,(R (R Z4887 u8 8) u72 72),Z790,Z790⟩,⟨Z1616,Z6469,Z1616,Z1616⟩,⟨(R u52 Z2663 52),Z7132,(R u52 Z2663 52),(R u52 Z2663 52)⟩,Z3545⟩⟩,⟨⟨⟨(R u99 (R u65 Z129 65) 99),Z3876,(R u99 (R u65 Z129 65) 99),(R u99 (R u65 Z129 65) 99)⟩,⟨(R (R Z1146 u82 82) u85 85),Z5587,(R (R Z1146 u82 82) u85 85),(R (R Z1146 u82 82) u85 85)⟩,⟨(R u37 Z1973 37),Z6776,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R u121 Z2939 121),Z7432,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u27 Z531 27),Z4442,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u27 Z1375 27),Z6062,(R u27 Z1375 27),(R u27 Z1375 27)⟩,⟨(R u108 Z2275 108),Z6890,(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨Z3193,(R (R Z7567 u21 21) u85 85),Z3193,Z3193⟩⟩,⟨⟨(R u74 Z714 74),(R (R (R Z4780 u8 8) u56 56) u72 72),(R u74 Z714 74),(R u74 Z714 74)⟩,⟨Z1520,Z6341,Z1520,Z1520⟩,⟨Z2444,Z7028,Z2444,Z2444⟩,⟨Z3333,Z7767,Z3333,Z3333⟩⟩,⟨⟨(R Z827 u72 72),Z5079,(R Z827 u72 72),(R Z827 u72 72)⟩,⟨Z1646,(R Z6538 u104 104),Z1646,Z1646⟩,⟨(R Z2748 u85 85),(R Z7299 u104 104),(R Z2748 u85 85),(R Z2748 u85 85)⟩,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3694,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u91 Z967 91),(R Z5188 u56 56),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1752,(R Z6628 u104 104),Z1752,Z1752⟩,⟨Z2800,Z7337,Z2800,Z2800⟩⟩,⟨⟨(R u101 (R u65 Z227 65) 101),(R (R Z4030 u8 8) u72 72),(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨Z1199,Z5841,Z1199,Z1199⟩,⟨(R u108 Z2145 108),(R Z6804 u82 82),(R u108 Z2145 108),(R u108 Z2145 108)⟩,⟨(R u121 Z2980 121),Z7478,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R u108 (R u74 Z607 74) 108),Z4562,(R u108 (R u74 Z607 74) 108),(R u108 (R u74 Z607 74) 108)⟩,⟨(R u27 Z1397 27),Z6130,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2341,Z6943,Z2341,Z2341⟩,⟨Z3240,(R (R Z7596 u21 21) u85 85),Z3240,Z3240⟩⟩,⟨⟨Z752,(R (R (R Z4809 u8 8) u56 56) u72 72),Z752,Z752⟩,⟨Z1546,(R Z6395 u82 82),Z1546,Z1546⟩,⟨(R u121 Z2525 121),(R (R (R Z7082 u21 21) u82 82) u85 85),(R u121 Z2525 121),(R u121 Z2525 121)⟩,Z3388⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u97 97),Z3757,(R (R u65 Z34 65) u97 97),(R (R u65 Z34 65) u97 97)⟩,⟨Z1021,Z5363,Z1021,Z1021⟩,⟨(R u52 Z1837 52),Z6721,(R u52 Z1837 52),(R u52 Z1837 52)⟩,⟨Z2837,Z7386,Z2837,Z2837⟩⟩,⟨⟨(R Z323 u8 8),Z4206,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R Z1250 u72 72),Z5972,(R Z1250 u72 72),(R Z1250 u72 72)⟩,⟨(R u108 (R u99 Z2198 99) 108),Z6827,(R u108 (R u99 Z2198 99) 108),(R u108 (R u99 Z2198 99) 108)⟩,⟨(R Z3100 u116 116),(R (R Z7504 u82 82) u104 104),(R Z3100 u116 116),(R Z3100 u116 116)⟩⟩,⟨⟨Z670,Z4654,Z670,Z670⟩,⟨(R u91 Z1429 91),(R Z6261 u104 104),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2378,(R (R Z6965 u21 21) u85 85),Z2378,Z2378⟩,⟨Z3271,(R Z7644 u104 104),Z3271,Z3271⟩⟩,⟨⟨Z772,(R (R Z4853 u8 8) u72 72),Z772,Z772⟩,⟨(R u91 Z1580 91),(R (R Z6430 u21 21) u85 85),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R (R Z2591 u82 82) u116 116),(R (R Z7105 u21 21) u85 85),(R (R Z2591 u82 82) u116 116),(R (R Z2591 u82 82) u116 116)⟩,Z3470⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3837,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1113,(R Z5460 u56 56),Z1113,Z1113⟩,⟨(R (R u101 (R Z1904 u97 97) 101) u103 103),Z6745,(R (R u101 (R Z1904 u97 97) 101) u103 103),(R (R u101 (R Z1904 u97 97) 101) u103 103)⟩,⟨(R Z2909 u104 104),(R (R Z7413 u21 21) u85 85),(R Z2909 u104 104),(R Z2909 u104 104)⟩⟩,⟨⟨(R u74 Z492 74),Z4350,(R u74 Z492 74),(R u74 Z492 74)⟩,⟨(R Z1330 u10 10),Z6010,(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨(R u108 Z2263 108),Z6872,(R u108 Z2263 108),(R u108 Z2263 108)⟩,⟨Z3172,(R (R Z7543 u82 82) u104 104),Z3172,Z3172⟩⟩,⟨⟨(R u74 Z702 74),(R (R Z4751 u8 8) u72 72),(R u74 Z702 74),(R u74 Z702 74)⟩,⟨Z1503,Z6305,Z1503,Z1503⟩,⟨Z2421,Z6996,Z2421,Z2421⟩,⟨Z3312,Z7720,Z3312,Z3312⟩⟩,⟨⟨(R Z801 u8 8),(R (R Z4892 u8 8) u72 72),(R Z801 u8 8),(R Z801 u8 8)⟩,⟨Z1621,Z6476,Z1621,Z1621⟩,⟨(R (R u52 Z2673 52) u56 56),(R Z7150 u104 104),(R (R u52 Z2673 52) u56 56),(R (R u52 Z2673 52) u56 56)⟩,Z3564⟩⟩,⟨⟨⟨Z161,Z3883,Z161,Z161⟩,⟨Z1167,(R Z5659 u56 56),Z1167,Z1167⟩,⟨(R (R Z2033 u8 8) u38 38),Z6781,(R (R Z2033 u8 8) u38 38),(R (R Z2033 u8 8) u38 38)⟩,⟨(R u121 Z2945 121),Z7441,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u91 Z555 91),Z4462,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u91 Z1379 91),(R Z6072 u104 104),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u37 Z2290 37),Z6898,(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨Z3198,(R (R Z7573 u21 21) u85 85),Z3198,Z3198⟩⟩,⟨⟨Z721,(R (R Z4788 u8 8) u72 72),Z721,Z721⟩,⟨Z1525,(R (R (R Z6350 u21 21) u82 82) u85 85),Z1525,Z1525⟩,⟨Z2451,(R (R Z7055 u21 21) u85 85),Z2451,Z2451⟩,⟨Z3341,(R Z7806 u104 104),Z3341,Z3341⟩⟩,⟨⟨(R u65 Z872 65),Z5089,(R u65 Z872 65),(R u65 Z872 65)⟩,⟨Z1650,Z6558,Z1650,Z1650⟩,⟨Z2762,(R Z7310 u82 82),Z2762,Z2762⟩,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3718,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u91 Z980 91),(R Z5264 u56 56),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R Z1762 u97 97),Z6677,(R Z1762 u97 97),(R Z1762 u97 97)⟩,⟨Z2804,Z7351,Z2804,Z2804⟩⟩,⟨⟨(R (R Z269 u8 8) u38 38),(R (R Z4038 u8 8) u72 72),(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨Z1206,(R Z5849 u56 56),Z1206,Z1206⟩,⟨(R u108 Z2154 108),(R (R Z6808 u21 21) u85 85),(R u108 Z2154 108),(R u108 Z2154 108)⟩,⟨(R u57 (R u27 Z3012 27) 57),Z7486,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z618,(R Z4575 u56 56),Z618,Z618⟩,⟨(R u27 Z1401 27),Z6158,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R Z2350 u38 38),(R Z6947 u82 82),(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨Z3251,(R (R (R Z7610 u21 21) u85 85) u104 104),Z3251,Z3251⟩⟩,⟨⟨Z757,(R (R (R Z4822 u8 8) u56 56) u72 72),Z757,Z757⟩,⟨Z1550,(R (R Z6403 u21 21) u85 85),Z1550,Z1550⟩,⟨Z2541,(R Z7089 u82 82),Z2541,Z2541⟩,Z3433⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3799,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z1038 u82 82) u116 116),Z5383,(R (R Z1038 u82 82) u116 116),(R (R Z1038 u82 82) u116 116)⟩,⟨(R u108 Z1859 108),Z6728,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨Z2850,(R (R (R Z7398 u21 21) u82 82) u85 85),Z2850,Z2850⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z4254,(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨Z1254,(R (R Z5978 u21 21) u85 85),Z1254,Z1254⟩,⟨(R u99 Z2207 99),(R Z6840 u104 104),(R u99 Z2207 99),(R u99 Z2207 99)⟩,⟨(R u57 Z3118 57),(R Z7510 u82 82),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z675,Z4670,Z675,Z675⟩,⟨(R Z1469 u21 21),Z6273,(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨Z2382,(R (R Z6970 u21 21) u85 85),Z2382,Z2382⟩,⟨Z3280,Z7650,Z3280,Z3280⟩⟩,⟨⟨Z776,(R (R Z4861 u8 8) u72 72),Z776,Z776⟩,⟨(R u91 Z1590 91),(R (R Z6440 u21 21) u85 85),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u99 Z2632 99),Z7113,(R u99 Z2632 99),(R u99 Z2632 99)⟩,Z3489⟩⟩,⟨⟨⟨(R Z113 u35 35),Z3860,(R Z113 u35 35),(R Z113 u35 35)⟩,⟨Z1135,Z5467,Z1135,Z1135⟩,⟨(R u101 Z1939 101),(R Z6765 u82 82),(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨(R u57 Z2925 57),(R (R Z7420 u21 21) u85 85),(R u57 Z2925 57),(R u57 Z2925 57)⟩⟩,⟨⟨(R u74 Z506 74),Z4374,(R u74 Z506 74),(R u74 Z506 74)⟩,⟨(R u74 Z1352 74),Z6023,(R u74 Z1352 74),(R u74 Z1352 74)⟩,⟨(R u108 Z2267 108),Z6877,(R u108 Z2267 108),(R u108 Z2267 108)⟩,⟨Z3178,(R Z7554 u82 82),Z3178,Z3178⟩⟩,⟨⟨Z706,(R (R (R Z4764 u8 8) u56 56) u72 72),Z706,Z706⟩,⟨Z1507,(R Z6318 u104 104),Z1507,Z1507⟩,⟨(R Z2432 u103 103),(R Z7011 u104 104),(R Z2432 u103 103),(R Z2432 u103 103)⟩,⟨Z3316,(R Z7746 u104 104),Z3316,Z3316⟩⟩,⟨⟨Z807,(R (R (R Z4900 u8 8) u56 56) u72 72),Z807,Z807⟩,⟨Z1628,Z6487,Z1628,Z1628⟩,⟨(R u37 Z2708 37),Z7164,(R u37 Z2708 37),(R u37 Z2708 37)⟩,Z3575⟩⟩,⟨⟨⟨(R Z166 u8 8),(R (R Z3974 u8 8) u72 72),(R Z166 u8 8),(R Z166 u8 8)⟩,⟨(R Z1174 u21 21),Z5737,(R Z1174 u21 21),(R Z1174 u21 21)⟩,⟨(R u57 Z2067 57),Z6787,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u57 Z2951 57),Z7448,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R (R Z588 u10 10) u44 44),Z4494,(R (R Z588 u10 10) u44 44),(R (R Z588 u10 10) u44 44)⟩,⟨(R u91 Z1383 91),Z6091,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u101 Z2310 101),Z6920,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨Z3204,(R (R Z7578 u21 21) u85 85),Z3204,Z3204⟩⟩,⟨⟨Z729,(R (R Z4793 u8 8) u72 72),Z729,Z729⟩,⟨Z1529,(R Z6356 u82 82),Z1529,Z1529⟩,⟨Z2464,Z7063,Z2464,Z2464⟩,⟨Z3353,(R Z7815 u104 104),Z3353,Z3353⟩⟩,⟨⟨Z896,Z5116,Z896,Z896⟩,⟨Z1654,Z6568,Z1654,Z1654⟩,⟨(R (R Z2777 u38 38) u56 56),(R Z7317 u82 82),(R (R Z2777 u38 38) u56 56),(R (R Z2777 u38 38) u56 56)⟩,Z3637⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3743,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z992,Z5312,Z992,Z992⟩,⟨(R (R u99 (R Z1813 u97 97) 99) u103 103),Z6686,(R (R u99 (R Z1813 u97 97) 99) u103 103),(R (R u99 (R Z1813 u97 97) 99) u103 103)⟩,⟨Z2819,Z7361,Z2819,Z2819⟩⟩,⟨⟨(R Z294 u72 72),Z4070,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R (R Z1226 u8 8) u56 56),(R Z5871 u56 56),(R (R Z1226 u8 8) u56 56),(R (R Z1226 u8 8) u56 56)⟩,⟨(R u108 (R u74 Z2158 74) 108),(R (R Z6815 u21 21) u85 85),(R u108 (R u74 Z2158 74) 108),(R u108 (R u74 Z2158 74) 108)⟩,⟨(R u121 (R u91 Z3038 91) 121),(R (R (R Z7491 u21 21) u82 82) u85 85),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z643,Z4602,Z643,Z643⟩,⟨(R u91 Z1421 91),Z6233,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R Z2355 u38 38),(R Z6953 u82 82),(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨Z3260,(R (R Z7621 u21 21) u85 85),Z3260,Z3260⟩⟩,⟨⟨Z761,(R (R Z4831 u8 8) u72 72),Z761,Z761⟩,⟨(R u27 Z1554 27),(R (R Z6412 u21 21) u85 85),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u52 Z2555 52),(R Z7094 u82 82),(R u52 Z2555 52),(R u52 Z2555 52)⟩,Z3443⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3816,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1095,(R Z5404 u56 56),Z1095,Z1095⟩,⟨(R u37 Z1885 37),Z6733,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R Z2857 u103 103),(R (R Z7403 u82 82) u104 104),(R Z2857 u103 103),(R Z2857 u103 103)⟩⟩,⟨⟨(R u1 Z417 1),Z4274,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z5984,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u108 Z2253 108),Z6847,(R u108 Z2253 108),(R u108 Z2253 108)⟩,⟨(R u121 Z3138 121),(R Z7520 u82 82),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z685,(R Z4714 u56 56),Z685,Z685⟩,⟨Z1483,Z6289,Z1483,Z1483⟩,⟨Z2404,Z6977,Z2404,Z2404⟩,⟨(R Z3289 u56 56),(R Z7665 u104 104),(R Z3289 u56 56),(R Z3289 u56 56)⟩⟩,⟨⟨Z781,(R (R Z4874 u8 8) u72 72),Z781,Z781⟩,⟨(R u91 Z1597 91),(R (R Z6446 u21 21) u85 85),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u52 Z2651 52),Z7122,(R u52 Z2651 52),(R u52 Z2651 52)⟩,Z3530⟩⟩,⟨⟨⟨(R u99 (R u65 Z118 65) 99),Z3868,(R u99 (R u65 Z118 65) 99),(R u99 (R u65 Z118 65) 99)⟩,⟨(R (R Z1142 u82 82) u85 85),(R Z5538 u56 56),(R (R Z1142 u82 82) u85 85),(R (R Z1142 u82 82) u85 85)⟩,⟨(R u37 Z1960 37),Z6769,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨(R u121 Z2933 121),(R Z7426 u104 104),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u74 Z510 74),Z4422,(R u74 Z510 74),(R u74 Z510 74)⟩,⟨(R u27 Z1368 27),(R (R Z6049 u21 21) u85 85),(R u27 Z1368 27),(R u27 Z1368 27)⟩,⟨(R u108 Z2271 108),Z6886,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨Z3186,(R Z7560 u82 82),Z3186,Z3186⟩⟩,⟨⟨(R u74 Z710 74),(R (R Z4771 u8 8) u72 72),(R u74 Z710 74),(R u74 Z710 74)⟩,⟨Z1512,Z6330,Z1512,Z1512⟩,⟨Z2437,Z7022,Z2437,Z2437⟩,⟨Z3322,Z7758,Z3322,Z3322⟩⟩,⟨⟨Z819,Z4914,Z819,Z819⟩,⟨Z1640,Z6509,Z1640,Z1640⟩,⟨(R u101 Z2732 101),Z7172,(R u101 Z2732 101),(R u101 Z2732 101)⟩,Z3593⟩⟩,⟨⟨⟨(R Z189 u72 72),(R (R Z3994 u8 8) u72 72),(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1183,(R Z5749 u56 56),Z1183,Z1183⟩,⟨(R u121 Z2102 121),Z6792,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u57 Z2956 57),(R Z7462 u104 104),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u74 Z593 74),Z4522,(R u74 Z593 74),(R u74 Z593 74)⟩,⟨(R u91 Z1388 91),Z6110,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u101 Z2317 101),Z6930,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨Z3208,(R (R Z7585 u21 21) u85 85),Z3208,Z3208⟩⟩,⟨⟨Z738,(R (R Z4797 u8 8) u72 72),Z738,Z738⟩,⟨Z1537,(R (R Z6369 u82 82) u104 104),Z1537,Z1537⟩,⟨Z2471,(R (R Z7069 u21 21) u85 85),Z2471,Z2471⟩,⟨Z3375,Z7835,Z3375,Z3375⟩⟩,⟨⟨Z907,Z5147,Z907,Z907⟩,⟨Z1658,(R Z6609 u104 104),Z1658,Z1658⟩,⟨Z2784,(R (R Z7321 u21 21) u85 85),Z2784,Z2784⟩,Z3663⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3690,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u27 Z953 27),Z5181,(R u27 Z953 27),(R u27 Z953 27)⟩,⟨(R Z1734 u38 38),(R Z6625 u104 104),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨Z2794,(R (R Z7330 u21 21) u85 85),Z2794,Z2794⟩⟩,⟨⟨(R u37 (R u1 Z201 1) 37),(R (R Z4018 u8 8) u72 72),(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨(R Z1196 u85 85),(R Z5798 u56 56),(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨Z2134,(R Z6800 u82 82),Z2134,Z2134⟩,⟨(R u121 Z2977 121),Z7474,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u108 (R u74 Z604 74) 108),Z4546,(R u108 (R u74 Z604 74) 108),(R u108 (R u74 Z604 74) 108)⟩,⟨(R u91 Z1393 91),Z6122,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2335,Z6936,Z2335,Z2335⟩,⟨Z3233,(R (R Z7592 u21 21) u85 85),Z3233,Z3233⟩⟩,⟨⟨Z749,(R (R Z4802 u8 8) u72 72),Z749,Z749⟩,⟨Z1542,(R Z6382 u82 82),Z1542,Z1542⟩,⟨(R Z2485 u104 104),Z7079,(R Z2485 u104 104),(R Z2485 u104 104)⟩,Z3384⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3752,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u52 Z1005 52),Z5324,(R u52 Z1005 52),(R u52 Z1005 52)⟩,⟨(R u52 Z1830 52),(R (R Z6718 u21 21) u85 85),(R u52 Z1830 52),(R u52 Z1830 52)⟩,⟨(R Z2830 u56 56),(R Z7376 u104 104),(R Z2830 u56 56),(R Z2830 u56 56)⟩⟩,⟨⟨Z300,Z4114,Z300,Z300⟩,⟨Z1242,Z5965,Z1242,Z1242⟩,⟨(R Z2193 u44 44),Z6823,(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨(R u108 Z3090 108),(R (R (R Z7499 u21 21) u82 82) u85 85),(R u108 Z3090 108),(R u108 Z3090 108)⟩⟩,⟨⟨Z666,Z4642,Z666,Z666⟩,⟨(R u91 Z1426 91),Z6245,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2375,(R (R Z6960 u21 21) u85 85),Z2375,Z2375⟩,⟨Z3267,(R (R Z7630 u21 21) u85 85),Z3267,Z3267⟩⟩,⟨⟨Z768,(R (R Z4843 u8 8) u72 72),Z768,Z768⟩,⟨(R u27 Z1570 27),(R (R Z6425 u21 21) u85 85),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R Z2588 u116 116),(R (R Z7101 u21 21) u85 85),(R Z2588 u116 116),(R Z2588 u116 116)⟩,Z3463⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z3830,(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,⟨Z1110,Z5441,Z1110,Z1110⟩,⟨(R u101 Z1901 101),Z6738,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2900,(R Z7410 u82 82),Z2900,Z2900⟩⟩,⟨⟨(R u74 (R u65 Z441 65) 74),Z4306,(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,⟨Z1307,Z6005,Z1307,Z1307⟩,⟨(R u108 Z2259 108),(R Z6862 u104 104),(R u108 Z2259 108),(R u108 Z2259 108)⟩,⟨(R u121 Z3150 121),(R Z7530 u82 82),(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨Z699,(R (R Z4735 u8 8) u72 72),Z699,Z699⟩,⟨Z1500,(R (R Z6299 u21 21) u85 85),Z1500,Z1500⟩,⟨Z2412,Z6990,Z2412,Z2412⟩,⟨Z3307,Z7680,Z3307,Z3307⟩⟩,⟨⟨Z793,(R (R Z4888 u8 8) u72 72),Z793,Z793⟩,⟨Z1617,Z6471,Z1617,Z1617⟩,⟨(R u52 Z2667 52),Z7134,(R u52 Z2667 52),(R u52 Z2667 52)⟩,Z3546⟩⟩,⟨⟨⟨(R u99 (R u65 Z130 65) 99),Z3879,(R u99 (R u65 Z130 65) 99),(R u99 (R u65 Z130 65) 99)⟩,⟨(R Z1147 u82 82),(R Z5604 u56 56),(R Z1147 u82 82),(R Z1147 u82 82)⟩,⟨(R u37 Z1974 37),Z6777,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R u121 Z2941 121),Z7434,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u91 Z541 91),Z4446,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u27 Z1376 27),(R Z6069 u104 104),(R u27 Z1376 27),(R u27 Z1376 27)⟩,⟨Z2276,Z6891,Z2276,Z2276⟩,⟨Z3195,(R (R Z7568 u21 21) u85 85),Z3195,Z3195⟩⟩,⟨⟨(R u74 Z715 74),(R (R Z4782 u8 8) u72 72),(R u74 Z715 74),(R u74 Z715 74)⟩,⟨Z1521,Z6343,Z1521,Z1521⟩,⟨Z2445,Z7029,Z2445,Z2445⟩,⟨Z3337,Z7768,Z3337,Z3337⟩⟩,⟨⟨(R Z828 u72 72),Z5081,(R Z828 u72 72),(R Z828 u72 72)⟩,⟨Z1647,Z6546,Z1647,Z1647⟩,⟨Z2753,(R (R (R Z7307 u21 21) u82 82) u85 85),Z2753,Z2753⟩,Z3614⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3696,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u91 Z970 91),(R Z5218 u56 56),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R Z1759 u97 97),Z6654,(R Z1759 u97 97),(R Z1759 u97 97)⟩,⟨Z2801,Z7340,Z2801,Z2801⟩⟩,⟨⟨(R u101 (R u65 Z233 65) 101),(R (R (R Z4033 u8 8) u56 56) u72 72),(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨(R Z1200 u85 85),(R Z5843 u56 56),(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u108 (R u74 Z2147 74) 108),(R Z6805 u82 82),(R u108 (R u74 Z2147 74) 108),(R u108 (R u74 Z2147 74) 108)⟩,⟨(R u121 Z2981 121),Z7480,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u108 Z609 108),Z4563,(R u108 Z609 108),(R u108 Z609 108)⟩,⟨(R u27 Z1398 27),Z6131,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2342,Z6944,Z2342,Z2342⟩,⟨Z3245,(R (R (R Z7606 u21 21) u85 85) u104 104),Z3245,Z3245⟩⟩,⟨⟨Z753,(R (R Z4810 u8 8) u72 72),Z753,Z753⟩,⟨Z1547,(R Z6398 u82 82),Z1547,Z1547⟩,⟨(R u121 Z2529 121),(R Z7083 u82 82),(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3390⟩⟩,⟨⟨⟨Z35,Z3758,Z35,Z35⟩,⟨Z1032,Z5366,Z1032,Z1032⟩,⟨(R u108 (R u99 Z1846 99) 108),(R Z6723 u104 104),(R u108 (R u99 Z1846 99) 108),(R u108 (R u99 Z1846 99) 108)⟩,⟨Z2839,Z7387,Z2839,Z2839⟩⟩,⟨⟨(R Z324 u8 8),Z4210,(R Z324 u8 8),(R Z324 u8 8)⟩,⟨(R Z1251 u72 72),(R Z5973 u82 82),(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨(R u108 (R u99 Z2201 99) 108),Z6829,(R u108 (R u99 Z2201 99) 108),(R u108 (R u99 Z2201 99) 108)⟩,⟨Z3105,(R Z7506 u82 82),Z3105,Z3105⟩⟩,⟨⟨Z671,(R Z4658 u56 56),Z671,Z671⟩,⟨(R u91 Z1430 91),(R Z6264 u104 104),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2379,(R (R Z6966 u21 21) u85 85),Z2379,Z2379⟩,⟨Z3274,Z7646,Z3274,Z3274⟩⟩,⟨⟨Z773,(R (R (R Z4855 u8 8) u56 56) u72 72),Z773,Z773⟩,⟨(R u91 Z1584 91),(R (R Z6431 u21 21) u85 85),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R Z2592 u82 82),(R (R Z7106 u21 21) u85 85),(R Z2592 u82 82),(R Z2592 u82 82)⟩,Z3472⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3839,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1114,Z5461,Z1114,Z1114⟩,⟨(R u101 Z1936 101),Z6746,(R u101 Z1936 101),(R u101 Z1936 101)⟩,⟨(R (R Z2910 u104 104) u116 116),(R (R (R Z7415 u21 21) u85 85) u104 104),(R (R Z2910 u104 104) u116 116),(R (R Z2910 u104 104) u116 116)⟩⟩,⟨⟨(R u74 Z498 74),(R Z4354 u56 56),(R u74 Z498 74),(R u74 Z498 74)⟩,⟨(R Z1331 u10 10),Z6018,(R Z1331 u10 10),(R Z1331 u10 10)⟩,⟨(R u108 Z2264 108),Z6873,(R u108 Z2264 108),(R u108 Z2264 108)⟩,⟨Z3173,(R (R Z7544 u82 82) u104 104),Z3173,Z3173⟩⟩,⟨⟨(R u74 Z703 74),(R (R Z4753 u8 8) u72 72),(R u74 Z703 74),(R u74 Z703 74)⟩,⟨Z1504,Z6310,Z1504,Z1504⟩,⟨Z2427,Z6999,Z2427,Z2427⟩,⟨Z3313,Z7721,Z3313,Z3313⟩⟩,⟨⟨(R Z802 u8 8),(R (R (R Z4894 u8 8) u56 56) u72 72),(R Z802 u8 8),(R Z802 u8 8)⟩,⟨Z1622,Z6481,Z1622,Z1622⟩,⟨Z2700,Z7158,Z2700,Z2700⟩,Z3570⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3886,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z1168,(R Z5689 u56 56),Z1168,Z1168⟩,⟨(R (R (R Z2034 u8 8) u38 38) u56 56),Z6782,(R (R (R Z2034 u8 8) u38 38) u56 56),(R (R (R Z2034 u8 8) u38 38) u56 56)⟩,⟨Z2946,Z7442,Z2946,Z2946⟩⟩,⟨⟨(R u91 Z557 91),Z4466,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u91 Z1380 91),Z6078,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u37 Z2291 37),Z6899,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨Z3199,(R (R Z7575 u21 21) u85 85),Z3199,Z3199⟩⟩,⟨⟨Z724,(R (R Z4789 u8 8) u72 72),Z724,Z724⟩,⟨Z1526,(R Z6353 u82 82),Z1526,Z1526⟩,⟨Z2455,Z7056,Z2455,Z2455⟩,⟨Z3343,(R Z7807 u104 104),Z3343,Z3343⟩⟩,⟨⟨(R (R Z878 u82 82) u85 85),Z5090,(R (R Z878 u82 82) u85 85),(R (R Z878 u82 82) u85 85)⟩,⟨Z1651,Z6562,Z1651,Z1651⟩,⟨Z2771,(R (R Z7312 u82 82) u104 104),Z2771,Z2771⟩,Z3632⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3719,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u91 Z982 91),(R Z5294 u56 56),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R Z1763 u97 97),Z6679,(R Z1763 u97 97),(R Z1763 u97 97)⟩,⟨Z2805,Z7356,Z2805,Z2805⟩⟩,⟨⟨(R (R Z270 u8 8) u38 38),(R (R Z4042 u8 8) u72 72),(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨(R Z1222 u8 8),(R Z5859 u56 56),(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R u108 Z2155 108),(R (R (R Z6810 u21 21) u85 85) u104 104),(R u108 Z2155 108),(R u108 Z2155 108)⟩,⟨(R u57 (R u27 Z3014 27) 57),Z7488,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z639,Z4582,Z639,Z639⟩,⟨(R u27 Z1402 27),Z6160,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R Z2351 u38 38),(R Z6948 u82 82),(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨Z3257,(R (R (R Z7611 u21 21) u85 85) u104 104),Z3257,Z3257⟩⟩,⟨⟨Z758,(R (R Z4825 u8 8) u72 72),Z758,Z758⟩,⟨Z1551,(R (R Z6405 u21 21) u85 85),Z1551,Z1551⟩,⟨(R u52 Z2544 52),(R Z7090 u82 82),(R u52 Z2544 52),(R u52 Z2544 52)⟩,Z3434⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3810,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R Z1039 u82 82) u116 116),Z5388,(R (R Z1039 u82 82) u116 116),(R (R Z1039 u82 82) u116 116)⟩,⟨(R u37 Z1879 37),Z6729,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R Z2853 u103 103),(R Z7399 u82 82),(R Z2853 u103 103),(R Z2853 u103 103)⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z4258,(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R (R Z5980 u21 21) u85 85),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u108 Z2250 108),Z6842,(R u108 Z2250 108),(R u108 Z2250 108)⟩,⟨(R u121 Z3132 121),(R Z7512 u82 82),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z679,Z4686,Z679,Z679⟩,⟨Z1470,Z6274,Z1470,Z1470⟩,⟨Z2392,Z6972,Z2392,Z2392⟩,⟨Z3283,(R Z7661 u104 104),Z3283,Z3283⟩⟩,⟨⟨Z777,(R (R (R Z4864 u8 8) u56 56) u72 72),Z777,Z777⟩,⟨(R u91 Z1591 91),(R (R Z6441 u21 21) u85 85),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u99 Z2639 99),Z7115,(R u99 Z2639 99),(R u99 Z2639 99)⟩,Z3491⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3861,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1136,(R Z5469 u56 56),Z1136,Z1136⟩,⟨(R u101 Z1940 101),(R (R Z6766 u21 21) u85 85),(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨(R u57 Z2929 57),(R (R Z7421 u21 21) u85 85),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u74 Z507 74),Z4390,(R u74 Z507 74),(R u74 Z507 74)⟩,⟨(R Z1355 u82 82),Z6030,(R Z1355 u82 82),(R Z1355 u82 82)⟩,⟨(R u108 Z2268 108),Z6881,(R u108 Z2268 108),(R u108 Z2268 108)⟩,⟨Z3179,(R Z7555 u82 82),Z3179,Z3179⟩⟩,⟨⟨Z707,(R (R Z4766 u8 8) u72 72),Z707,Z707⟩,⟨Z1508,(R Z6320 u104 104),Z1508,Z1508⟩,⟨(R Z2433 u103 103),(R Z7013 u104 104),(R Z2433 u103 103),(R Z2433 u103 103)⟩,⟨Z3317,(R Z7747 u104 104),Z3317,Z3317⟩⟩,⟨⟨Z809,(R (R Z4901 u8 8) u72 72),Z809,Z809⟩,⟨Z1629,Z6488,Z1629,Z1629⟩,⟨(R u37 Z2712 37),Z7165,(R u37 Z2712 37),(R u37 Z2712 37)⟩,Z3578⟩⟩,⟨⟨⟨(R Z167 u8 8),(R (R Z3982 u8 8) u72 72),(R Z167 u8 8),(R Z167 u8 8)⟩,⟨Z1180,Z5740,Z1180,Z1180⟩,⟨(R u57 Z2074 57),Z6788,(R u57 Z2074 57),(R u57 Z2074 57)⟩,⟨(R u57 Z2952 57),Z7450,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R (R Z589 u10 10) u44 44),Z4506,(R (R Z589 u10 10) u44 44),(R (R Z589 u10 10) u44 44)⟩,⟨(R u91 Z1384 91),Z6096,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u101 Z2311 101),Z6922,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨Z3205,(R (R (R Z7580 u21 21) u85 85) u104 104),Z3205,Z3205⟩⟩,⟨⟨Z732,(R (R Z4794 u8 8) u72 72),Z732,Z732⟩,⟨Z1531,(R Z6357 u82 82),Z1531,Z1531⟩,⟨Z2465,Z7065,Z2465,Z2465⟩,⟨Z3359,(R Z7816 u104 104),Z3359,Z3359⟩⟩,⟨⟨Z898,(R Z5123 u56 56),Z898,Z898⟩,⟨Z1655,(R Z6605 u104 104),Z1655,Z1655⟩,⟨(R Z2778 u38 38),(R Z7318 u82 82),(R Z2778 u38 38),(R Z2778 u38 38)⟩,Z3639⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3746,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u52 Z999 52),Z5313,(R u52 Z999 52),(R u52 Z999 52)⟩,⟨(R (R u99 (R Z1814 u97 97) 99) u103 103),Z6713,(R (R u99 (R Z1814 u97 97) 99) u103 103),(R (R u99 (R Z1814 u97 97) 99) u103 103)⟩,⟨Z2821,(R Z7371 u104 104),Z2821,Z2821⟩⟩,⟨⟨(R Z295 u72 72),Z4078,(R Z295 u72 72),(R Z295 u72 72)⟩,⟨(R (R Z1227 u8 8) u56 56),(R (R Z5902 u21 21) u85 85),(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,⟨(R u108 (R u74 Z2159 74) 108),(R (R Z6816 u21 21) u85 85),(R u108 (R u74 Z2159 74) 108),(R u108 (R u74 Z2159 74) 108)⟩,⟨(R u121 (R u91 Z3040 91) 121),(R (R (R (R Z7493 u21 21) u82 82) u85 85) u104 104),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z644,Z4622,Z644,Z644⟩,⟨(R u91 Z1422 91),(R Z6237 u82 82),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2361,(R Z6954 u82 82),Z2361,Z2361⟩,⟨Z3262,(R (R Z7622 u21 21) u85 85),Z3262,Z3262⟩⟩,⟨⟨Z763,(R (R Z4832 u8 8) u72 72),Z763,Z763⟩,⟨(R u27 Z1558 27),(R (R (R Z6417 u21 21) u85 85) u104 104),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u52 Z2557 52),(R (R Z7095 u21 21) u85 85),(R u52 Z2557 52),(R u52 Z2557 52)⟩,Z3446⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z3817,(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨Z1106,Z5407,Z1106,Z1106⟩,⟨(R (R u37 Z1888 37) u38 38),(R Z6734 u82 82),(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,⟨(R Z2858 u103 103),(R Z7405 u82 82),(R Z2858 u103 103),(R Z2858 u103 103)⟩⟩,⟨⟨(R u1 Z424 1),Z4286,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5986,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u108 Z2254 108),(R Z6857 u104 104),(R u108 Z2254 108),(R u108 Z2254 108)⟩,⟨(R u121 Z3142 121),(R (R Z7523 u82 82) u104 104),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨Z686,(R Z4717 u56 56),Z686,Z686⟩,⟨(R Z1494 u85 85),(R Z6294 u82 82),(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨Z2405,Z6979,Z2405,Z2405⟩,⟨Z3298,Z7673,Z3298,Z3298⟩⟩,⟨⟨Z783,(R (R (R Z4879 u8 8) u56 56) u72 72),Z783,Z783⟩,⟨(R u91 Z1598 91),Z6449,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u52 Z2656 52),Z7123,(R u52 Z2656 52),(R u52 Z2656 52)⟩,Z3536⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3873,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R (R Z1143 u82 82) u85 85),(R Z5568 u56 56),(R (R Z1143 u82 82) u85 85),(R (R Z1143 u82 82) u85 85)⟩,⟨(R u37 Z1961 37),(R Z6771 u104 104),(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨(R u121 Z2934 121),Z7428,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u74 Z511 74),Z4426,(R u74 Z511 74),(R u74 Z511 74)⟩,⟨(R u27 Z1369 27),(R (R Z6050 u21 21) u85 85),(R u27 Z1369 27),(R u27 Z1369 27)⟩,⟨(R u108 Z2272 108),(R Z6887 u82 82),(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨Z3187,(R Z7564 u82 82),Z3187,Z3187⟩⟩,⟨⟨Z711,(R (R Z4772 u8 8) u72 72),Z711,Z711⟩,⟨Z1513,Z6332,Z1513,Z1513⟩,⟨Z2438,Z7024,Z2438,Z2438⟩,⟨Z3326,Z7760,Z3326,Z3326⟩⟩,⟨⟨(R Z824 u72 72),Z5005,(R Z824 u72 72),(R Z824 u72 72)⟩,⟨Z1641,Z6510,Z1641,Z1641⟩,⟨(R u101 Z2734 101),(R Z7293 u82 82),(R u101 Z2734 101),(R u101 Z2734 101)⟩,Z3596⟩⟩,⟨⟨⟨(R Z190 u72 72),(R (R Z4002 u8 8) u72 72),(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1184,Z5752,Z1184,Z1184⟩,⟨(R u121 Z2109 121),(R (R (R Z6793 u21 21) u82 82) u85 85),(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R u121 Z2973 121),(R Z7463 u104 104),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u108 (R u74 Z595 74) 108),Z4526,(R u108 (R u74 Z595 74) 108),(R u108 (R u74 Z595 74) 108)⟩,⟨(R u91 Z1389 91),(R Z6114 u82 82),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u101 Z2320 101),Z6931,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨Z3209,(R (R Z7586 u21 21) u85 85),Z3209,Z3209⟩⟩,⟨⟨Z739,(R (R Z4798 u8 8) u72 72),Z739,Z739⟩,⟨Z1538,(R (R Z6370 u82 82) u104 104),Z1538,Z1538⟩,⟨(R u108 Z2473 108),Z7070,(R u108 Z2473 108),(R u108 Z2473 108)⟩,⟨Z3376,Z7836,Z3376,Z3376⟩⟩,⟨⟨Z908,Z5159,Z908,Z908⟩,⟨(R u37 (R u1 Z1666 1) 37),(R Z6618 u104 104),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2786,(R (R Z7322 u21 21) u85 85),Z2786,Z2786⟩,Z3665⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3691,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u27 Z954 27),(R Z5183 u56 56),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R Z1735 u38 38),(R Z6626 u104 104),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2795,Z7333,Z2795,Z2795⟩⟩,⟨⟨(R u37 (R u1 Z207 1) 37),(R (R Z4022 u8 8) u72 72),(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨(R Z1197 u85 85),Z5805,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R (R Z2141 u10 10) u44 44),(R Z6801 u82 82),(R (R Z2141 u10 10) u44 44),(R (R Z2141 u10 10) u44 44)⟩,⟨(R u121 Z2978 121),Z7476,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R u74 Z605 74),Z4550,(R u74 Z605 74),(R u74 Z605 74)⟩,⟨Z1394,Z6124,Z1394,Z1394⟩,⟨Z2336,(R Z6938 u104 104),Z2336,Z2336⟩,⟨Z3234,(R (R Z7594 u21 21) u85 85),Z3234,Z3234⟩⟩,⟨⟨Z750,(R (R Z4803 u8 8) u72 72),Z750,Z750⟩,⟨Z1543,(R Z6390 u82 82),Z1543,Z1543⟩,⟨(R u121 Z2516 121),Z7080,(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3385⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3754,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u52 Z1008 52),Z5326,(R u52 Z1008 52),(R u52 Z1008 52)⟩,⟨Z1831,Z6719,Z1831,Z1831⟩,⟨(R Z2831 u56 56),Z7383,(R Z2831 u56 56),(R Z2831 u56 56)⟩⟩,⟨⟨(R Z321 u8 8),Z4182,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨(R Z1248 u72 72),Z5966,(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨(R (R Z2194 u35 35) u44 44),Z6824,(R (R Z2194 u35 35) u44 44),(R (R Z2194 u35 35) u44 44)⟩,⟨(R u108 Z3094 108),(R (R (R Z7500 u21 21) u82 82) u85 85),(R u108 Z3094 108),(R u108 Z3094 108)⟩⟩,⟨⟨Z668,Z4646,Z668,Z668⟩,⟨(R u91 Z1427 91),Z6249,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2376,(R (R Z6961 u21 21) u85 85),Z2376,Z2376⟩,⟨Z3268,Z7633,Z3268,Z3268⟩⟩,⟨⟨Z770,(R (R (R Z4845 u8 8) u56 56) u72 72),Z770,Z770⟩,⟨(R u27 Z1571 27),(R (R Z6426 u21 21) u85 85),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R (R Z2589 u82 82) u116 116),(R (R Z7102 u21 21) u85 85),(R (R Z2589 u82 82) u116 116),(R (R Z2589 u82 82) u116 116)⟩,Z3465⟩⟩,⟨⟨⟨Z88,Z3833,Z88,Z88⟩,⟨Z1111,Z5443,Z1111,Z1111⟩,⟨(R u101 Z1902 101),Z6742,(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨(R (R Z2906 u104 104) u116 116),(R (R Z7411 u21 21) u85 85),(R (R Z2906 u104 104) u116 116),(R (R Z2906 u104 104) u116 116)⟩⟩,⟨⟨(R u65 Z443 65),Z4326,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R Z1328 u10 10),Z6006,(R Z1328 u10 10),(R Z1328 u10 10)⟩,⟨(R u108 Z2260 108),Z6869,(R u108 Z2260 108),(R u108 Z2260 108)⟩,⟨Z3155,(R (R Z7540 u82 82) u104 104),Z3155,Z3155⟩⟩,⟨⟨Z700,(R (R Z4746 u8 8) u72 72),Z700,Z700⟩,⟨Z1501,Z6301,Z1501,Z1501⟩,⟨Z2414,(R Z6993 u104 104),Z2414,Z2414⟩,⟨Z3310,Z7691,Z3310,Z3310⟩⟩,⟨⟨Z796,(R (R (R Z4890 u8 8) u56 56) u72 72),Z796,Z796⟩,⟨Z1618,Z6473,Z1618,Z1618⟩,⟨(R (R u52 Z2670 52) u56 56),Z7135,(R (R u52 Z2670 52) u56 56),(R (R u52 Z2670 52) u56 56)⟩,Z3550⟩⟩,⟨⟨⟨Z141,Z3880,Z141,Z141⟩,⟨Z1148,Z5611,Z1148,Z1148⟩,⟨Z2016,(R Z6779 u82 82),Z2016,Z2016⟩,⟨(R u121 Z2942 121),Z7438,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u91 Z544 91),Z4450,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u27 Z1377 27),(R Z6070 u104 104),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u37 Z2278 37),Z6895,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨Z3196,(R (R (R Z7570 u21 21) u85 85) u104 104),Z3196,Z3196⟩⟩,⟨⟨(R u74 Z716 74),(R (R Z4784 u8 8) u72 72),(R u74 Z716 74),(R u74 Z716 74)⟩,⟨Z1522,Z6345,Z1522,Z1522⟩,⟨Z2449,Z7030,Z2449,Z2449⟩,⟨Z3339,(R Z7803 u104 104),Z3339,Z3339⟩⟩,⟨⟨(R Z829 u72 72),(R Z5084 u56 56),(R Z829 u72 72),(R Z829 u72 72)⟩,⟨Z1648,Z6550,Z1648,Z1648⟩,⟨Z2758,(R Z7308 u82 82),Z2758,Z2758⟩,Z3615⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3708,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u91 Z971 91),Z5221,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R Z1760 u97 97),Z6662,(R Z1760 u97 97),(R Z1760 u97 97)⟩,⟨Z2802,Z7343,Z2802,Z2802⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),(R (R (R Z4034 u8 8) u56 56) u72 72),(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨Z1201,(R Z5847 u56 56),Z1201,Z1201⟩,⟨Z2148,(R (R Z6806 u21 21) u85 85),Z2148,Z2148⟩,⟨(R u121 Z2982 121),Z7481,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R u108 Z610 108),Z4570,(R u108 Z610 108),(R u108 Z610 108)⟩,⟨(R u27 Z1399 27),Z6146,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2345,Z6945,Z2345,Z2345⟩,⟨Z3246,(R (R (R Z7607 u21 21) u85 85) u104 104),Z3246,Z3246⟩⟩,⟨⟨Z754,(R (R Z4820 u8 8) u72 72),Z754,Z754⟩,⟨Z1548,(R (R Z6401 u21 21) u85 85),Z1548,Z1548⟩,⟨(R u121 Z2532 121),(R Z7084 u82 82),(R u121 Z2532 121),(R u121 Z2532 121)⟩,Z3403⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3763,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1036 u82 82),(R Z5369 u56 56),(R Z1036 u82 82),(R Z1036 u82 82)⟩,⟨(R u99 Z1848 99),Z6725,(R u99 Z1848 99),(R u99 Z1848 99)⟩,⟨Z2841,Z7390,Z2841,Z2841⟩⟩,⟨⟨Z343,Z4222,Z343,Z343⟩,⟨(R Z1252 u72 72),(R Z5974 u82 82),(R Z1252 u72 72),(R Z1252 u72 72)⟩,⟨(R u108 Z2203 108),Z6833,(R u108 Z2203 108),(R u108 Z2203 108)⟩,⟨(R u57 Z3106 57),(R Z7507 u82 82),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z673,(R Z4659 u56 56),Z673,Z673⟩,⟨Z1446,Z6269,Z1446,Z1446⟩,⟨Z2380,(R (R Z6968 u21 21) u85 85),Z2380,Z2380⟩,⟨Z3276,Z7647,Z3276,Z3276⟩⟩,⟨⟨Z774,(R (R Z4857 u8 8) u72 72),Z774,Z774⟩,⟨(R u91 Z1585 91),(R (R Z6432 u21 21) u85 85),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R (R Z2593 u82 82) u116 116),Z7108,(R (R Z2593 u82 82) u116 116),(R (R Z2593 u82 82) u116 116)⟩,Z3475⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3854,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1115,Z5462,Z1115,Z1115⟩,⟨(R u101 Z1937 101),Z6747,(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨(R (R Z2911 u104 104) u116 116),(R (R Z7417 u21 21) u85 85),(R (R Z2911 u104 104) u116 116),(R (R Z2911 u104 104) u116 116)⟩⟩,⟨⟨(R u74 Z501 74),Z4366,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R u74 Z1345 74),Z6021,(R u74 Z1345 74),(R u74 Z1345 74)⟩,⟨(R u108 Z2265 108),Z6875,(R u108 Z2265 108),(R u108 Z2265 108)⟩,⟨Z3174,(R (R Z7545 u82 82) u104 104),Z3174,Z3174⟩⟩,⟨⟨(R u74 Z704 74),(R (R Z4759 u8 8) u72 72),(R u74 Z704 74),(R u74 Z704 74)⟩,⟨Z1505,Z6312,Z1505,Z1505⟩,⟨(R Z2429 u103 103),Z7000,(R Z2429 u103 103),(R Z2429 u103 103)⟩,⟨Z3314,(R Z7742 u104 104),Z3314,Z3314⟩⟩,⟨⟨(R Z803 u8 8),(R (R (R Z4898 u8 8) u56 56) u72 72),(R Z803 u8 8),(R Z803 u8 8)⟩,⟨Z1626,Z6483,Z1626,Z1626⟩,⟨(R u37 Z2703 37),Z7161,(R u37 Z2703 37),(R u37 Z2703 37)⟩,Z3572⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3890,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R Z1169 u21 21),Z5711,(R Z1169 u21 21),(R Z1169 u21 21)⟩,⟨(R (R (R Z2035 u8 8) u38 38) u56 56),Z6783,(R (R (R Z2035 u8 8) u38 38) u56 56),(R (R (R Z2035 u8 8) u38 38) u56 56)⟩,⟨(R u57 Z2949 57),(R Z7445 u104 104),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z560,Z4470,Z560,Z560⟩,⟨(R u91 Z1381 91),Z6082,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u101 Z2304 101),Z6900,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨Z3200,(R (R Z7576 u21 21) u85 85),Z3200,Z3200⟩⟩,⟨⟨Z726,(R (R Z4791 u8 8) u72 72),Z726,Z726⟩,⟨Z1527,(R Z6354 u82 82),Z1527,Z1527⟩,⟨(R Z2458 u44 44),Z7057,(R Z2458 u44 44),(R Z2458 u44 44)⟩,⟨Z3351,(R Z7809 u104 104),Z3351,Z3351⟩⟩,⟨⟨Z887,Z5091,Z887,Z887⟩,⟨Z1652,Z6564,Z1652,Z1652⟩,⟨(R (R Z2774 u38 38) u56 56),(R Z7314 u82 82),(R (R Z2774 u38 38) u56 56),(R (R Z2774 u38 38) u56 56)⟩,Z3633⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3722,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z985,Z5297,Z985,Z985⟩,⟨(R u99 Z1799 99),Z6682,(R u99 Z1799 99),(R u99 Z1799 99)⟩,⟨Z2806,Z7357,Z2806,Z2806⟩⟩,⟨⟨(R (R Z271 u8 8) u38 38),(R (R Z4046 u8 8) u72 72),(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨(R (R Z1224 u8 8) u56 56),(R Z5869 u56 56),(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨(R u108 (R u74 Z2156 74) 108),(R (R Z6812 u21 21) u85 85),(R u108 (R u74 Z2156 74) 108),(R u108 (R u74 Z2156 74) 108)⟩,⟨(R u57 (R u27 Z3015 27) 57),(R (R (R Z7489 u21 21) u82 82) u85 85),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z640,Z4586,Z640,Z640⟩,⟨(R u27 Z1403 27),Z6162,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R Z2353 u38 38),(R Z6949 u82 82),(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨Z3258,(R (R Z7618 u21 21) u85 85),Z3258,Z3258⟩⟩,⟨⟨Z759,(R (R Z4826 u8 8) u72 72),Z759,Z759⟩,⟨Z1552,(R (R Z6406 u21 21) u85 85),Z1552,Z1552⟩,⟨(R u52 Z2553 52),(R Z7092 u82 82),(R u52 Z2553 52),(R u52 Z2553 52)⟩,Z3437⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3811,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1040 u116 116),(R Z5399 u56 56),(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨(R u37 Z1880 37),Z6730,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R Z2855 u103 103),(R Z7400 u82 82),(R Z2855 u103 103),(R Z2855 u103 103)⟩⟩,⟨⟨(R Z352 u103 103),Z4266,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5981,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u108 Z2251 108),Z6843,(R u108 Z2251 108),(R u108 Z2251 108)⟩,⟨(R u121 Z3136 121),(R Z7516 u82 82),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨Z680,Z4690,Z680,Z680⟩,⟨Z1476,Z6282,Z1476,Z1476⟩,⟨Z2401,(R Z6974 u104 104),Z2401,Z2401⟩,⟨(R Z3285 u56 56),(R Z7662 u104 104),(R Z3285 u56 56),(R Z3285 u56 56)⟩⟩,⟨⟨Z778,(R (R Z4869 u8 8) u72 72),Z778,Z778⟩,⟨(R u91 Z1592 91),(R (R Z6442 u21 21) u85 85),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R Z2642 u116 116),Z7116,(R Z2642 u116 116),(R Z2642 u116 116)⟩,Z3495⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3863,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1137,Z5471,Z1137,Z1137⟩,⟨(R u101 Z1941 101),Z6767,(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨(R u121 Z2931 121),(R (R Z7422 u21 21) u85 85),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u74 Z508 74),Z4402,(R u74 Z508 74),(R u74 Z508 74)⟩,⟨(R u27 Z1362 27),Z6038,(R u27 Z1362 27),(R u27 Z1362 27)⟩,⟨(R u108 Z2269 108),Z6882,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨Z3180,(R Z7558 u82 82),Z3180,Z3180⟩⟩,⟨⟨(R u74 Z708 74),(R (R Z4768 u8 8) u72 72),(R u74 Z708 74),(R u74 Z708 74)⟩,⟨Z1509,Z6325,Z1509,Z1509⟩,⟨(R Z2434 u103 103),(R Z7014 u104 104),(R Z2434 u103 103),(R Z2434 u103 103)⟩,⟨Z3319,Z7754,Z3319,Z3319⟩⟩,⟨⟨Z813,(R (R Z4903 u8 8) u72 72),Z813,Z813⟩,⟨Z1634,Z6489,Z1634,Z1634⟩,⟨(R u37 Z2714 37),Z7166,(R u37 Z2714 37),(R u37 Z2714 37)⟩,Z3589⟩⟩,⟨⟨⟨Z183,(R (R Z3986 u8 8) u72 72),Z183,Z183⟩,⟨Z1181,(R Z5747 u56 56),Z1181,Z1181⟩,⟨(R u121 Z2093 121),Z6790,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u57 Z2953 57),Z7451,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R Z590 u44 44),Z4514,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u91 Z1385 91),Z6098,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u101 Z2313 101),(R Z6924 u104 104),(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨Z3206,(R (R Z7582 u21 21) u85 85),Z3206,Z3206⟩⟩,⟨⟨Z733,(R (R (R Z4795 u8 8) u56 56) u72 72),Z733,Z733⟩,⟨Z1533,(R Z6358 u82 82),Z1533,Z1533⟩,⟨(R u108 Z2467 108),Z7066,(R u108 Z2467 108),(R u108 Z2467 108)⟩,⟨Z3372,(R Z7817 u104 104),Z3372,Z3372⟩⟩,⟨⟨Z904,Z5127,Z904,Z904⟩,⟨Z1656,(R Z6606 u104 104),Z1656,Z1656⟩,⟨(R (R Z2779 u38 38) u56 56),(R Z7319 u82 82),(R (R Z2779 u38 38) u56 56),(R (R Z2779 u38 38) u56 56)⟩,Z3641⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3747,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1001,Z5316,Z1001,Z1001⟩,⟨(R u99 (R Z1815 u97 97) 99),Z6715,(R u99 (R Z1815 u97 97) 99),(R u99 (R Z1815 u97 97) 99)⟩,⟨Z2824,(R Z7372 u104 104),Z2824,Z2824⟩⟩,⟨⟨(R Z296 u72 72),Z4090,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1231,Z5954,Z1231,Z1231⟩,⟨(R u74 Z2161 74),(R (R Z6817 u21 21) u85 85),(R u74 Z2161 74),(R u74 Z2161 74)⟩,⟨(R u121 (R u91 Z3041 91) 121),(R (R (R Z7495 u21 21) u82 82) u85 85),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z647,Z4626,Z647,Z647⟩,⟨(R u91 Z1423 91),(R Z6238 u82 82),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2365,(R Z6956 u82 82),Z2365,Z2365⟩,⟨Z3263,(R (R Z7624 u21 21) u85 85),Z3263,Z3263⟩⟩,⟨⟨Z764,(R (R (R Z4834 u8 8) u56 56) u72 72),Z764,Z764⟩,⟨(R u27 Z1560 27),(R (R (R Z6418 u21 21) u85 85) u104 104),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2560,(R (R Z7096 u21 21) u85 85),Z2560,Z2560⟩,Z3449⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3822,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1107,(R Z5427 u56 56),Z1107,Z1107⟩,⟨(R u101 Z1891 101),(R (R Z6735 u21 21) u85 85),(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨Z2887,(R Z7406 u82 82),Z2887,Z2887⟩⟩,⟨⟨(R Z429 u10 10),Z4290,(R Z429 u10 10),(R Z429 u10 10)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5990,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u108 Z2255 108),(R Z6858 u104 104),(R u108 Z2255 108),(R u108 Z2255 108)⟩,⟨(R u121 Z3143 121),(R Z7525 u82 82),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨Z687,(R Z4718 u56 56),Z687,Z687⟩,⟨(R Z1495 u85 85),(R Z6295 u82 82),(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨Z2406,Z6980,Z2406,Z2406⟩,⟨Z3300,Z7675,Z3300,Z3300⟩⟩,⟨⟨Z784,(R (R Z4883 u8 8) u72 72),Z784,Z784⟩,⟨Z1606,(R Z6461 u104 104),Z1606,Z1606⟩,⟨(R u52 Z2657 52),Z7126,(R u52 Z2657 52),(R u52 Z2657 52)⟩,Z3539⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3874,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R (R Z1144 u82 82) u85 85),(R Z5582 u56 56),(R (R Z1144 u82 82) u85 85),(R (R Z1144 u82 82) u85 85)⟩,⟨(R u37 Z1962 37),Z6773,(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨(R u121 Z2935 121),Z7429,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u27 Z518 27),Z4430,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u27 Z1372 27),(R (R Z6052 u21 21) u85 85),(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨(R u108 Z2273 108),(R (R Z6888 u21 21) u85 85),(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨Z3188,(R Z7565 u82 82),Z3188,Z3188⟩⟩,⟨⟨Z712,(R (R Z4774 u8 8) u72 72),Z712,Z712⟩,⟨Z1514,Z6337,Z1514,Z1514⟩,⟨Z2439,Z7025,Z2439,Z2439⟩,⟨Z3327,Z7761,Z3327,Z3327⟩⟩,⟨⟨(R Z825 u72 72),(R Z5038 u56 56),(R Z825 u72 72),(R Z825 u72 72)⟩,⟨Z1642,Z6513,Z1642,Z1642⟩,⟨(R u101 Z2738 101),(R (R Z7294 u21 21) u85 85),(R u101 Z2738 101),(R u101 Z2738 101)⟩,Z3602⟩⟩,⟨⟨⟨Z191,(R (R Z4006 u8 8) u72 72),Z191,Z191⟩,⟨Z1193,(R Z5770 u56 56),Z1193,Z1193⟩,⟨(R Z2112 u97 97),(R Z6795 u82 82),(R Z2112 u97 97),(R Z2112 u97 97)⟩,⟨(R u121 Z2974 121),(R Z7465 u104 104),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u108 Z598 108),Z4530,(R u108 Z598 108),(R u108 Z598 108)⟩,⟨(R u91 Z1390 91),(R Z6116 u82 82),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u101 Z2322 101),(R Z6932 u82 82),(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨Z3210,(R (R Z7587 u21 21) u85 85),Z3210,Z3210⟩⟩,⟨⟨Z742,(R (R Z4799 u8 8) u72 72),Z742,Z742⟩,⟨Z1539,(R (R Z6372 u82 82) u104 104),Z1539,Z1539⟩,⟨(R u108 Z2474 108),Z7071,(R u108 Z2474 108),(R u108 Z2474 108)⟩,⟨Z3378,Z7842,Z3378,Z3378⟩⟩,⟨⟨Z909,Z5172,Z909,Z909⟩,⟨Z1712,(R Z6620 u104 104),Z1712,Z1712⟩,⟨Z2790,(R (R (R Z7324 u21 21) u85 85) u104 104),Z2790,Z2790⟩,Z3668⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32539 ok32539)
