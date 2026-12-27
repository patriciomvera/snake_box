import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1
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
private def s37395 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 3178789) (lf 8781496943784004911136) (lf 155655)) (node (lf 8191210140627843104910) (lf 1008908580776837178) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 4362592287) (lf 720660606197432346) (lf 4362592287) (lf 4362592287)) (node (lf 131407277777123) (lf 9445453618654073847820) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 122891) (lf 3424599) (lf 8781532981377116962864) (lf 122891)) (node (lf 11745419399) (lf 900822190524940316) (lf 11745419399) (lf 11745419399)) (node (lf 7822338331541218279556) (lf 999895882286219312) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7449944145) (lf 9445426598155821203470) (lf 7449944145) (lf 7449944145))) (node (node (lf 7822122132367603810436) (lf 107213659177000) (lf 15570108496) (lf 7822122132367603810436)) (node (lf 4362477615) (lf 864786790262095916) (lf 4362477615) (lf 4362477615)) (node (lf 14698602707) (lf 8190984947447971807240) (lf 14698602707) (lf 14698602707)) (node (lf 13872528070710259417144) (lf 693635711844433940) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 15944730714125) (lf 1144021519816441908) (lf 15944730714125) (lf 15944730714125)) (node (lf 8120639513) (lf 135798813130760) (lf 8120639513) (lf 8120639513)) (node (lf 105785658228184424664121374) (lf 7305703361494888349704) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 141304359002337) (lf 9445453626350655242266) (lf 141304359002337) (lf 141304359002337)))) (node (node (node (lf 873787397950718084) (lf 3244337) (lf 1071944679627030560) (lf 873787397950718084)) (node (lf 88521357631633) (lf 1144039659342381156) (lf 88521357631633) (lf 88521357631633)) (node (lf 12819226783) (lf 87964353069088) (lf 12819226783) (lf 12819226783)) (node (lf 8121032807) (lf 103363488743436) (lf 8121032807) (lf 8121032807))) (node (node (lf 9961593105864873598986) (lf 3391845) (lf 8781695110963702595632) (lf 9961593105864873598986)) (node (lf 97318121824393) (lf 9371954881531346681884) (lf 97318121824393) (lf 97318121824393)) (node (lf 128106595147913) (lf 1112511166905303108) (lf 128106595147913) (lf 128106595147913)) (node (lf 811091) (lf 9529753614) (lf 811091) (lf 811091))) (node (node (lf 7895918115861830975622) (lf 107212584615960) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1466419) (lf 1117009263874179116) (lf 1466419) (lf 1466419)) (node (lf 1761367) (lf 8781289765007005958152) (lf 1761367) (lf 1761367)) (node (lf 16846119099) (lf 846758097832935444) (lf 16846119099) (lf 16846119099))) (node (node (lf 88521223397525) (lf 126457260564582) (lf 88521223397525) (lf 88521223397525)) (node (lf 11585104750433446281242) (lf 1112477078286237708) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 9371954918370892693662) (lf 9445615746041636225032) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 3514795) (lf 8560081968405024210970) (lf 3514795) (lf 3514795)))) (node (node (node (lf 9597689991) (lf 3309885) (lf 999895880608120868) (lf 9597689991)) (node (lf 8265006124671624773776) (lf 6862945485923151052828) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 106115691323553) (lf 1044923082466983968) (lf 106115691323553) (lf 106115691323553)) (node (lf 136904835670185) (lf 1152998479011381260) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 97317584773261) (lf 3441009) (lf 8560181070686570725444) (lf 97317584773261)) (node (lf 1523874) (lf 9298113863140357341214) (lf 1523874) (lf 1523874)) (node (lf 1794255) (lf 122052099571763) (lf 1794255) (lf 1794255)) (node (lf 8389599349) (lf 7305793436785970806798) (lf 8389599349) (lf 8389599349))) (node (node (lf 101715631349909) (lf 963877533110681628) (lf 101715631349909) (lf 101715631349909)) (node (lf 9002857885867424759956) (lf 1135017069743407162) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 745555) (lf 693629111821877256) (lf 745555) (lf 745555)) (node (lf 115457138711704186634616894) (lf 8781496937186935144468) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 18144022454287) (lf 1135033563021803622) (lf 18144022454287) (lf 18144022454287)) (node (lf 33539064504349) (lf 1112477078420455438) (lf 33539064504349) (lf 33539064504349)) (node (lf 140752589668512) (lf 8781650052977196253192) (lf 140752589668512) (lf 140752589668512)) (node (lf 3244303) (lf 10335420442) (lf 3244303) (lf 3244303)))) (node (node (node (lf 145138219417609) (lf 3211591) (lf 655396) (lf 145138219417609)) (node (lf 10773132750418941878306) (lf 1035913683047645212) (lf 10773132750418941878306) (lf 10773132750418941878306)) (node (lf 9445602264933327044768) (lf 135805256138788) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 7449960495) (lf 81373390077966) (lf 7449960495) (lf 7449960495))) (node (node (lf 7748434236364146507923) (lf 3187075) (lf 9445804930211334963268) (lf 7748434236364146507923)) (node (lf 16040468655) (lf 9297996775047603634216) (lf 16040468655) (lf 16040468655)) (node (lf 7449731087) (lf 17181892736) (lf 7449731087) (lf 7449731087)) (node (lf 16443547861) (lf 122055320911886) (lf 16443547861) (lf 16443547861))) (node (node (lf 85232590957989897410068490) (lf 107214463729708) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1466535) (lf 9150621005030519259220) (lf 1466535) (lf 1466535)) (node (lf 8389402653) (lf 720650712538939400) (lf 8389402653) (lf 8389402653)) (node (lf 70927023841345) (lf 122055723565076) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 105014166282395) (lf 1134993977180651550) (lf 105014166282395) (lf 105014166282395)) (node (lf 106115557187741) (lf 1153019920428040206) (lf 106115557187741) (lf 106115557187741)) (node (lf 15638241507) (lf 81373255860236) (lf 15638241507) (lf 15638241507)) (node (lf 3522841) (lf 87966299226144) (lf 3522841) (lf 3522841))))) (node (node (node (node (lf 548883) (lf 3309861) (lf 8191237162221244547104) (lf 548883)) (node (lf 35736342749213) (lf 116561655496788) (lf 35736342749213) (lf 35736342749213)) (node (lf 8523341883) (lf 792718200235491354) (lf 8523341883) (lf 8523341883)) (node (lf 128108608413863) (lf 9395535884) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 147337511018506) (lf 3178845) (lf 8560181059691454447664) (lf 147337511018506)) (node (lf 22542605918217) (lf 9371783744745506291740) (lf 22542605918217) (lf 22542605918217)) (node (lf 1630279) (lf 882808893070671932) (lf 1630279) (lf 1630279)) (node (lf 7449747505) (lf 7231844330904412749838) (lf 7449747505) (lf 7449747505))) (node (node (lf 7822230220957885309060) (lf 107214867136570) (lf 1071978764487606352) (lf 7822230220957885309060)) (node (lf 4362477609) (lf 1008905279020367916) (lf 4362477609) (lf 4362477609)) (node (lf 5704933445) (lf 5460875831733246869512) (lf 5704933445) (lf 5704933445)) (node (lf 1153058410315284664) (lf 720657306655916052) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 1946378253) (lf 1144021520219095098) (lf 1946378253) (lf 1946378253)) (node (lf 16711622837) (lf 891787497708085256) (lf 16711622837) (lf 16711622837)) (node (lf 123710025162911) (lf 8560081958509419560968) (lf 123710025162911) (lf 123710025162911)) (node (lf 141304224751809) (lf 891797393312612378) (lf 141304224751809) (lf 141304224751809)))) (node (node (node (lf 10000375941) (lf 3506485) (lf 130852622024736) (lf 10000375941)) (node (lf 106113677910161) (lf 7084252369413516525592) (lf 106113677910161) (lf 106113677910161)) (node (lf 70922862583857) (lf 846764694902824992) (lf 70922862583857) (lf 70922862583857)) (node (lf 7047258153) (lf 107761535320076) (lf 7047258153) (lf 7047258153))) (node (node (lf 927828394321764486) (lf 3408231) (lf 8781532987974186729532) (lf 927828394321764486)) (node (lf 128105521225897) (lf 9298194926834138529820) (lf 128105521225897) (lf 128105521225897)) (node (lf 1044945627757707400) (lf 1112519962998456388) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 2007267) (lf 1152999578522648590) (lf 2007267) (lf 2007267))) (node (node (lf 18143619751945) (lf 954870333587488792) (lf 18143619751945) (lf 18143619751945)) (node (lf 417811) (lf 1144031961552699436) (lf 417811) (lf 417811)) (node (lf 12618104419007622332438) (lf 666607514057605128) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 14020102025499227619388) (lf 999880487445233684) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 103914386186389) (lf 1008922877850550356) (lf 103914386186389) (lf 103914386186389)) (node (lf 12685107355) (lf 882803942651101196) (lf 12685107355) (lf 12685107355)) (node (lf 8657838175) (lf 8560181037701221892104) (lf 8657838175) (lf 8657838175)) (node (lf 3211529) (lf 8560136011600552755226) (lf 3211529) (lf 3211529)))) (node (node (node (lf 10134610055) (lf 3375425) (lf 12616957988) (lf 10134610055)) (node (lf 2617548835) (lf 8264898035527627112476) (lf 2617548835) (lf 2617548835)) (node (lf 141300197728441) (lf 1153009474127421472) (lf 141300197728441) (lf 141300197728441)) (node (lf 1117020815994978472) (lf 140746884644876) (lf 1117020815994978472) (lf 1117020815994978472))) (node (node (lf 792721505079378060) (lf 3391859) (lf 999906875724660804) (lf 792721505079378060)) (node (lf 33538393350157) (lf 810740295393443880) (lf 33538393350157) (lf 33538393350157)) (node (lf 13758931085) (lf 130853897093200) (lf 13758931085) (lf 13758931085)) (node (lf 8389566549) (lf 8560172033800502018062) (lf 8389566549) (lf 8389566549))) (node (node (lf 828750302635278484) (lf 1116999920441557020) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 974905) (lf 9298276008120105762874) (lf 974905) (lf 974905)) (node (lf 6376087579) (lf 7305604282303086018568) (lf 6376087579) (lf 6376087579)) (node (lf 141304358887615) (lf 8781532965983954173972) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 34636831121423) (lf 711654512695427100) (lf 34636831121423) (lf 34636831121423)) (node (lf 35738221977645) (lf 846754799298174990) (lf 35738221977645) (lf 35738221977645)) (node (lf 6778806307) (lf 9445804897225986129928) (lf 6778806307) (lf 6778806307)) (node (lf 3391763) (lf 1153006175592775706) (lf 3391763) (lf 3391763)))) (node (node (node (lf 110512261111941) (lf 3195211) (lf 140746078945316) (lf 110512261111941)) (node (lf 10773348927599370633253) (lf 6641611578635998052380) (lf 10773348927599370633253) (lf 10773348927599370633253)) (node (lf 680003) (lf 140754065293348) (lf 680003) (lf 680003)) (node (lf 69826438324327) (lf 9445399576558056931342) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 46731190542357) (lf 3416479) (lf 1071965570347958342) (lf 46731190542357)) (node (lf 131404458762415) (lf 1008916278968844328) (lf 131404458762415) (lf 131404458762415)) (node (lf 16040845519) (lf 1071984266676387944) (lf 16040845519) (lf 16040845519)) (node (lf 1040503) (lf 8560289127390813863950) (lf 1040503) (lf 1040503))) (node (node (lf 102815008776339) (lf 116561319460908) (lf 102815008776339) (lf 102815008776339)) (node (lf 2023615) (lf 9372081013107238862932) (lf 2023615) (lf 2023615)) (node (lf 1567320846489042972) (lf 8781370829800298774536) (lf 1567320846489042972) (lf 1567320846489042972)) (node (lf 8658083937) (lf 8560289130689348747284) (lf 8658083937) (lf 8658083937))) (node (node (lf 105014166282383) (lf 810740301567524904) (lf 105014166282383) (lf 105014166282383)) (node (lf 139100906021021) (lf 792714906264010772) (lf 139100906021021) (lf 139100906021021)) (node (lf 15638241477) (lf 84671790792716) (lf 15638241477) (lf 15638241477)) (node (lf 3277083) (lf 1071944679626670112) (lf 3277083) (lf 3277083))))) (node (node (node (node (lf 1335429) (lf 3457321) (lf 891800692518862880) (lf 1335429)) (node (lf 53330676293663) (lf 1135023663994601556) (lf 53330676293663) (lf 53330676293663)) (node (lf 96114251527134608856825886) (lf 84667764465690) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 9076870068535266394278) (lf 7305703363693911605260) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 918820095555379332) (lf 3293533) (lf 1044931877553176624) (lf 918820095555379332)) (node (lf 26940786647049) (lf 1117002669220626460) (lf 26940786647049) (lf 26940786647049)) (node (lf 98531217821735768159698950) (lf 12617441340) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 8657707057) (lf 8560009904213916385294) (lf 8657707057) (lf 8657707057))) (node (node (lf 2080563219) (lf 117660831580246) (lf 130856782774366) (lf 2080563219)) (node (lf 106114751783057) (lf 954865381221548076) (lf 106114751783057) (lf 106114751783057)) (node (lf 117112149942421) (lf 6493893499862860808200) (lf 117112149942421) (lf 117112149942421)) (node (lf 8389615723) (lf 7305631310497920057364) (lf 8389615723) (lf 8389615723))) (node (node (lf 2214830101) (lf 1008913531800387648) (lf 2214830101) (lf 2214830101)) (node (lf 12416524441) (lf 135798813491208) (lf 12416524441) (lf 12416524441)) (node (lf 122610245099679) (lf 8560136001704948105224) (lf 122610245099679) (lf 122610245099679)) (node (lf 1157564759124213952) (lf 1044919782924910618) (lf 1157564759124213952) (lf 1157564759124213952)))) (node (node (node (lf 1006706695) (lf 3473719) (lf 9445732852826087604256) (lf 1006706695)) (node (lf 123705863938193) (lf 8265006119719660945432) (lf 123705863938193) (lf 123705863938193)) (node (lf 70922862567457) (lf 1112496870838009888) (lf 70922862567457) (lf 70922862567457)) (node (lf 128108608659657) (lf 108861046964236) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 79724190736521) (lf 3539303) (lf 122058407919676) (lf 79724190736521)) (node (lf 1044936280432255142) (lf 783713199668428830) (lf 1044936280432255142) (lf 1044936280432255142)) (node (lf 876623) (lf 16577511494) (lf 876623) (lf 876623)) (node (lf 2023635) (lf 96766553096206) (lf 2023635) (lf 2023635))) (node (node (lf 84626873552489231146975240) (lf 878294296783290396) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 1466515) (lf 9297996778346138517550) (lf 1466515) (lf 1466515)) (node (lf 122609976533143) (lf 7305577260705321746440) (lf 122609976533143) (lf 122609976533143)) (node (lf 17249050869) (lf 7305703368091958116372) (lf 17249050869) (lf 17249050869))) (node (node (lf 103914654638221) (lf 1144031966183538774) (lf 103914654638221) (lf 103914654638221)) (node (lf 16845856923) (lf 9395658764) (lf 16845856923) (lf 16845856923)) (node (lf 70925010329633) (lf 1044909887320621064) (lf 70925010329633) (lf 70925010329633)) (node (lf 3178765) (lf 8560172040397571784730) (lf 3178765) (lf 3178765)))) (node (node (node (lf 13356032135) (lf 3547567) (lf 999906875724562468) (lf 13356032135)) (node (lf 24741763391523) (lf 9297915703657241051164) (lf 24741763391523) (lf 24741763391523)) (node (lf 106115288670369) (lf 5369126948) (lf 106115288670369) (lf 106115288670369)) (node (lf 16913301708) (lf 5682263785514463297550) (lf 16913301708) (lf 16913301708))) (node (node (lf 1812111379) (lf 3252619) (lf 122058944790596) (lf 1812111379)) (node (lf 26941189316623) (lf 1008898681950535720) (lf 26941189316623) (lf 26941189316623)) (node (lf 6376005711) (lf 140754065293392) (lf 6376005711) (lf 6376005711)) (node (lf 7852433461) (lf 108861181181966) (lf 7852433461) (lf 7852433461))) (node (node (lf 1269787) (lf 963877533244899358) (lf 1269787) (lf 1269787)) (node (lf 974871) (lf 9150593972437638709312) (lf 974871) (lf 974871)) (node (lf 14698569883) (lf 8559982879317617229832) (lf 14698569883) (lf 14698569883)) (node (lf 9445881521099734106334) (lf 8191246162823429537812) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 52228882915343) (lf 109961632940060) (lf 52228882915343) (lf 52228882915343)) (node (lf 68723839311917) (lf 98415820800014) (lf 68723839311917) (lf 68723839311917)) (node (lf 15504007331) (lf 8190993956846249820172) (lf 15504007331) (lf 15504007331)) (node (lf 3227925) (lf 140747824168986) (lf 3227925) (lf 3227925)))) (node (node (node (lf 110512261243017) (lf 3244369) (lf 17180917796) (lf 110512261243017)) (node (lf 6912548903) (lf 9297942725255005323292) (lf 6912548903) (lf 6912548903)) (node (lf 1859779) (lf 1112497971423395888) (lf 1859779) (lf 1859779)) (node (lf 140203773452463) (lf 6936669404126758780942) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 10182981046451145187346) (lf 3359103) (lf 130855172161606) (lf 10182981046451145187346)) (node (lf 16040452239) (lf 9371900844932887904296) (lf 16040452239) (lf 16040452239)) (node (lf 184724396580942) (lf 5239505895649074839560) (lf 184724396580942) (lf 184724396580942)) (node (lf 2089207) (lf 9445777878926756741134) (lf 2089207) (lf 2089207))) (node (node (lf 981886983952629915) (lf 109964250431534) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 4362543157) (lf 9298276032309361573990) (lf 4362543157) (lf 4362543157)) (node (lf 53332690034775) (lf 882780298319003656) (lf 53332690034775) (lf 53332690034775)) (node (lf 70926889590849) (lf 9445804903823055896596) (lf 70926889590849) (lf 70926889590849))) (node (node (lf 105014032031887) (lf 1134999474738790440) (lf 105014032031887) (lf 105014032031887)) (node (lf 139100905971869) (lf 1112496870032703508) (lf 139100905971869) (lf 139100905971869)) (node (lf 57731273482311) (lf 6936696424625011425292) (lf 57731273482311) (lf 57731273482311)) (node (lf 3490079) (lf 792721500716531744) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 1597575) (lf 3440943) (lf 9445624766435030515744) (lf 1597575)) (node (lf 10625756950164884652056) (lf 1035951069262037088) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 17114341567) (lf 1112511164086730778) (lf 17114341567) (lf 17114341567)) (node (lf 1908841) (lf 8560081960708442816524) (lf 1908841) (lf 1908841))) (node (node (lf 1171471) (lf 3277151) (lf 130853695766576) (lf 1171471)) (node (lf 57727649128457) (lf 9371909845535072895004) (lf 57727649128457) (lf 57727649128457)) (node (lf 8486466154191170060422) (lf 107764152664132) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1657395038596497456) (lf 846754799298052110) (lf 1657395038596497456) (lf 1657395038596497456))) (node (node (lf 10671546515) (lf 136352529252472) (lf 140753461313646) (lf 10671546515)) (node (lf 97318457376912) (lf 1135012667535654956) (lf 97318457376912) (lf 97318457376912)) (node (lf 134154714497172) (lf 639585919246123016) (lf 134154714497172) (lf 134154714497172)) (node (lf 16980599003) (lf 8560009907512451268628) (lf 16980599003) (lf 16980599003))) (node (node (lf 33537050976269) (lf 116561655914580) (lf 33537050976269) (lf 33537050976269)) (node (lf 1531963) (lf 1044909887320383496) (lf 1531963) (lf 1531963)) (node (lf 9371954918371161194702) (lf 107761266884616) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 3195139) (lf 7305703371390492999706) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1543626759) (lf 3440955) (lf 882802288551657508) (lf 1543626759)) (node (lf 123708011454609) (lf 9371657643955939688476) (lf 123708011454609) (lf 123708011454609)) (node (lf 96718788228420168508112928) (lf 87968916832288) (lf 96718788228420168508112928) (lf 96718788228420168508112928)) (node (lf 128108608430249) (lf 9395896332) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 97316511015049) (lf 3441003) (lf 8781695117560772362300) (lf 97316511015049)) (node (lf 12550791331) (lf 1144001175226777630) (lf 12550791331) (lf 12550791331)) (node (lf 1695949) (lf 655411) (lf 1695949) (lf 1695949)) (node (lf 2056371) (lf 7231970431693979353102) (lf 2056371) (lf 2056371))) (node (node (lf 88520954929301) (lf 878304192388087836) (lf 88520954929301) (lf 88520954929301)) (node (lf 93091568025198314593337364) (lf 9298276001523035996206) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1108007568553853078) (lf 8559955857719852957704) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 1153060609606975676) (lf 8560081965106489327636) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 846764701413228684) (lf 1144037463741677664) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 35738222026797) (lf 666610813599121422) (lf 35738222026797) (lf 35738222026797)) (node (lf 70925010214945) (lf 127552476479496) (lf 70925010214945) (lf 70925010214945)) (node (lf 3293453) (lf 108861986488346) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1188972293469052934) (lf 3260741) (lf 13288128548) (lf 1188972293469052934)) (node (lf 29140078370853) (lf 864776894657429532) (lf 29140078370853) (lf 29140078370853)) (node (lf 7121298999747529801888) (lf 2023460) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 16913301708) (lf 6936642382528994508814) (lf 16913301708) (lf 16913301708))) (node (node (lf 82814444134824463330082835) (lf 3449251) (lf 8560289157077627813956) (lf 82814444134824463330082835)) (node (lf 91277957943850287122137102) (lf 900818892795314216) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 7449731143) (lf 16577790056) (lf 7449731143) (lf 7449731143)) (node (lf 16712114357) (lf 999877188910710798) (lf 16712114357) (lf 16712114357))) (node (node (lf 85231410240267290920763402) (lf 1026927928699289640) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1515687) (lf 1008922878186094676) (lf 1515687) (lf 1515687)) (node (lf 6510305309) (lf 6493974564656153624584) (lf 6510305309) (lf 6510305309)) (node (lf 9408965512754617893054) (lf 999880487445594132) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 86441664369572614550798358) (lf 1134992877669023772) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 95509714830349899919622172) (lf 9530433550) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 57731139018789) (lf 5682263784414951669772) (lf 57731139018789) (lf 57731139018789)) (node (lf 3375385) (lf 9445804907121590779930) (lf 3375385) (lf 3375385)))) (node (node (node (lf 7379454317793297612932) (lf 3162451) (lf 882802289357127728) (lf 7379454317793297612932)) (node (lf 11342766215) (lf 9150395794262824747036) (lf 11342766215) (lf 11342766215)) (node (lf 178127595151426) (lf 11811577904) (lf 178127595151426) (lf 178127595151426)) (node (lf 131407076245678) (lf 84671925010446) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 99516071190661) (lf 3539327) (lf 9445732873716808532038) (lf 99516071190661)) (node (lf 1450033) (lf 9371954888128416448552) (lf 1450033) (lf 1450033)) (node (lf 102157552558725185994768402) (lf 6936606350433440595976) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 13872528070710259515496) (lf 6493947549655459119124) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 18143888236565) (lf 878307492533633076) (lf 18143888236565) (lf 18143888236565)) (node (lf 4362543129) (lf 693629112828510216) (lf 4362543129) (lf 4362543129)) (node (lf 52232909938719) (lf 999873890375467016) (lf 52232909938719) (lf 52232909938719)) (node (lf 8658034785) (lf 720660608143589402) (lf 8658034785) (lf 8658034785))) (node (node (lf 122608365592719) (lf 126453501706284) (lf 122608365592719) (lf 122608365592719)) (node (lf 1135012671898730652) (lf 9933086740) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 61029808136231) (lf 87970325725196) (lf 61029808136231) (lf 61029808136231)) (node (lf 3244321) (lf 8781442900588476366880) (lf 3244321) (lf 3244321)))))) (node (node (node (node (node (lf 286727) (lf 3195173) (lf 7305793446681575456800) (lf 286727)) (node (lf 8191210140627843072142) (lf 1116994971833925690) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 8523358271) (lf 84665818185754) (lf 8523358271) (lf 8523358271)) (node (lf 128108608643271) (lf 792710503452672012) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 221195) (lf 3473751) (lf 891809488611885104) (lf 221195)) (node (lf 15503581351) (lf 7822257242551085383708) (lf 15503581351) (lf 15503581351)) (node (lf 8412634141899923931268) (lf 1044931877552939056) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7449944113) (lf 720654008121032718) (lf 7449944113) (lf 7449944113))) (node (node (lf 7822230220957885309074) (lf 13087408172) (lf 15972810832) (lf 7822230220957885309074)) (node (lf 35737416605737) (lf 837768490630152236) (lf 35737416605737) (lf 35737416605737)) (node (lf 14430134419) (lf 8559919828922833928200) (lf 14430134419) (lf 14430134419)) (node (lf 141303956185273) (lf 84672327663636) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 33537051025429) (lf 878307492936286266) (lf 33537051025429) (lf 33537051025429)) (node (lf 12953526453) (lf 792708304630841352) (lf 12953526453) (lf 12953526453)) (node (lf 140202833862875) (lf 792708306576998408) (lf 140202833862875) (lf 140202833862875)) (node (lf 141304359002305) (lf 792718200034066458) (lf 141304359002305) (lf 141304359002305)))) (node (node (node (lf 9463472261) (lf 3309873) (lf 1153009474127659040) (lf 9463472261)) (node (lf 123705863954589) (lf 1135033559599251558) (lf 123705863954589) (lf 123705863954589)) (node (lf 17114325167) (lf 87968916471840) (lf 17114325167) (lf 17114325167)) (node (lf 7047274537) (lf 8781496932788888633356) (lf 7047274537) (lf 7047274537))) (node (node (lf 96217938927759) (lf 3424613) (lf 7305793462074738245692) (lf 96217938927759)) (node (lf 128104984289447) (lf 8486529180390187106332) (lf 128104984289447) (lf 128104984289447)) (node (lf 128106595131529) (lf 1044942877702815812) (lf 128106595131529) (lf 128106595131529)) (node (lf 111830139851395718072385586) (lf 999877188910350350) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1253401) (lf 878300893584719896) (lf 1253401) (lf 1253401)) (node (lf 434227) (lf 1135023662652096556) (lf 434227) (lf 434227)) (node (lf 52232641470535) (lf 9445372551661757775880) (lf 52232641470535) (lf 52232641470535)) (node (lf 2072701) (lf 882786895388770324) (lf 2072701) (lf 2072701))) (node (node (lf 88521223397517) (lf 136352865214584) (lf 88521223397517) (lf 88521223397517)) (node (lf 11585104751532957909018) (lf 792710503654096908) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 9371950412022486253726) (lf 891787498379329544) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 3547567) (lf 8781442897289941483546) (lf 3547567) (lf 3547567)))) (node (node (node (lf 10134560903) (lf 3326269) (lf 1071953475719790628) (lf 10134560903)) (node (lf 8265006124671624741008) (lf 7084306414808068325404) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 141300197744817) (lf 1112516662047604768) (lf 141300197744817) (lf 141300197744817)) (node (lf 1117020816129425576) (lf 122055186694156) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 97317584773257) (lf 3457393) (lf 8781541999571487998020) (lf 97317584773257)) (node (lf 12483674274) (lf 9371954882630858309662) (lf 12483674274) (lf 12483674274)) (node (lf 1794243) (lf 122057803939920) (lf 1794243) (lf 1794243)) (node (lf 8121131109) (lf 882783597659455502) (lf 8121131109) (lf 8121131109))) (node (node (lf 101715094446217) (lf 1008913529384468508) (lf 101715094446217) (lf 101715094446217)) (node (lf 1098979476296319124) (lf 9150539925943575281722) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 1007707) (lf 6493947543058389352456) (lf 1007707) (lf 1007707)) (node (lf 115457138711701987074490430) (lf 882786896194338836) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 52229017165851) (lf 1144040762276560998) (lf 52229017165851) (lf 52229017165851)) (node (lf 68723570860085) (lf 78068748419086) (lf 68723570860085) (lf 68723570860085)) (node (lf 140752589668512) (lf 9445732839631948070920) (lf 140752589668512) (lf 140752589668512)) (node (lf 3260687) (lf 999883785980477466) (lf 3260687) (lf 3260687)))) (node (node (node (lf 110510650499207) (lf 3227975) (lf 122052099571748) (lf 110510650499207)) (node (lf 10773348923201055662114) (lf 1116978477548273692) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 9445602263833815416992) (lf 130849266098212) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 8523735143) (lf 8191020979543525720078) (lf 8523735143) (lf 8523735143))) (node (node (lf 1220629) (lf 3219847) (lf 13288210502) (lf 1220629)) (node (lf 97318524477583) (lf 8265006128515753967656) (lf 97318524477583) (lf 97318524477583)) (node (lf 14966972615) (lf 1112516666208354398) (lf 14966972615) (lf 14966972615)) (node (lf 16443547829) (lf 127552879132686) (lf 16443547829) (lf 16443547829))) (node (node (lf 102815008792731) (lf 107214866432044) (lf 102815008792731) (lf 102815008792731)) (node (lf 1466519) (lf 9298194957620464107604) (lf 1466519) (lf 1466519)) (node (lf 8389304349) (lf 87970057289736) (lf 8389304349) (lf 8389304349)) (node (lf 8658083961) (lf 127553281785876) (lf 8658083961) (lf 8658083961))) (node (node (lf 122606352326811) (lf 1144001176435408926) (lf 122606352326811) (lf 122606352326811)) (node (lf 139101174472891) (lf 1153057303823384590) (lf 139101174472891) (lf 139101174472891)) (node (lf 128108474425541) (lf 5903651734897633214476) (lf 128108474425541) (lf 128108474425541)) (node (lf 3162395) (lf 10737713184) (lf 3162395) (lf 3162395))))) (node (node (node (node (lf 9518817198302440800262) (lf 3326245) (lf 8560172043696106668064) (lf 9518817198302440800262)) (node (lf 53328528793629) (lf 123158725263456) (lf 53328528793629) (lf 53328528793629)) (node (lf 4228243487) (lf 792718204798894106) (lf 4228243487) (lf 4228243487)) (node (lf 131407143526599) (lf 1044912086343516172) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 1206988891270258698) (lf 3195229) (lf 8781541988576371720240) (lf 1206988891270258698)) (node (lf 26940786663433) (lf 8265006121918684200988) (lf 26940786663433) (lf 26940786663433)) (node (lf 12027736550504854511682) (lf 1112496872717058108) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 8657903697) (lf 720654011073822734) (lf 8657903697) (lf 8657903697))) (node (node (lf 1677910035) (lf 107215269789760) (lf 1153049056546455632) (lf 1677910035)) (node (lf 11215908654132681343016) (lf 1035926877187244076) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 5704933397) (lf 5682236760618164142088) (lf 5704933397) (lf 5704933397)) (node (lf 1121531563521933496) (lf 6493974571253223391252) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 4093878299) (lf 109964250579008) (lf 4093878299) (lf 4093878299)) (node (lf 12953526441) (lf 1112497968739041288) (lf 12953526441) (lf 12953526441)) (node (lf 140202833862863) (lf 8781442887394336833544) (lf 140202833862863) (lf 140202833862863)) (node (lf 141304224555201) (lf 84667764342810) (lf 141304224555201) (lf 141304224555201)))) (node (node (node (lf 13221601413) (lf 3359031) (lf 140748226822176) (lf 13221601413)) (node (lf 123705863954577) (lf 8264843990133075312664) (lf 123705863954577) (lf 123705863954577)) (node (lf 35738222010417) (lf 1112492472791433248) (lf 35738222010417) (lf 35738222010417)) (node (lf 66527500738601) (lf 8560172032700990390284) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 927837190414786694) (lf 3424615) (lf 108864268189756) (lf 927837190414786694)) (node (lf 128104984289417) (lf 9298275991627431346204) (lf 128104984289417) (lf 128104984289417)) (node (lf 127556839325832) (lf 1153057307447263300) (lf 127556839325832) (lf 127556839325832)) (node (lf 2007251) (lf 7231916388498450808846) (lf 2007251) (lf 2007251))) (node (node (lf 31338296188949) (lf 1008913529116033048) (lf 31338296188949) (lf 31338296188949)) (node (lf 1482931) (lf 1117015860944044076) (lf 1482931) (lf 1482931)) (node (lf 122609976631495) (lf 6493920521460625080328) (lf 122609976631495) (lf 122609976631495)) (node (lf 17249050875) (lf 1071938082556903444) (lf 17249050875) (lf 17249050875))) (node (node (lf 103914386186381) (lf 1035944475614822484) (lf 103914386186381) (lf 103914386186381)) (node (lf 16845873339) (lf 1112496869495832588) (lf 16845873339) (lf 16845873339)) (node (lf 6510338081) (lf 9445624753240890982408) (lf 6510338081) (lf 6510338081)) (node (lf 3227913) (lf 7305793443383040573466) (lf 3227913) (lf 3227913)))) (node (node (node (lf 11208351879) (lf 3408193) (lf 891820483057057828) (lf 11208351879)) (node (lf 10699552943005363372067) (lf 8412471988117571960860) (lf 10699552943005363372067) (lf 10699552943005363372067)) (node (lf 106115557105825) (lf 96765009592356) (lf 106115557105825) (lf 106115557105825)) (node (lf 7449960547) (lf 9445732841830971326476) (lf 7449960547) (lf 7449960547))) (node (node (lf 792721505079378056) (lf 3424627) (lf 1044942872669454404) (lf 792721505079378056)) (node (lf 33538124849165) (lf 864783491727196200) (lf 33538124849165) (lf 33538124849165)) (node (lf 1679501) (lf 135805658841168) (lf 1679501) (lf 1679501)) (node (lf 8389566517) (lf 8781532962685419290638) (lf 8389566517) (lf 8389566517))) (node (node (lf 828746454143238280) (lf 1144021518205829148) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 516135) (lf 9372080998813587701818) (lf 516135) (lf 516135)) (node (lf 14967070931) (lf 693629114774667272) (lf 14967070931) (lf 14967070931)) (node (lf 141304358756543) (lf 9445615752638705991700) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 52229017165839) (lf 756690508969213980) (lf 52229017165839) (lf 52229017165839)) (node (lf 35738221977629) (lf 846775145766289422) (lf 35738221977629) (lf 35738221977629)) (node (lf 7181492323) (lf 5903597691702104670220) (lf 7181492323) (lf 7181492323)) (node (lf 3424531) (lf 122056126218266) (lf 3424531) (lf 3424531)))) (node (node (node (lf 92919001391241) (lf 3342667) (lf 14898937892) (lf 92919001391241)) (node (lf 1368103) (lf 7084333436405832597532) (lf 1368103) (lf 1368103)) (node (lf 1614019) (lf 846773490995847216) (lf 1614019) (lf 1614019)) (node (lf 61030076833839) (lf 5903651735997144842254) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 46732801155093) (lf 3441021) (lf 1153030364848586822) (lf 46732801155093)) (node (lf 131403519221903) (lf 1135017068535447592) (lf 131403519221903) (lf 131403519221903)) (node (lf 14966972559) (lf 1112519965414375528) (lf 14966972559) (lf 14966972559)) (node (lf 974951) (lf 8781650056275731136526) (lf 974951) (lf 974951))) (node (node (lf 120409073901723) (lf 117660831105068) (lf 120409073901723) (lf 120409073901723)) (node (lf 1368215) (lf 9371981940512506298464) (lf 1368215) (lf 1368215)) (node (lf 1567320846086340636) (lf 9445453616455050592264) (lf 1567320846086340636) (lf 1567320846086340636)) (node (lf 8658083905) (lf 8781650059574266019860) (lf 8658083905) (lf 8658083905))) (node (node (lf 122606352326799) (lf 864783497096069160) (lf 122606352326799) (lf 122606352326799)) (node (lf 106115557138589) (lf 1112485874916261908) (lf 106115557138589) (lf 106115557138589)) (node (lf 16443547845) (lf 8191048000041778364428) (lf 16443547845) (lf 16443547845)) (node (lf 3326235) (lf 1153009474127298592) (lf 3326235) (lf 3326235))))) (node (node (node (node (lf 1597573) (lf 3391789) (lf 108862389141536) (lf 1597573)) (node (lf 53328528777241) (lf 1144030863249358932) (lf 53328528777241) (lf 53328528777241)) (node (lf 12953575611) (lf 84670381948954) (lf 12953575611) (lf 12953575611)) (node (lf 9076843046387410583718) (lf 792710505600253964) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 112159850864772) (lf 3342685) (lf 1071953475720052784) (lf 112159850864772)) (node (lf 57727649128485) (lf 9150539909450900865052) (lf 57727649128485) (lf 57727649128485)) (node (lf 8486466157489772093634) (lf 1112516663926652988) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 1657395038999347280) (lf 8781370833098833657870) (lf 1657395038999347280) (lf 1657395038999347280))) (node (node (lf 5838725143) (lf 123158389719136) (lf 140752387571806) (lf 5838725143)) (node (lf 106114751733905) (lf 1135009369000722476) (lf 106114751733905) (lf 106114751733905)) (node (lf 134704470204565) (lf 6936615357632695353352) (lf 134704470204565) (lf 134704470204565)) (node (lf 8389615675) (lf 720657309608706068) (lf 8389615675) (lf 8389615675))) (node (node (lf 33537319477261) (lf 1035935129564659776) (lf 33537319477261) (lf 33537319477261)) (node (lf 16711622825) (lf 9127223304) (lf 16711622825) (lf 16711622825)) (node (lf 140202699612319) (lf 8781496930589865377800) (lf 140202699612319) (lf 140202699612319)) (node (lf 1157564758855778496) (lf 1071941381091786778) (lf 1157564758855778496) (lf 1157564758855778496)))) (node (node (node (lf 1543577607) (lf 3522871) (lf 8781695102167609573408) (lf 1543577607)) (node (lf 106113677861009) (lf 954873082366558232) (lf 106113677861009) (lf 106113677861009)) (node (lf 70922862469153) (lf 1112497970349654048) (lf 70922862469153) (lf 70922862469153)) (node (lf 128108608659625) (lf 8191246158425383026700) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 88520417992845) (lf 3211625) (lf 127555966140476) (lf 88520417992845)) (node (lf 1044931881915957384) (lf 864777994169057310) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 647179) (lf 1112516664597741638) (lf 647179) (lf 647179)) (node (lf 2023603) (lf 8191147080333092323342) (lf 2023603) (lf 2023603))) (node (node (lf 10330428900450345598996) (lf 107212853051420) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 1482805) (lf 9150539919346505515054) (lf 1482805) (lf 1482805)) (node (lf 1108007568553951430) (lf 666607517010395144) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 141304224719037) (lf 792714903646765076) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 103914386137229) (lf 1035951072684589152) (lf 103914386137229) (lf 103914386137229)) (node (lf 9224227824150620029082) (lf 9396215820) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 8657838161) (lf 1071931485487497224) (lf 8657838161) (lf 8657838161)) (node (lf 3195149) (lf 8781532969282489057306) (lf 3195149) (lf 3195149)))) (node (node (node (lf 7305658333200028598407) (lf 3178821) (lf 1071964470836232228) (lf 7305658333200028598407)) (node (lf 55528088969251) (lf 9371702679952213475356) (lf 55528088969251) (lf 55528088969251)) (node (lf 141300197695665) (lf 7986610212) (lf 141300197695665) (lf 141300197695665)) (node (lf 2064612) (lf 5903624714399380570126) (lf 2064612) (lf 2064612))) (node (node (lf 5570207763) (lf 3375481) (lf 127556503011396) (lf 5570207763)) (node (lf 61026184060943) (lf 7822203205952626606120) (lf 61026184060943) (lf 61026184060943)) (node (lf 7449747535) (lf 14898937907) (lf 7449747535) (lf 7449747535)) (node (lf 16980582645) (lf 8191246159524894654478) (lf 16980582645) (lf 16980582645))) (node (node (lf 17044376608787) (lf 1008913529518686238) (lf 17044376608787) (lf 17044376608787)) (node (lf 93696104730989123072213014) (lf 9298167925027583557696) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 16846119067) (lf 8781343808202534502408) (lf 16846119067) (lf 16846119067)) (node (lf 9445881521099734106302) (lf 8560181044298291658772) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 52228882882575) (lf 954848892573876252) (lf 52228882882575) (lf 52228882882575)) (node (lf 33538661785629) (lf 135799216144398) (lf 33538661785629) (lf 33538661785629)) (node (lf 1035953273856082082) (lf 8559928838321111941132) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3277077) (lf 8560289133987883630618) (lf 3277077) (lf 3277077)))) (node (node (node (lf 6198790635083801870468) (lf 3260753) (lf 1153052355081388068) (lf 6198790635083801870468)) (node (lf 6912598055) (lf 6862999529118679597084) (lf 6912598055) (lf 6912598055)) (node (lf 1613893) (lf 96762392371248) (lf 1613893) (lf 1613893)) (node (lf 140203773255855) (lf 7231817309306648477710) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 10182981059645553156114) (lf 3383707) (lf 140750776959046) (lf 10182981059645553156114)) (node (lf 131403384938639) (lf 8412724196293774934056) (lf 131403384938639) (lf 131403384938639)) (node (lf 5839167571) (lf 5460866824533992112136) (lf 5839167571) (lf 5839167571)) (node (lf 2023655) (lf 9445804900524521013262) (lf 2023655) (lf 2023655))) (node (node (lf 981886983818403986) (lf 1035935128356700206) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 3825639449) (lf 135798813253640) (lf 3825639449) (lf 3825639449)) (node (lf 69825498701911) (lf 891787497707962376) (lf 69825498701911) (lf 69825498701911)) (node (lf 8658067553) (lf 720660605190799386) (lf 8658067553) (lf 8658067553))) (node (node (lf 122606218076303) (lf 98965710602284) (lf 122606218076303) (lf 122606218076303)) (node (lf 864795044787683484) (lf 81369229582356) (lf 864795044787683484) (lf 864795044787683484)) (node (lf 61029942616135) (lf 7231844329804901122060) (lf 61029942616135) (lf 61029942616135)) (node (lf 3522847) (lf 96767761055776) (lf 3522847) (lf 3522847))))) (node (node (node (node (lf 1335443) (lf 3457327) (lf 10738073632) (lf 1335443)) (node (lf 10625756967207516225564) (lf 1117015862554853472) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 12819325103) (lf 1044919782925033498) (lf 12819325103) (lf 12819325103)) (node (lf 7047274597) (lf 8781442889593360089100) (lf 7047274597) (lf 7047274597))) (node (node (lf 9961448981879698046982) (lf 3318163) (lf 140749300564016) (lf 9961448981879698046982)) (node (lf 57728185999369) (lf 8412724189696705167388) (lf 57728185999369) (lf 57728185999369)) (node (lf 8486466157489704943750) (lf 135802840023108) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1007733) (lf 882783596853886990) (lf 1007733) (lf 1007733))) (node (node (lf 14429642899) (lf 138551552508028) (lf 8781695136252470034526) (lf 14429642899)) (node (lf 105564995960976) (lf 116561655005228) (lf 105564995960976) (lf 105564995960976)) (node (lf 1098995421161226388) (lf 78074452492296) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 16980598971) (lf 8781370836397368541204) (lf 16980598971) (lf 16980598971))) (node (node (lf 1946329101) (lf 117661167542358) (lf 1946329101) (lf 1946329101)) (node (lf 34638710399003) (lf 1112516660436992008) (lf 34638710399003) (lf 34638710399003)) (node (lf 8265145767599913156766) (lf 8191237149027105013768) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 3227907) (lf 792718202181648410) (lf 3227907) (lf 3227907)))) (node (node (node (lf 2617368583) (lf 3522875) (lf 891809487940616228) (lf 2617368583)) (node (lf 7084274890716363292816) (lf 756690502258327580) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 106115691421873) (lf 135800424103968) (lf 106115691421873) (lf 106115691421873)) (node (lf 136904835899593) (lf 999876089399083020) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 97317584773263) (lf 3285391) (lf 891820483728162884) (lf 97317584773263)) (node (lf 12483674274) (lf 9297942726354516951070) (lf 12483674274) (lf 12483674274)) (node (lf 1679555) (lf 1466448) (lf 1679555) (lf 1679555)) (node (lf 1859795) (lf 103363622961166) (lf 1859795) (lf 1859795))) (node (node (lf 84122774184073) (lf 878307490923020316) (lf 84122774184073) (lf 84122774184073)) (node (lf 103916265447573) (lf 7084387492795500675124) (lf 103916265447573) (lf 103916265447573)) (node (lf 9076798001593970114710) (lf 8781316786604770230280) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2089087) (lf 8781442893991406600212) (lf 2089087) (lf 2089087))) (node (node (lf 846763051944411276) (lf 1035953271707844708) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 35738222026781) (lf 693632411363393550) (lf 35738222026781) (lf 35738222026781)) (node (lf 141302345490593) (lf 130851011411976) (lf 141302345490593) (lf 141302345490593)) (node (lf 3326221) (lf 8191246166121964421146) (lf 3326221) (lf 3326221)))) (node (node (node (lf 145137145552902) (lf 3293509) (lf 999907975236206628) (lf 145137145552902)) (node (lf 55528357437477) (lf 109961632120860) (lf 55528357437477) (lf 55528357437477)) (node (lf 9445602264933595545776) (lf 122053777408036) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1957999) (lf 7231790287708884205582) (lf 1957999) (lf 1957999))) (node (node (lf 10134659219) (lf 3473785) (lf 8781650085962545086532) (lf 10134659219)) (node (lf 11879702695) (lf 8264952085320225423400) (lf 11879702695) (lf 11879702695)) (node (lf 5302181903) (lf 15972810803) (lf 5302181903) (lf 5302181903)) (node (lf 16980549861) (lf 1044913185855504398) (lf 16980549861) (lf 16980549861))) (node (node (lf 85232590831888008332066826) (lf 1035935127954047016) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1515671) (lf 1117009269243183188) (lf 1515671) (lf 1515671)) (node (lf 8389353557) (lf 6936696422425988169736) (lf 8389353557) (lf 8389353557)) (node (lf 2105473) (lf 1044916484390387732) (lf 2105473) (lf 2105473))) (node (node (lf 86441664369572614550765582) (lf 963857191340261406) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 95509714816837451367415836) (lf 16577052686) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 64328208785445) (lf 5903624713299868942348) (lf 64328208785445) (lf 64328208785445)) (node (lf 3408153) (lf 792721498568949792) (lf 3408153) (lf 3408153)))) (node (node (node (lf 7379454317793767399558) (lf 3342675) (lf 107763951239216) (lf 7379454317793767399558)) (node (lf 15503532199) (lf 9297969746852769595420) (lf 15503532199) (lf 15503532199)) (node (lf 117111747322053) (lf 12013928496) (lf 117111747322053) (lf 117111747322053)) (node (lf 139654017433774) (lf 8191048001141289992206) (lf 139654017433774) (lf 139654017433774))) (node (node (lf 117110136316053) (lf 126456924258315) (lf 8781695123058330501190) (lf 117110136316053)) (node (lf 26941189365801) (lf 9298194933431208296488) (lf 26941189365801) (lf 26941189365801)) (node (lf 14430150867) (lf 7231754255613330292744) (lf 14430150867) (lf 14430150867)) (node (lf 113643749955258445950943288) (lf 6936669407425293664276) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 18143888236557) (lf 109964250480692) (lf 18143888236557) (lf 18143888236557)) (node (lf 8120705081) (lf 1112473779482869768) (lf 8120705081) (lf 8120705081)) (node (lf 69825364418591) (lf 1071931485487136776) (lf 69825364418591) (lf 69825364418591)) (node (lf 8658034753) (lf 87971265249306) (lf 8658034753) (lf 8658034753))) (node (node (lf 7010483411371519295630) (lf 139647641436204) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 1135012671898681500) (lf 1044916484390150164) (lf 1135012671898681500) (lf 1135012671898681500)) (node (lf 108203214782563847118798918) (lf 8191075021639542636556) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3277089) (lf 7231970441589584003104) (lf 3277089) (lf 3277089)))))) (node (node (node (node (node (lf 548871) (lf 3227941) (lf 882793493264105504) (lf 548871)) (node (lf 1318945) (lf 1135009370343440442) (lf 1318945) (lf 1318945)) (node (lf 4228341807) (lf 84670381588506) (lf 4228341807) (lf 4228341807)) (node (lf 131407277777095) (lf 882782497342259212) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 1155085) (lf 3490135) (lf 108863462883376) (lf 1155085)) (node (lf 8486285992611741450374) (lf 9150422815860589019164) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 8412670170696942895236) (lf 1044931878560006192) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 8657952849) (lf 6493974567954688507918) (lf 8657952849) (lf 8657952849))) (node (node (lf 7822230218758660702340) (lf 107214061830190) (lf 17180917840) (lf 7822230218758660702340)) (node (lf 3288703017) (lf 864790088797028396) (lf 3288703017) (lf 3288703017)) (node (lf 8043744303020015894674) (lf 8781280757807751200776) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 1153058410315284712) (lf 8559982885914686996500) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 1946378261) (lf 109964250529850) (lf 1946378261) (lf 1946378261)) (node (lf 12416622761) (lf 1112485874110955528) (lf 12416622761) (lf 12416622761)) (node (lf 123710025195679) (lf 96766150443016) (lf 123710025195679) (lf 123710025195679)) (node (lf 141304358772929) (lf 846761396367818778) (lf 141304358772929) (lf 141304358772929)))) (node (node (node (lf 10000343173) (lf 3391797) (lf 122056528871456) (lf 10000343173)) (node (lf 88521357598865) (lf 1144050654458658936) (lf 88521357598865) (lf 88521357598865)) (node (lf 17114325151) (lf 792721498770374688) (lf 17114325151) (lf 17114325151)) (node (lf 66527500754985) (lf 7305793435686459179020) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 113811198713999) (lf 3457381) (lf 107764756545596) (lf 113811198713999)) (node (lf 128104447402121) (lf 9150611967044938924060) (lf 128104447402121) (lf 128104447402121)) (node (lf 127556839325892) (lf 1112516664463523908) (lf 127556839325892) (lf 127556839325892)) (node (lf 2023669) (lf 1044913185855143950) (lf 2023669) (lf 2023669))) (node (node (lf 13745439023113) (lf 878307490654584856) (lf 13745439023113) (lf 13745439023113)) (node (lf 483379) (lf 1144030862041055276) (lf 483379) (lf 483379)) (node (lf 52232641372183) (lf 5682263782215928414216) (lf 52232641372183) (lf 52232641372183)) (node (lf 8389615677) (lf 81369229459476) (lf 8389615677) (lf 8389615677))) (node (node (lf 103914654638235) (lf 138551888470140) (lf 103914654638235) (lf 103914654638235)) (node (lf 12819341499) (lf 792710508217499660) (lf 12819341499) (lf 12819341499)) (node (lf 1843297) (lf 108860778528776) (lf 1843297) (lf 1843297)) (node (lf 3383707) (lf 7231970438291049119770) (lf 3383707) (lf 3383707)))) (node (node (node (lf 11208302727) (lf 3211583) (lf 882808885621522468) (lf 11208302727)) (node (lf 8265006124671490523280) (lf 900812294920142876) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 141300197744801) (lf 1071944679626792992) (lf 141300197744801) (lf 141300197744801)) (node (lf 1049465172316979368) (lf 127552744914956) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 720655664502898824) (lf 3482023) (lf 9445624786226239815748) (lf 720655664502898824)) (node (lf 33538393350181) (lf 9298194927933650157598) (lf 33538393350181) (lf 33538393350181)) (node (lf 119860593524930) (lf 127555362160720) (lf 119860593524930) (lf 119860593524930)) (node (lf 8121131093) (lf 107761669537806) (lf 8121131093) (lf 8121131093))) (node (node (lf 101715631349897) (lf 1026927927893983260) (lf 101715631349897) (lf 101715631349897)) (node (lf 1098981675319574676) (lf 9298113878533520130106) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 745499) (lf 6936669400828223897608) (lf 745499) (lf 745499)) (node (lf 141304358985951) (lf 107762072190996) (lf 141304358985951) (lf 141304358985951))) (node (node (lf 18144022421519) (lf 1144050657881211000) (lf 18144022421519) (lf 18144022421519)) (node (lf 33539064438813) (lf 98415820439566) (lf 33539064438813) (lf 33539064438813)) (node (lf 17181712544) (lf 8781695088973470040072) (lf 17181712544) (lf 17181712544)) (node (lf 3326223) (lf 1044919782925271066) (lf 3326223) (lf 3326223)))) (node (node (node (lf 92919001325703) (lf 3342663) (lf 127550328799268) (lf 92919001325703)) (node (lf 10773348927599102173218) (lf 1134992876326191132) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 565315) (lf 140749501890596) (lf 565315) (lf 565315)) (node (lf 7449927727) (lf 8559955861018387841038) (lf 7449927727) (lf 7449927727))) (node (node (lf 46730922074131) (lf 3375485) (lf 999907975236288582) (lf 46730922074131)) (node (lf 131403519221927) (lf 9150449844055423057960) (lf 131403519221927) (lf 131403519221927)) (node (lf 16040714439) (lf 1112519964743286878) (lf 16040714439) (lf 16040714439)) (node (lf 16443416757) (lf 130851414065166) (lf 16443416757) (lf 16443416757))) (node (node (lf 120407194837147) (lf 107215269134380) (lf 120407194837147) (lf 120407194837147)) (node (lf 1564839) (lf 9298276022413756923988) (lf 1564839) (lf 1564839)) (node (lf 1567320846489043028) (lf 8191075019440519381000) (lf 1567320846489043028) (lf 1567320846489043028)) (node (lf 70927023808609) (lf 130851816718356) (lf 70927023808609) (lf 70927023808609))) (node (node (lf 88521357582479) (lf 92368640770088) (lf 88521357582479) (lf 88521357582479)) (node (lf 103916399665309) (lf 720657312225951764) (lf 103916399665309) (lf 103916399665309)) (node (lf 15369789637) (lf 6936669403027247153164) (lf 15369789637) (lf 15369789637)) (node (lf 3195163) (lf 999887084515000352) (lf 3195163) (lf 3195163))))) (node (node (node (node (lf 1106053) (lf 3375401) (lf 8781532972581023940640) (lf 1106053)) (node (lf 35736342749209) (lf 1008922874427998292) (lf 35736342749209) (lf 35736342749209)) (node (lf 8523341871) (lf 1112485875318915098) (lf 8523341871) (lf 8523341871)) (node (lf 131407143297191) (lf 1152998479011020812) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 86321394720901) (lf 3244381) (lf 11811815472) (lf 86321394720901)) (node (lf 57727112241161) (lf 954873082634993692) (lf 57727112241161) (lf 57727112241161)) (node (lf 12027664488512300269574) (lf 103359462211635) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 8657903665) (lf 87970459942926) (lf 8657903665) (lf 8657903665))) (node (node (lf 2080579607) (lf 13423370384) (lf 1153052355081388112) (lf 2080579607)) (node (lf 106114751783081) (lf 1135006070465789996) (lf 106114751783081) (lf 106114751783081)) (node (lf 7852433477) (lf 5903597689503081414664) (lf 7852433477) (lf 7852433477)) (node (lf 2056315) (lf 6936696429023057936404) (lf 2056315) (lf 2056315))) (node (node (lf 18143888187405) (lf 954870336271843392) (lf 18143888187405) (lf 18143888187405)) (node (lf 12953526425) (lf 74772159815688) (lf 12953526425) (lf 12953526425)) (node (lf 140202833862815) (lf 7231970428395444469768) (lf 140202833862815) (lf 140202833862815)) (node (lf 1157564759124410592) (lf 10335059994) (lf 1157564759124410592) (lf 1157564759124410592)))) (node (node (node (lf 13221666949) (lf 3408183) (lf 8560289137286418513952) (lf 13221666949)) (node (lf 88521223381137) (lf 8264898033328603856920) (lf 88521223381137) (lf 88521223381137)) (node (lf 35738221944865) (lf 882793492458659872) (lf 35738221944865) (lf 35738221944865)) (node (lf 8121032745) (lf 8781532961585907662860) (lf 8121032745) (lf 8121032745))) (node (node (lf 927837191354318991) (lf 3457383) (lf 8560181066288524214332) (lf 927837191354318991)) (node (lf 128105521160329) (lf 9372062967922403770396) (lf 128105521160329) (lf 128105521160329)) (node (lf 127556839309448) (lf 108863664291910) (lf 127556839309448) (lf 127556839309448)) (node (lf 2056439) (lf 7305703364793423233038) (lf 2056439) (lf 2056439))) (node (node (lf 31337759285257) (lf 1035935126880305176) (lf 31337759285257) (lf 31337759285257)) (node (lf 1532083) (lf 1144037459110920236) (lf 1532083) (lf 1532083)) (node (lf 122609976631447) (lf 6936642379230459625480) (lf 122609976631447) (lf 122609976631447)) (node (lf 141304224768189) (lf 1153002877057531924) (lf 141304224768189) (lf 141304224768189))) (node (node (lf 88521223348365) (lf 1008923977362178134) (lf 88521223348365) (lf 88521223348365)) (node (lf 138001394393243) (lf 98415686582284) (lf 138001394393243) (lf 138001394393243)) (node (lf 70925010329681) (lf 9127460872) (lf 70925010329681) (lf 70925010329681)) (node (lf 3260681) (lf 882790194729222170) (lf 3260681) (lf 3260681)))) (node (node (node (lf 13355835527) (lf 3440961) (lf 107757508788260) (lf 13355835527)) (node (lf 1368227) (lf 8486258964412544385052) (lf 1368227) (lf 1368227)) (node (lf 141300197728433) (lf 103362079457316) (lf 141300197728433) (lf 141300197728433)) (node (lf 8255299691) (lf 9445777877827245113356) (lf 8255299691) (lf 8255299691))) (node (node (lf 792721505079361672) (lf 3473779) (lf 1071964470836330564) (lf 792721505079361672)) (node (lf 1351112876781576228) (lf 109962437427240) (lf 1351112876781576228) (lf 1351112876781576228)) (node (lf 1695823) (lf 140746078945331) (lf 1695823) (lf 1695823)) (node (lf 7852564565) (lf 9445615749340171108366) (lf 7852564565) (lf 7852564565))) (node (node (lf 828750302635278472) (lf 107212987269150) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 319511) (lf 954873085050912832) (lf 319511) (lf 319511)) (node (lf 16846151899) (lf 84671522357256) (lf 16846151899) (lf 16846151899)) (node (lf 140204578824415) (lf 891794095449096212) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 17044242358287) (lf 85771571003420) (lf 17044242358287) (lf 17044242358287)) (node (lf 68723839311925) (lf 1112492471583473678) (lf 68723839311925) (lf 68723839311925)) (node (lf 15504023779) (lf 639588118269378572) (lf 15504023779) (lf 15504023779)) (node (lf 3178773) (lf 127553684439066) (lf 3178773) (lf 3178773)))) (node (node (node (lf 110511187435657) (lf 3178833) (lf 15570108452) (lf 110511187435657)) (node (lf 2751782947) (lf 8264925057125391384604) (lf 2751782947) (lf 2751782947)) (node (lf 1630403) (lf 891809487940640816) (lf 1630403) (lf 1630403)) (node (lf 69826438324271) (lf 693632410356760590) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 46732801187861) (lf 3473789) (lf 122059079008326) (lf 46732801187861)) (node (lf 11745419407) (lf 8486457129393218813992) (lf 11745419407) (lf 11745419407)) (node (lf 16040714383) (lf 1153049056546455603) (lf 16040714383) (lf 16040714383)) (node (lf 974935) (lf 9445732842930482954254) (lf 974935) (lf 974935))) (node (node (lf 837756402579759250) (lf 136352529055788) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 2023575) (lf 9372063005305799114848) (lf 2023575) (lf 2023575)) (node (lf 1567320846488993820) (lf 792708304429416456) (lf 1567320846488993820) (lf 1567320846488993820)) (node (lf 8658067577) (lf 9445732846229017837588) (lf 8658067577) (lf 8658067577))) (node (node (lf 122608365609119) (lf 109962438246440) (lf 122608365609119) (lf 122608365609119)) (node (lf 139101174472885) (lf 846758097833058324) (lf 139101174472885) (lf 139101174472885)) (node (lf 1099005867797004484) (lf 720652908609404940) (lf 1099005867797004484) (lf 1099005867797004484)) (node (lf 3408159) (lf 7231916398394055458848) (lf 3408159) (lf 3408159))))) (node (node (node (node (lf 1204359) (lf 3440941) (lf 8191246169420499304480) (lf 1204359)) (node (lf 53330676293657) (lf 1008923973939626070) (lf 53330676293657) (lf 53330676293657)) (node (lf 12953575599) (lf 135800021450778) (lf 12953575599) (lf 12953575599)) (node (lf 9076870068535266164902) (lf 96766418878476) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 112160656195725) (lf 3162463) (lf 122057602613296) (lf 112160656195725)) (node (lf 31338833158153) (lf 9298113862040845713436) (lf 31338833158153) (lf 31338833158153)) (node (lf 7896134315035445444742) (lf 1071960072789655603) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1657395038999347248) (lf 9445453619753585475598) (lf 1657395038999347248) (lf 1657395038999347248))) (node (node (lf 10671562903) (lf 125357412974692) (lf 130857453863016) (lf 10671562903)) (node (lf 864788446912512144) (lf 109964048203820) (lf 864788446912512144) (lf 864788446912512144)) (node (lf 134154714497220) (lf 7231763262812585050120) (lf 134154714497220) (lf 134154714497220)) (node (lf 8523833403) (lf 87970862596116) (lf 8523833403) (lf 8523833403))) (node (node (lf 2214830093) (lf 1116999922857476160) (lf 2214830093) (lf 2214830093)) (node (lf 16711622809) (lf 12013600776) (lf 16711622809) (lf 16711622809)) (node (lf 140202699579551) (lf 7305793433487435923464) (lf 140202699579551) (lf 140202699579551)) (node (lf 1157563659344150720) (lf 1153006175592415258) (lf 1157563659344150720) (lf 1157563659344150720)))) (node (node (node (lf 2617319431) (lf 3359035) (lf 9445777888822361391136) (lf 2617319431)) (node (lf 123705863905425) (lf 7895918118056491204636) (lf 123705863905425) (lf 123705863905425)) (node (lf 96718788228421268288241712) (lf 87966299349024) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 136904835915977) (lf 8560181039900245147660) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 97316511015053) (lf 3309929) (lf 130854501072956) (lf 97316511015053)) (node (lf 1044936279962468488) (lf 963857187447603230) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 876635) (lf 1071965570347876403) (lf 876635) (lf 876635)) (node (lf 2056419) (lf 8560081961807954444302) (lf 2056419) (lf 2056419))) (node (node (lf 10330428896601853558792) (lf 878297595318222876) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 33538661720085) (lf 9371954891426951331886) (lf 33538661720085) (lf 33538661720085)) (node (lf 1108007568553951382) (lf 81372987424776) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 17249050813) (lf 96766955749396) (lf 17249050813) (lf 17249050813))) (node (node (lf 720662262378037388) (lf 1117015865977405536) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 1548349) (lf 16577036300) (lf 1548349) (lf 1548349)) (node (lf 6510223393) (lf 1152996279988125704) (lf 6510223393) (lf 6510223393)) (node (lf 3244301) (lf 9445615755937240875034) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1122313) (lf 3195205) (lf 1153029265336860708) (lf 1122313)) (node (lf 29140078338083) (lf 810733698323677212) (lf 29140078338083) (lf 29140078338083)) (node (lf 141300197695649) (lf 16576544804) (lf 141300197695649) (lf 141300197695649)) (node (lf 1867980) (lf 666610812592488462) (lf 1867980) (lf 1867980))) (node (node (lf 1812127763) (lf 3408249) (lf 130855037943876) (lf 1812127763)) (node (lf 61026049777679) (lf 8264925063722461151272) (lf 61026049777679) (lf 61026049777679)) (node (lf 5436465167) (lf 15570108467) (lf 5436465167) (lf 5436465167)) (node (lf 16712114405) (lf 9445624756539425865742) (lf 16712114405) (lf 16712114405))) (node (node (lf 32437673631771) (lf 1144021518340046878) (lf 32437673631771) (lf 32437673631771)) (node (lf 1515699) (lf 9371954901322555981888) (lf 1515699) (lf 1515699)) (node (lf 1126021967331868826) (lf 9445426594857286320136) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 9445881521099733975230) (lf 9445624759837960749076) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 52231030431759) (lf 1008892088102420508) (lf 52231030431759) (lf 52231030431759)) (node (lf 68723570810925) (lf 9529876494) (lf 68723570810925) (lf 68723570810925)) (node (lf 1876069) (lf 8781289767206029213708) (lf 1876069) (lf 1876069)) (node (lf 3293461) (lf 8781650062872800903194) (lf 3293461) (lf 3293461)))) (node (node (node (lf 7379382255801213173892) (lf 3293521) (lf 103365904662576) (lf 7379382255801213173892)) (node (lf 11342766243) (lf 7084360458003596869660) (lf 11342766243) (lf 11342766243)) (node (lf 1459221260487139394) (lf 96765009854512) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 139654017630414) (lf 7305604285601620901902) (lf 139654017630414) (lf 139654017630414))) (node (node (lf 10182981059645553180693) (lf 3408255) (lf 8560289158177139441734) (lf 10182981059645553180693)) (node (lf 131404458745999) (lf 9150593959243499175976) (lf 131404458745999) (lf 131404458745999)) (node (lf 6107619411) (lf 5682227753418909384712) (lf 6107619411) (lf 6107619411)) (node (lf 2023639) (lf 5903651739295679725588) (lf 2023639) (lf 2023639))) (node (node (lf 981886983952621714) (lf 1144021519413788718) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 8120639541) (lf 135800423866400) (lf 8120639541) (lf 8120639541)) (node (lf 53332690001951) (lf 74772159692808) (lf 53332690001951) (lf 53332690001951)) (node (lf 8658067521) (lf 6936696432321592819738) (lf 8658067521) (lf 8658067521))) (node (node (lf 122608365592731) (lf 13422952492) (lf 122608365592731) (lf 122608365592731)) (node (lf 1135012671898730676) (lf 135799618797588) (lf 1135012671898730676) (lf 1135012671898730676)) (node (lf 57731273252903) (lf 7305631306099873546252) (lf 57731273252903) (lf 57731273252903)) (node (lf 3178785) (lf 8191147090228696973344) (lf 3178785) (lf 3178785))))) (node (node (node (node (lf 1597587) (lf 3506479) (lf 999887084515360800) (lf 1597587)) (node (lf 10625756967207516209176) (lf 1135030261064368224) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 12819325087) (lf 1071941381091909658) (lf 12819325087) (lf 12819325087)) (node (lf 66527500755045) (lf 7231970430594467725324) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 9961593097067773902854) (lf 3342687) (lf 8560289146082511536176) (lf 9961593097067773902854)) (node (lf 89464347826477860678582308) (lf 8486511165991677591580) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 128106595147973) (lf 13154803780) (lf 128106595147973) (lf 128106595147973)) (node (lf 974947) (lf 891790796242845710) (lf 974947) (lf 974947))) (node (node (lf 10671546503) (lf 139651064135806) (lf 9445804944504986124382) (lf 10671546503)) (node (lf 864788446912512144) (lf 123158724870188) (lf 864788446912512144) (lf 864788446912512144)) (node (lf 1098995421161226388) (lf 8190993954647226564616) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 17114816731) (lf 9445453623052120358932) (lf 17114816731) (lf 17114816731))) (node (node (lf 4093878293) (lf 123158725681248) (lf 4093878293) (lf 4093878293)) (node (lf 11585104751533025091634) (lf 1071931485487259656) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 9371954918371161194654) (lf 8560172030501967134728) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 3318163) (lf 96767358402586) (lf 3318163) (lf 3318163)))) (node (node (node (lf 4764852231) (lf 3195197) (lf 96762392346660) (lf 4764852231)) (node (lf 8264866511433774596240) (lf 6420223628153316507676) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 106115691421857) (lf 10737836064) (lf 106115691421857) (lf 106115691421857)) (node (lf 136904835899561) (lf 1044912086343876620) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 88520417976457) (lf 3375473) (lf 108864805060676) (lf 88520417976457)) (node (lf 1425570) (lf 8265006123018195828766) (lf 1425570) (lf 1425570)) (node (lf 1794253) (lf 974928) (lf 1794253) (lf 1794253)) (node (lf 1859763) (lf 8560136005003482988558) (lf 1859763) (lf 1859763))) (node (node (lf 88520954929289) (lf 109964250284060) (lf 88520954929289) (lf 88520954929289)) (node (lf 846777897163571348) (lf 954873084245606452) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 1794139) (lf 9445399573259522048008) (lf 1794139) (lf 1794139)) (node (lf 70927023726687) (lf 7305757411287486660628) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 846764701413179532) (lf 1117018065000661092) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 68723839311931) (lf 1112473779885522958) (lf 68723839311931) (lf 68723839311931)) (node (lf 17181712606) (lf 140746616209416) (lf 17181712606) (lf 17181712606)) (node (lf 3162383) (lf 8560181047596826542106) (lf 3162383) (lf 3162383)))) (node (node (node (lf 145138219294726) (lf 3342661) (lf 1071965570347876388) (lf 145138219294726)) (node (lf 55528894308389) (lf 954848888547016732) (lf 55528894308389) (lf 55528894308389)) (node (lf 9445602264933595545760) (lf 135804584968228) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 7449960551) (lf 7305577264003856629774) (lf 7449960551) (lf 7449960551))) (node (node (lf 10403094675) (lf 3506553) (lf 8781695121958818873412) (lf 10403094675)) (node (lf 12819243183) (lf 7822257249148155150376) (lf 12819243183) (lf 12819243183)) (node (lf 7449862223) (lf 15972884590) (lf 7449862223) (lf 7449862223)) (node (lf 16980549845) (lf 1071934784022380558) (lf 16980549845) (lf 16980549845))) (node (node (lf 85232590957989897477251082) (lf 1116999921246863400) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 2023609) (lf 1035951073020133472) (lf 2023609) (lf 2023609)) (node (lf 8389402709) (lf 7231844327605877866504) (lf 8389402709) (lf 8389402709)) (node (lf 70927023841401) (lf 1071938082557263892) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 88521357615255) (lf 1008893187614048286) (lf 88521357615255) (lf 88521357615255)) (node (lf 95509714830349899516968988) (lf 1112516660839645198) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 13134604255219359170628) (lf 6936642381429482881036) (lf 13134604255219359170628) (lf 13134604255219359170628)) (node (lf 3473689) (lf 846764694902702112) (lf 3473689) (lf 3473689)))) (node (node (node (lf 7379454317793767399556) (lf 3359063) (lf 8191237171017337569328) (lf 7379454317793767399556)) (node (lf 11745419427) (lf 9371756723147742019612) (lf 11745419427) (lf 11745419427)) (node (lf 125908377215173) (lf 11812134960) (lf 125908377215173) (lf 125908377215173)) (node (lf 1144045712428351662) (lf 8559982882616152113166) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 117110136348821) (lf 107212585435160) (lf 9445777909713082318918) (lf 117110136348821)) (node (lf 3288719405) (lf 9298275998224501112872) (lf 3288719405) (lf 3288719405)) (node (lf 14698586323) (lf 630578719991365640) (lf 14698586323) (lf 14698586323)) (node (lf 13872528070710259515448) (lf 7231817312605183361044) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 33537319477275) (lf 954870335466537012) (lf 33537319477275) (lf 33537319477275)) (node (lf 3825541145) (lf 720650710592782344) (lf 3825541145) (lf 3825541145)) (node (lf 105785658228184424664186958) (lf 1152996279987765256) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 8657838145) (lf 8560009910810986151962) (lf 8657838145) (lf 8657838145))) (node (node (lf 8191075032088930599054) (lf 1008901983707070510) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 4362592315) (lf 1112519959777230868) (lf 4362592315) (lf 4362592315)) (node (lf 108203214782563847118798886) (lf 8560009903114404757516) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3326241) (lf 103364830920736) (lf 3326241) (lf 3326241)))))) (node (node (node (node (node (lf 286739) (lf 3260709) (lf 107762877497376) (lf 286739)) (node (lf 18144022470681) (lf 1008911879311720512) (lf 18144022470681) (lf 18144022470681)) (node (lf 4228341791) (lf 135800021090330) (lf 4228341791) (lf 4228341791)) (node (lf 131407277777063) (lf 76971182948364) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 147336437276682) (lf 3539287) (lf 8191246178216592326704) (lf 147336437276682)) (node (lf 1384489) (lf 9297996768450533867548) (lf 1384489) (lf 1384489)) (node (lf 8412670172895966150788) (lf 1112519961656279088) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 8657952817) (lf 6936696425724523053070) (lf 8657952817) (lf 8657952817))) (node (node (lf 7822230220957683957892) (lf 107214464483380) (lf 1044957166320730192) (lf 7822230220957683957892)) (node (lf 4362477613) (lf 954862082686615596) (lf 4362477613) (lf 4362477613)) (node (lf 1744981) (lf 9445363544462503018504) (lf 1744981) (lf 1744981)) (node (lf 9445854497302812360888) (lf 8781343814799604269076) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 33537051025421) (lf 1035935129162006586) (lf 33537051025421) (lf 33537051025421)) (node (lf 12416622745) (lf 846751500763291656) (lf 12416622745) (lf 12416622745)) (node (lf 140202833862871) (lf 8191147077034557440008) (lf 140202833862871) (lf 140202833862871)) (node (lf 141304224751841) (lf 882790193923653658) (lf 141304224751841) (lf 141304224751841)))) (node (node (node (lf 13221568645) (lf 3473717) (lf 127554087092256) (lf 13221568645)) (node (lf 106113677910169) (lf 6641530511643681980440) (lf 106113677910169) (lf 106113677910169)) (node (lf 1581121) (lf 1112485875721568288) (lf 1581121) (lf 1581121)) (node (lf 8121032805) (lf 882782498147827724) (lf 8121032805) (lf 8121032805))) (node (node (lf 783713206245908614) (lf 3359079) (lf 8560172059089269456956) (lf 783713206245908614)) (node (lf 101716705222793) (lf 9150620974244193681436) (lf 101716705222793) (lf 101716705222793)) (node (lf 110514207752328) (lf 1071964475467087940) (lf 110514207752328) (lf 110514207752328)) (node (lf 2056437) (lf 1071934784022020110) (lf 2056437) (lf 2056437))) (node (node (lf 18143619768329) (lf 109964250251288) (lf 18143619768329) (lf 18143619768329)) (node (lf 417827) (lf 1008923970718318636) (lf 417827) (lf 417827)) (node (lf 12618104422856248672278) (lf 5903624711100845686792) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 8658067517) (lf 9932406804) (lf 8658067517) (lf 8658067517))) (node (node (lf 86322065875085) (lf 139651400097918) (lf 86322065875085) (lf 86322065875085)) (node (lf 105016045559963) (lf 1112492471449255948) (lf 105016045559963) (lf 105016045559963)) (node (lf 6510338129) (lf 8191246156226359771144) (lf 6510338129) (lf 6510338129)) (node (lf 3178761) (lf 103364428267546) (lf 3178761) (lf 3178761)))) (node (node (node (lf 13355786375) (lf 3350935) (lf 891816085010481188) (lf 13355786375)) (node (lf 1335331) (lf 7822176177757792567324) (lf 1335331) (lf 1335331)) (node (lf 106115557171377) (lf 1071944680231256096) (lf 106115557171377) (lf 106115557171377)) (node (lf 1117020816129196200) (lf 130851279847436) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 792713258540826760) (lf 3359091) (lf 13153992772) (lf 792713258540826760)) (node (lf 26941055082509) (lf 9372080983420424912926) (lf 26941055082509) (lf 26941055082509)) (node (lf 1679557) (lf 135805256138832) (lf 1679557) (lf 1679557)) (node (lf 8121131061) (lf 8191237152325639897102) (lf 8121131061) (lf 8121131061))) (node (node (lf 720660063086346376) (lf 1035935127148740636) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 516153) (lf 9298194943326812946490) (lf 516153) (lf 516153)) (node (lf 8255168603) (lf 7231817306008113594376) (lf 8255168603) (lf 8255168603)) (node (lf 141304358887647) (lf 8560172037099036901396) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 52229017165847) (lf 702645114417414168) (lf 52229017165847) (lf 52229017165847)) (node (lf 68723570860077) (lf 135799215783950) (lf 68723570860077) (lf 68723570860077)) (node (lf 6913040483) (lf 9445777875628221857800) (lf 6913040483) (lf 6913040483)) (node (lf 3358995) (lf 1071941381092147226) (lf 3358995) (lf 3358995)))) (node (node (node (lf 92919001325701) (lf 3162443) (lf 130849266335780) (lf 92919001325701)) (node (lf 10773348927599370608674) (lf 1144000075715149852) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 581699) (lf 140746079264804) (lf 581699) (lf 581699)) (node (lf 8523735087) (lf 8781316789903305113614) (lf 8523735087) (lf 8523735087))) (node (node (lf 29139004497941) (lf 3391869) (lf 1044943972181082182) (lf 29139004497941)) (node (lf 105015240155279) (lf 9371810772940340330536) (lf 105015240155279) (lf 105015240155279)) (node (lf 13893165199) (lf 1153057309192093790) (lf 13893165199) (lf 13893165199)) (node (lf 991351) (lf 140747018862606) (lf 991351) (lf 991351))) (node (node (lf 120409073885339) (lf 13423370284) (lf 120409073885339) (lf 120409073885339)) (node (lf 1564823) (lf 9372062998708729348180) (lf 1564823) (lf 1564823)) (node (lf 1567305452923551772) (lf 8560009900915381501960) (lf 1567305452923551772) (lf 1567305452923551772)) (node (lf 70927023808577) (lf 140747421515796) (lf 70927023808577) (lf 70927023808577))) (node (node (lf 122606352326807) (lf 783718703803252776) (lf 122606352326807) (lf 122606352326807)) (node (lf 139100906021045) (lf 792714901700608020) (lf 139100906021045) (lf 139100906021045)) (node (lf 16443580645) (lf 693631313797922828) (lf 16443580645) (lf 16443580645)) (node (lf 3244315) (lf 1044923081459793952) (lf 3244315) (lf 3244315))))) (node (node (node (node (lf 1204357) (lf 3408169) (lf 9445615759235775758368) (lf 1204357)) (node (lf 53328528793625) (lf 1035944472192270420) (lf 53328528793625) (lf 53328528793625)) (node (lf 8523341855) (lf 846761396367941658) (lf 8523341855) (lf 8523341855)) (node (lf 9076870068535266394310) (lf 7231916387398939181068) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 85771571798148) (lf 3277149) (lf 999895880608383024) (lf 85771571798148)) (node (lf 31339370061861) (lf 1035937875927810076) (lf 31339370061861) (lf 31339370061861)) (node (lf 12027736546106338197510) (lf 12616958003) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 7047094321) (lf 8191075022739054264334) (lf 7047094321) (lf 7047094321))) (node (node (lf 5838675991) (lf 116561319952468) (lf 127558247841886) (lf 5838675991)) (node (lf 97318524493969) (lf 864793387331960876) (lf 97318524493969) (lf 97318524493969)) (node (lf 5704818709) (lf 639585916293333000) (lf 5704818709) (lf 5704818709)) (node (lf 8523849851) (lf 7231844334202947633172) (lf 8523849851) (lf 8523849851))) (node (node (lf 33537319477269) (lf 963877535526600768) (lf 33537319477269) (lf 33537319477269)) (node (lf 16711688377) (lf 98415418146824) (lf 16711688377) (lf 16711688377)) (node (lf 140202699612375) (lf 103363220307976) (lf 140202699612375) (lf 140202699612375)) (node (lf 1157564759124410560) (lf 999883785980117018) (lf 1157564759124410560) (lf 1157564759124410560)))) (node (node (node (lf 1105927) (lf 3424567) (lf 8781650066171335786528) (lf 1105927)) (node (lf 106113677893777) (lf 1008889885857513496) (lf 106113677893777) (lf 106113677893777)) (node (lf 70922862567473) (lf 882793495881351200) (lf 70922862567473) (lf 70922862567473)) (node (lf 13282196222757368004648) (lf 891789697402585100) (lf 13282196222757368004648) (lf 13282196222757368004648))) (node (node (lf 927837191354310790) (lf 3506535) (lf 12617121852) (lf 927837191354310790)) (node (lf 828759099802173576) (lf 9372080982320913285148) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 745551) (lf 13288529990) (lf 745551) (lf 745551)) (node (lf 2023651) (lf 792711605111881742) (lf 2023651) (lf 2023651))) (node (node (lf 31338296188937) (lf 878288799225069596) (lf 31338296188937) (lf 31338296188937)) (node (lf 1466531) (lf 1144052852273938476) (lf 1466531) (lf 1466531)) (node (lf 118211661586583) (lf 7231790284410349322248) (lf 118211661586583) (lf 118211661586583)) (node (lf 16980598973) (lf 7231916391796985692180) (lf 16980598973) (lf 16980598973))) (node (node (lf 103914654638229) (lf 1035945575126450262) (lf 103914654638229) (lf 103914654638229)) (node (lf 12819325083) (lf 135799081926668) (lf 12819325083) (lf 12819325083)) (node (lf 53332689952801) (lf 999873890375827464) (lf 53332689952801) (lf 53332689952801)) (node (lf 3326217) (lf 107762474844186) (lf 3326217) (lf 3326217)))) (node (node (node (lf 13355901063) (lf 3522881) (lf 13153894436) (lf 13355901063)) (node (lf 1859747) (lf 9150341751067296202780) (lf 1859747) (lf 1859747)) (node (lf 141300197728417) (lf 135802839924772) (lf 141300197728417) (lf 141300197728417)) (node (lf 1630370142700265570) (lf 9445804899425009385484) (lf 1630370142700265570) (lf 1630370142700265570))) (node (node (lf 1204243) (lf 3539315) (lf 1153029265336959044) (lf 1204243)) (node (lf 1433647) (lf 954855485616783400) (lf 1433647) (lf 1433647)) (node (lf 5436465223) (lf 140749501890640) (lf 5436465223) (lf 5436465223)) (node (lf 7852564533) (lf 891790796914212878) (lf 7852564533) (lf 7852564533))) (node (node (lf 828750302635262088) (lf 109964250300446) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 974887) (lf 1008916280579457088) (lf 974887) (lf 974887)) (node (lf 14967070875) (lf 8191047997842755108872) (lf 14967070875) (lf 14967070875)) (node (lf 140203773386943) (lf 108861583835156) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 34636696870927) (lf 864776900026302492) (lf 34636696870927) (lf 34636696870927)) (node (lf 35738221912093) (lf 1112496869630050318) (lf 35738221912093) (lf 35738221912093)) (node (lf 15369789603) (lf 78074720927756) (lf 15369789603) (lf 15369789603)) (node (lf 3195157) (lf 130852219371546) (lf 3195157) (lf 3195157)))) (node (node (node (lf 110512261177481) (lf 3211601) (lf 15972810788) (lf 110512261177481)) (node (lf 3154452519) (lf 9150368772665060474908) (lf 3154452519) (lf 3154452519)) (node (lf 1728707) (lf 891809491229130800) (lf 1728707) (lf 1728707)) (node (lf 69826438291503) (lf 6493947546356924235790) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 10182836931263069331474) (lf 3539325) (lf 127556637229126) (lf 10182836931263069331474)) (node (lf 12819226767) (lf 9298113868637915480104) (lf 12819226767) (lf 12819226767)) (node (lf 6510223439) (lf 1153057310265835630) (lf 6510223439) (lf 6510223439)) (node (lf 2040055) (lf 8781695092272004923406) (lf 2040055) (lf 2040055))) (node (node (lf 981871590655615122) (lf 139651063988268) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 9076653869361316282518) (lf 9372081019704308629600) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 1826911) (lf 846751500763168776) (lf 1826911) (lf 1826911)) (node (lf 70926889590881) (lf 8781695095570539806740) (lf 70926889590881) (lf 70926889590881))) (node (node (lf 87421577519247) (lf 1008898685172187176) (lf 87421577519247) (lf 87421577519247)) (node (lf 139101174472861) (lf 882803943187972116) (lf 139101174472861) (lf 139101174472861)) (node (lf 1892455) (lf 6493974566855176880140) (lf 1892455) (lf 1892455)) (node (lf 3440927) (lf 7305703374689027883040) (lf 3440927) (lf 3440927))))) (node (node (node (node (lf 1335431) (lf 3359023) (lf 8560181050895361425440) (lf 1335431)) (node (lf 10625612834976808796184) (lf 1144031962760986710) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 12953575583) (lf 10335182874) (lf 12953575583) (lf 12953575583)) (node (lf 9076870067985174806694) (lf 8191147079233580695564) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 112160656171140) (lf 3211615) (lf 127555160834096) (lf 112160656171140)) (node (lf 57727112224777) (lf 8265105201110486532124) (lf 57727112224777) (lf 57727112224777)) (node (lf 8486430125394151096454) (lf 1112497972765573188) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1657385142991847472) (lf 792711602964299790) (lf 1657385142991847472) (lf 1657385142991847472))) (node (node (lf 14429659287) (lf 126456924602470) (lf 140753058660456) (lf 14429659287)) (node (lf 105564995961000) (lf 1008911876090232876) (lf 105564995961000) (lf 105564995961000)) (node (lf 117112082825364) (lf 7305550239107557474312) (lf 117112082825364) (lf 117112082825364)) (node (lf 17114833147) (lf 8191075026037589147668) (lf 17114833147) (lf 17114833147))) (node (node (lf 4093911069) (lf 1144021520621748288) (lf 4093911069) (lf 4093911069)) (node (lf 9150449853405299277976) (lf 999873890375589896) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 140202699514015) (lf 882780299124572168) (lf 140202699514015) (lf 140202699514015)) (node (lf 3162371) (lf 7231916395095520575514) (lf 3162371) (lf 3162371)))) (node (node (node (lf 4764803079) (lf 3391803) (lf 9445804910420125663264) (lf 4764803079)) (node (lf 123708011454617) (lf 8264852999531353325596) (lf 123708011454617) (lf 123708011454617)) (node (lf 96718788228421268288176160) (lf 98417028759584) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 136904835915945) (lf 9445624755439914237964) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 88520417992841) (lf 3342697) (lf 140750105870396) (lf 88520417992841)) (node (lf 1044936280432255112) (lf 1008893184392396830) (lf 1044936280432255112) (lf 1044936280432255112)) (node (lf 12175328519692063621130) (lf 1112519963132674118) (lf 12175328519692063621130) (lf 12175328519692063621130)) (node (lf 2056403) (lf 8781442890692871716878) (lf 2056403) (lf 2056403))) (node (node (lf 10330428900450345598984) (lf 878300893853155356) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 93091568025198314593337380) (lf 9298194936729743179822) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1108003719927611542) (lf 8191020976244990836744) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 16980549821) (lf 8191147083631627206676) (lf 16980549821) (lf 16980549821))) (node (node (lf 846764701413228692) (lf 1144037459110920203) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 35738222026805) (lf 1112516660705427468) (lf 35738222026805) (lf 35738222026805)) (node (lf 8657838113) (lf 122054918258696) (lf 8657838113) (lf 8657838113)) (node (lf 3260685) (lf 891797393983979546) (lf 3260685) (lf 3260685)))) (node (node (node (lf 22541666164743) (lf 3227973) (lf 108857020432420) (lf 22541666164743)) (node (lf 55528357404707) (lf 837755296490553372) (lf 55528357404707) (lf 55528357404707)) (node (lf 141300197630113) (lf 417828) (lf 141300197630113) (lf 141300197630113)) (node (lf 2064588) (lf 6493920524759159963662) (lf 2064588) (lf 2064588))) (node (node (lf 5570256915) (lf 3424633) (lf 140750642741316) (lf 5570256915)) (node (lf 11142328850567662002214) (lf 9297942731852075089960) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 6375989319) (lf 15570231400) (lf 6375989319) (lf 6375989319)) (node (lf 16712114389) (lf 9530114062) (lf 16712114389) (lf 16712114389))) (node (node (lf 50029725442067) (lf 109964250382376) (lf 50029725442067) (lf 50029725442067)) (node (lf 1564857) (lf 9372062987713613070400) (lf 1564857) (lf 1564857)) (node (lf 6510305365) (lf 720650709586149384) (lf 6510305365) (lf 6510305365)) (node (lf 9445881518900173848766) (lf 9932767252) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 86441664234464075638292494) (lf 1116978479159509020) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 95507501207548606221221916) (lf 12013649934) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 55531981545509) (lf 9445372553860781031436) (lf 55531981545509) (lf 55531981545509)) (node (lf 3326229) (lf 8781695098869074690074) (lf 3326229) (lf 3326229)))) (node (node (node (lf 7379454313395251101828) (lf 3342673) (lf 7305793455477668479024) (lf 7379454313395251101828)) (node (lf 11745435815) (lf 8412526031313100505116) (lf 11745435815) (lf 11745435815)) (node (lf 178126521409602) (lf 135801497845808) (lf 178126521409602) (lf 178126521409602)) (node (lf 139654017630382) (lf 693632413309550606) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 99516071190675) (lf 3506559) (lf 8781650087062056714310) (lf 99516071190675)) (node (lf 8781505959783715618958) (lf 9298167911833444024360) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 5839151123) (lf 5903588682303826657288) (lf 5839151123) (lf 5839151123)) (node (lf 2039929) (lf 693635708891643924) (lf 2039929) (lf 2039929))) (node (node (lf 1286173) (lf 878304193998700596) (lf 1286173) (lf 1286173)) (node (lf 4362543145) (lf 666607515064238088) (lf 4362543145) (lf 4362543145)) (node (lf 69825498701855) (lf 9127100424) (lf 69825498701855) (lf 69825498701855)) (node (lf 70926889394241) (lf 7231844337501482516506) (lf 70926889394241) (lf 70926889394241))) (node (node (lf 122606218043535) (lf 123154966773804) (lf 122606218043535) (lf 122606218043535)) (node (lf 9298023808194401697948) (lf 9932529684) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 61029808365639) (lf 720652911562194956) (lf 61029808365639) (lf 61029808365639)) (node (lf 3211553) (lf 8560081971703559094304) (lf 3211553) (lf 3211553))))) (node (node (node (node (lf 1597603) (lf 3211569) (lf 1044923081460154400) (lf 1597603)) (node (lf 88521357631641) (lf 1144037460319125600) (lf 88521357631641) (lf 88521357631641)) (node (lf 17114325179) (lf 1153006175592538138) (lf 17114325179) (lf 17114325179)) (node (lf 57731273498665) (lf 7305757406889440149516) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 9961593105863866925062) (lf 3514795) (lf 8781650074967428808752) (lf 9961593105863866925062)) (node (lf 89464347826477860678582280) (lf 9150593952646429409308) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 110514274869385) (lf 16577495108) (lf 110514274869385) (lf 110514274869385)) (node (lf 1007699) (lf 78070694576142) (lf 1007699) (lf 1007699))) (node (node (lf 14429708439) (lf 878287699444989976) (lf 9445804950002544263272) (lf 14429708439)) (node (lf 105564995911824) (lf 1035944469373550636) (lf 105564995911824) (lf 105564995911824)) (node (lf 134154714382484) (lf 8559928836122088685576) (lf 134154714382484) (lf 134154714382484)) (node (lf 17114816699) (lf 792714901499183124) (lf 17114816699) (lf 17114816699))) (node (node (lf 4093878285) (lf 125357748936804) (lf 4093878285) (lf 4093878285)) (node (lf 94905178124558541550665754) (lf 1112470481216372748) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 9371954918371161129118) (lf 8781532959386884407304) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3326211) (lf 8191147086930162090010) (lf 3326211) (lf 3326211)))) (node (node (node (lf 4764917767) (lf 3277117) (lf 11811553316) (lf 4764917767)) (node (lf 8265006124671624773784) (lf 6641584557038233780252) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 141300197744829) (lf 1044923081459916832) (lf 141300197744829) (lf 141300197744829)) (node (lf 128108474212521) (lf 1071933684510752780) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 97316510998665) (lf 3408241) (lf 8191246189211708604484) (lf 97316510998665)) (node (lf 1523886) (lf 1008916278297755678) (lf 1523886) (lf 1523886)) (node (lf 1695939) (lf 2023504) (lf 1695939) (lf 1695939)) (node (lf 9224480056518695862450) (lf 8781496933888400261134) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 88520954912905) (lf 954870333855924252) (lf 88520954912905) (lf 88520954912905)) (node (lf 1098981675520925874) (lf 954873084648259642) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 778331) (lf 5903651732698609958920) (lf 778331) (lf 778331)) (node (lf 115457138711704186634747966) (lf 103364025614356) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 1302559) (lf 1117019164512288870) (lf 1302559) (lf 1302559)) (node (lf 33539064504365) (lf 806232303759261710) (lf 33539064504365) (lf 33539064504365)) (node (lf 15101313184) (lf 8560289124092278980616) (lf 15101313184) (lf 15101313184)) (node (lf 3211535) (lf 9445624763136495632410) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1188972293469052934) (lf 3162439) (lf 1153030364848504868) (lf 1188972293469052934)) (node (lf 55528894341157) (lf 1008892084880769052) (lf 55528894341157) (lf 55528894341157)) (node (lf 9445602264933595480224) (lf 127550328561700) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 8523735147) (lf 666610815545278478) (lf 8523735147) (lf 8523735147))) (node (node (lf 14161191059) (lf 3539321) (lf 9445777908613570691140) (lf 14161191059)) (node (lf 11879702671) (lf 8264979106917989695528) (lf 11879702671) (lf 11879702671)) (node (lf 6375989263) (lf 16577839214) (lf 6375989263) (lf 6375989263)) (node (lf 16980549813) (lf 1152999578523009038) (lf 16980549813) (lf 16980549813))) (node (node (lf 85232590957988797898440714) (lf 1144021519011135528) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 1564851) (lf 1144052857240010876) (lf 1564851) (lf 1564851)) (node (lf 6510256157) (lf 7305631303900850290696) (lf 6510256157) (lf 6510256157)) (node (lf 8658083965) (lf 1153002877057892372) (lf 8658083965) (lf 8658083965))) (node (node (lf 88521357615247) (lf 1116979578671136798) (lf 88521357615247) (lf 88521357615247)) (node (lf 106115557187765) (lf 1112519959374577678) (lf 106115557187765) (lf 106115557187765)) (node (lf 13134604255219359170596) (lf 666609716033650700) (lf 13134604255219359170596) (lf 13134604255219359170596)) (node (lf 3490073) (lf 882793492458536992) (lf 3490073) (lf 3490073)))) (node (node (node (lf 106507) (lf 3408215) (lf 8560172052492199690288) (lf 106507)) (node (lf 15503515811) (lf 7084387479601361141788) (lf 15503515811) (lf 15503515811)) (node (lf 8412670172896167502018) (lf 16577331248) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 8657952873) (lf 8781343811501069385742) (lf 8657952873) (lf 8657952873))) (node (node (lf 6641530511650192507012) (lf 107212988088350) (lf 14898937936) (lf 6641530511650192507012)) (node (lf 3288719401) (lf 9372080988917983051816) (lf 3288719401) (lf 3288719401)) (node (lf 14295916691) (lf 76974940848136) (lf 14295916691) (lf 14295916691)) (node (lf 13872496543863466164280) (lf 7305604288900155785236) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 2214830107) (lf 1035935128759353396) (lf 2214830107) (lf 2214830107)) (node (lf 8120639529) (lf 74770213535752) (lf 8120639529) (lf 8120639529)) (node (lf 105784551419033653416149022) (lf 7231916385199915925512) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 141304359002361) (lf 8781370839695903424538) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 8191210140627843104918) (lf 1008905282241953844) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 4362592303) (lf 1153002877057654804) (lf 4362592303) (lf 4362592303)) (node (lf 108203214782563847118569510) (lf 8781370831999322030092) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (node (lf 3391779) (lf 8560136014899087638560) (lf 3391779) (lf 3391779)))))))
set_option maxRecDepth 524288 in
private def p37395 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xdba419c35310a220ca3f2c8e30fc93bee0c581971ef1222e77d888aa503192432385cd0c2d49fe2ea85ef094e19127bacf751be205fc6f24f75832a06247ba527d8f521ece47187b2a4f710cc85b5135865a44d2447c88f117621626f5c19f031637aa93cc71d0ea92bf657e8af70eca2bfa93bc2ef06dd49d60209273804a01ca3a4c74905ea19ea1d9c32d083a0eca937c19724dd49c61789132a4df067c0c58de2a4db0cb41d945378dea14da935c333020922ae46c88aaa4d313ec35f526785324562464c8c90d45499601481a701ba041a928c2f124a11fc644f87f0a4b7496c35f51f9822a47e2931d23510dd49860db8090a45b07cc916525f8f521f3e47187ce8f5723443d58060a4bb03cc3e8c8d10fa11f8e3f188e110a5220646c8880a4b711c426252598fc623843fa5257808202c4055525585e219ea3fec8470ff9494e216821aa4a30b0c00b80aea49f0e64161524da49643a426e90e4a497134c26890f6a4931534262524782460402922c399058105c62a78170a487093c161521b8b76486a920c7470cf548fe23886bea3ab068c8ea8090907b238c41e523d871a116291dc5a90ad1475625e816e896712cc25791d4a47304fc03a5237801e05ca41fc8bb107d1eee42387ba8ff722ec3fd523591c6222a919c041019948c602080b1015148be02080b7015148b606e922b8a9e05ba914c6f50de2168a913c6f50de2166235ec3610d7a1842912c6050cf1488e04387b10f66238447187e30f52056c000805ca44302ec90fc2eb015548260f59208a43b05ec8fd80d1239d1fa645d87e8a4371d1c2cf5219804e01e2399c72d0e661afa90bc047093e125a90ac02d02011116222845506dd484e25d921186620cbc010520f85220982906c5b52049482e302849d092d482617880aea40f0bc405548239136208a902c877112613c42578566a407003c900c4cb012d47fe236913706de125c24c827509c600842818534a3fb0ab40a18078a3f701fc0c68086a3f301dc03a8391029147de0f281e906dd47d613891208b43132404b459d8b4213042ce51f3823614d28cec6f1083e46723aac6f10ea947c638786e90ebe199c39f51ef80b61ef63de88e10f4d47b60c48dee90d721ac25b51eb90aa21ba8f4c08923cf13c48f2c7bb108e21da8f1c0890f6a01748d8c8d10f5523c68d888f0a2af1bbc8ab51e1872a455a1cfc32502aa0e7a8efc325073d47761ad835703f5476e47988f0a3b315240e8815aa3af08bc22f51d581a2056a8e9d1c9011147463df885591c621528e7c15b239b44fc3d851cb810e11dc8e4c7bb108e21728e3c36b03f5471643188d10f81470e44a88e110d947060758338906b23cc41a4d3f831234fa8dfc27b0c2546f62f086bea377080419c47078dde0e4c38351a181ce468419c4423884619e28dcc6e70d8a44e437f887da36221f28a5c29d06a6452c406517d83b20d4c8be87ee86730c8c19c47518de21c5c3a851b7830a3dda8dac8dd026946ce19583ed07061b7c1a051b191e6234a8d5d1ab053d20464628810a35f213446bc8d911ad46b636d8738826f04dc46ec7a111b90d161958344a357204446288da8403209446a41fd83fa0d9c10051a9830a378a8d3c2190f663bee47187f6909f062477d47a38f46213a8d2c41908c1468e44188ad918a22b28d0d1a10265231e3ec81328f4b1e9446386a2a34320943ed519f8b9a184a412c8e91049467638f875490571e944158352914f23cc453519b82660d4c8a587d88e0f1b4c38348c3918a230a8ccc1951de9465e35c836ea32b1b8c1a147df8312352a3d0c7a10fbd464e19686f10e3e1afa19fc32b067d0d0e1958342a3231c4c1cec3250739463e479887ca31b1c5c3a947d391761f4a19ec32b0679462e37a811709f614d2573c6ef0daa45da35bc6ef2315118e379827f0ba218420a7c6a70d6e14620a3c14f06b6051a22fc46306ae117a572cae715c61d94572518b87261b5c385518983c6461e06e816ea30b00ac04851838f0a10643aa5181835a45fe0148090916b114c221836e8f3b1e7445a485791a2215a898c02b22610b6616c8353103245f646c882e892f11b424b451f8056132404945178a2e1aac28f517b8d4e1adc28a481b918a206a8bcc11702990ade13d861485670acc1ac82b6a2ef0e4c385451b81f6146a8bac11f0b2a109429a86b70ea9207e3d988e3103d45ce05480ab00ee01d408f8421072244da8b8c2e10cf145be1c1845ca2db1edc8b5c8bb111d45a613f827d0cf1459e14b805ca2cb093c35f516390b6202644d8808a2c3152c35f43a7874e07840b6515f85a6027a8aec54f098944ee89d808980fe02228adc29122b300dc02e51578da61c2204fc081013d455614985d904c5454e16f80aaa2a30aac03b514f8a4e1a8c43f88e91191217e470885ea29b200c47187a8a29723cc4155149825208628a3c03d013d163621287170b1945163d8914391c21ef28a0c13d06dd44fe47087e2a27b1f9447187bea277098c3da880591a2201289cc4f30a4d1636378858d0f021d5289bc6f304f60dba89ac41f0e3e0eca899c4ed015d44c62648482a25f0e4408b8537224a052c271804700e2125a896c38d04660532895c2830c2d44a6332827305ad449e13d8610a24b045c29a512385520a8c1b751218b8e17f237cc6e70df1) (ReplayFast.packedGroup 6 0x13940618047098e009c24f92e9090201dc24a8145027a462c8ff874f05d219ea45cc0c3008e11b42638027093e4ba4945848100ee04fc2f285e90542184445c53298a1e11da98cd3190ca14c9e3918650a64b1e543c987170eb14c8e0558221015d4c8620f871f0eb146f62f391bca63f4c5423c487b8b9a1842417c5df10f620ba456c4b90ca90d4e4568352a63b02a4024836ea63720143da808aa6331c8c2b55317a4da4c4e38d865684ab4c4c23b825510b21f4c07952c189c24b0298ac5d50ca94c4e23280370f3e217423b531185320174987d2a908ed4c36067815ea61715140af53098a7e159a8a0c14522814c1e2988120a60b2174981c7bb010d4bee2ec92faa603176423c52ffa2b24bf612d8478a5f711e42f9885310be123a45cc8b909314be620d926ca2cb059c2a8855322ca0b0297bc4c70bd6196436e8486a57f115c2dd831b063e0b74471813d03ce4afa97ac86125e71ecc04352f18dba1ce2977c85f0f4d4bb626385e90ca94bae96d92e2a5d3127c0238074a5cf1d1c33a52e58e8e1662971c0d1030a056a970c72107654b7e8a1809ca5bb1fa43e1809ca5b71f8c27c52d990a615143ff515d89d2457296bc2cf013d4b5613480f30baa4b4e2838486a5a3011c01052cd81a2151404092cd059e027c3df87e500164934967c24724894b3615e82bf048e0e643cd87e702bd493e123924ea5974aa423c52c9870e0cfa963c8890acd4b16060851ea5874a54039518589924612960c03122bd4afe22b80c304854af6314805ca57706848c352b981860aac18e52b789820b7c05652b58a8a0572959c5110d7d23e641d88f8a563066c04552af805a121a897c1a1225d228e00882bc8a17153c45144f98a1e11d2069c50b0a46034c27c52ad8e8e1e4294dc13d11c549ce0138047093e01da92ac5070acd494689f854502be00243ff524d8a8a03440af524b8be6123a912c4412535487609f9272a437139491251cf8a92473a905c2db06dd47f6018809ca3eb04e40a0836ea3b3139424a51cb81760bac27680aca2e700c404f513989ce0134057512f81ba0402890c2d3228d23ce0e888a111d3000404e48e78c0a125a471c2a1054e0dba470c4e7009a02a246cc0310f6223468a1809e919f0e64466c4ed24a1232e0209172919301fc8e548c58106487245cc4fb225d1d262768748914b00948fe48a389d2486a450c08323b1227e37591f48a371b9428d47418dd644822ffc6eb0bfd17ee37585fa8bfb1bac2fe447788ca11da23ac46508e911e6232847887470c941d145278dda149a37ec6ed22711b9e37386fc8e031b9c38046fb8dce1bea37fc6e70dfd14a637685288dd31ba43a047438dd21d0a39fc6e90e7d1246233849087430c941d04161810605820acc08302b1057e041815e82bb020c0ae448b88ce122a247c467091d056e041815a81430204050433786460cda04dc08101350276040809c891b119c246408780fe021a045c07f0115225644a924c913713b492a4895899e492a428c4e5241520ee428883a8fe721443f947e190a21f82418c8d910611f2e46c87ca8f9323643e4484791b2228a3cfc8470f3d210e42388429017211c40547eb908e1faa3ebc8470fad1f1642387c4896f238c25b400b91c6002a401c8e31005221644f888490f72314452487991d22322125c8e904951e66474879890d323a4473486791d2228241bc8e9106d204e474881281b323cc06c481791e6205a420c89b10811e6e468879a90c72344431482d91c220b23ffc8e10ffd1e5e4708796908b238444a46a3919e1a8a418c8cb0d4520be46686a28c9f22e432744f990f613e2416c87909f112de43484b68fff219c25b4411908a10421a9c83106a51f2e41783528f8f20b41a9424b8ffe092a06cc7c701b11f263e580d88f331f2406c400b8f32002a3cfc79f00151e6e3cd800a8f2f1e5c005514789b602048a3528b804e120a8f0c6ef23c147c620691f0a37f1bcc8df51f38a0647ca8c6c6f12319467e379919ea3071bc48c151758de245d28bbc6ef22ed0ade37982b6893711b424d449388da124a3acc6f10eb11d4e37887528a0b11bc282470b8dde1c2a382c6ef0e09120623584808eaf1bc43ab40e186620382384c6ef0e110d0619583408c271bcc309512b8de644aa30bc6f30c2d183e379860ea24f1bcc89346118de6184230ac6f30c2912662368498892b11b424a45d388e2174a23fc46b08fd121e2358486890b11ac242448388d6120a892c6f5224914ce37a85328a771bd429d45358dea14d229cc6f50a711af6276928a8d671acc35e4ae78c7a2b9a898c46b22614aae05d88bb809a139c8a94899917622628e7c07f030203448e7808aa55321543d452a789ca1312952c2a7054207840ee836ea53b02ec09f9275054e0a848fb929d04754a8e171836ea54311ac2558482a53f0bac33c521f89da487a94ed1f701761104186836f0092029a948c13f25214a6e2289294a5331c6c160423d81021ea43df805b013a048c0df823ca52b010c94a52978bde191294ac04506dd4a469488100a297017402d837d22954a4e1a9882f11b2206416b5291802a01ca947c02301211ebe42387ae80fb0aac03dc07b001a01f2946c2e105794a2e02582f301554a2627e8554a50f07bc1b7524da49a135c26c9108a50b06e44e65283855a)) (q (ReplayFast.packedGroup 6 0x4b8e2a292e2a98f13b491754c5911e15aa918c4eb2461210e42188928fd71fac44954c388ee53064478566a97f132c8bf42fb806245cc04e805d00b6102c08682fb04de452aa5ec86d09e152ee0a1833b01fd4cb6061932ca97312f4a5bc3a902e652d600d82c0a967066c04354b1806e1232a57c189010d52b603a8077022a238aa55c0dd075205ca9fbc4cb27ed495e2769256a3071c5c2c39182a9530084908827d06dd1c6638c84c4a94f103439f54a58c3a1d0217ac2f503d202b2a51d4a3017202ec6b154a39fe602dc6c248e78942011c47354a18f261e443699176a93f1c548ef549d882649b2a4dc04d09ce02aaa4cc70f0e7d525e362813311ba1b9aa3ec6df0e3649b41ab833e8ecf1b143b3947d0dcd52560b183b2a927470c2be5491a8c6027a91dc7170ea9203e29f923a853b0a741668813101d52362788289021e5232a47c7230cad52362d3948b8b66522634a88c1110322ac44085fd0d42149aa43d1b1248d507601b853f2839520614e94810bbd521605d81eb0485520e1679146a903219c407547f8df651f68d78434a8f705dc2b452b38a264acaa3cc54f28ef069c8c35475a8e64794a2e5473832a021aa38d45b09e14b9627492e4a8df4b7c3d3518983424622a36c6ef0c8551ae22b831ea8d34b7c43654678b6a0704a32c4d528be13c2a31c7c510ed51860609180a8bf21b48a191fca8bb16d4278545b8f5e21daa2cc00b0f331e643e3544ba896123aa28c4cf28a1515e2829400a7a300dc9e8544f8f721ec4404885f091e188c30d8262a6f3133c9bc944ea8ab218c438536585d613b435e93650ca9513e01b87a910c2513aa29d2630ad9514601b80870f621ed442f91b1289f123c3119158a89b151425b51cb83d6472aa25c61f22b151269c786bea88f137c0e580a0a88b18241b75443a2c611e2a20c4e3092d50fe8a1941e8407153c101543da3a211e2a1dc6e3067d50e623c885b10ba20243d7826300060172a1bc5d5264d50d638d926ca867048c082514da29a098aa18c4cb012550be8b18262a84b02d4a12542d850e0c62a15d2a3285307dc0545427802a0412a12c2df0156005c15e54238b9a1afaa10c54d0a965002a0fc03d09b60272923c477248e016aa0ec5430a82123402d810f2839491e2839246a83b11dc23c848d091e14342e3914ea72f128c9cb541b8afe148424a541985a60282465c4e7008e125c4658494a2bf13848af54178a1e4ca44479308a82b0dd437d541390b221743e987af28235044078540b806e502aa08c00100b5503e06893d2a81b00c4a05d3a725524ca2a04c8690e51501e27d8518a80b072c2d593c2a807154c2a894018bca17ac35f53ff806e492c97793a6a7fb4c249dc87c5112512ce01893a70f521e9c3f29143096547e68fc8074a7f707048fe53f9805613249fbc0bf01254fd60a18100a7cf010405c92a311c64f9a9f9c5d522754fc60df9186a7df0ccc13053ed814e4fae0f781f111c64fa61b793e7828649d229cc11f0a714f6602093d8a5070a9494153e581724f92963c54527a616ac89f92c6a7cb0b7c99853e389ba1ffa951c0a9254602aa9f0c38706814df69be808aa7bf1f5c44942f385e60bd41b7527785da49da9eec1f703f20dba9edc52109154a8e21092a28a07140c29b53098b564c229ecc0b922a54f5e06f852b0a094f563da8086a7a7070c2a4815aa7a306349a193a6a79f118c24d53cd8092012c1b7524b89b2492a943c1f1250d4f2e41988870a4e1bf42a08566a79315140e0815b24b3496410c53c78a8a070496e815aa78b04bc4198886a54f11b495353c3a77208649e0c7fb0f854efe09d836ea77b01441b753b989be4ee2259c1c1096602729ddc0d101e14ee60e5809ca76f00f426d81c102f64ed604e9145010d4ece09489c6a763006c15e53af852e45629d6c38702994eae018805aa7534df404353a78252016a9d2c2bd058209dc20dc41b05ed239e27288e68b4300ac2d053a3804602f404853a1816627b29cfc4cb018202529ced1c909f14e6e16380888ba7093c2e953998db24d6a9cbc4c70bd24a2a9cad37b228d01f6061807ca7270b6c15e539189be0744050538f81fe1b9408051ff8e360eca45cd1ff11714e360f584eb245d4e2e05b84ed0d7a47dc9175389816e4e1e020920789da481a9c2c24d004148862769220a70713642f9848aa7030b1c2ec937f81124df68e48478a6f71efc9bcc7b301114dde07f810126eb1b9419f53738cae1314391853d0ad54dc63718344a6df093c2f6536d891e0b3c9b5c5ef0cf14da63918564a6cf11ac26384c4a5f7136497d5365a33e19e29b1c553076205ca9b0c4df22e54d7e143805ca6bb4b043de8058a673137c99c535b87121c229acd33f22b1042624791c5228d040e084800f02054d5e163829123c54d5616782bca6a70a5c9809351a55201729a7c1df015d4d362a886bea69702ec8e582eb0d7a07a40f291f72246114418e53498b8e09c42fe86cd115322a443385dea68f077c95d534584a611e29a1d27d010d4d06163915b267f49f4044533d8336143c464533b90aa46c497fd2ff01114ce60e8809ca66f132c01180bd01254cd62769230a667143c078533185560c62991c4ed05e24c8a997c7b301154ba601392e8843f02dc020821f03d20794996c8e300e54cae39886bea3ff) (q (ReplayFast.packedGroup 6 0x1b6619483270db1108e2118674ac171734b05560d86520c8c0cd80f2ac1718cc893558d81ba563292ec329064652cc287925cac134e74a595607864e0c8c133525d833649743da560588ca2322b01c49f2515483e1938323241d580601b805aa82f133caae529b8322505a1d3c1a5074d01160228075253601da022c04500864504471807aabff078c2a781a502dd57f61d282beabf714fca735239804a48e2afcd1c9256157de01384a322a1543eae7950f281d57d627184c4abe705bc26080a8abe30cdc2c055efa4fa018211ec031047957b626885a709e1573e26895ceabd700c49dc55e98a7e15a291fc46f247d579e36f92c8a81f05e4a0755e58f4a2392af1c1a701ba491aaf0d3270ad1504625784f08faf16d42878129032248143d787d72821577e0d3922ca77705e49dd55ddab521e9aa16c2cf2859576e233853f09ae1ffa950c02d254146262a79188abb3159c2689525a2d65492aebc0bb2a99506e26f941aabab009c24f8480a8bf1354a2f945caba7214c42e91430f5e027c17f805ca5c305ac970542fa85e11e2ae8d3290265573e2d784f0ab9b1354a2e55cb89be02729f1c53f27c5572602080b9243d571e163808aa787072c9e1433788121c541ce88f90e7d080619b82012829571606e816cab87131c2f6526f8eae467420c83f88d9f19cc26243398d9e0ce27bad26f1ee957062ba953ea7c31b9407d93e0ab7f09cc3328740ab7b1b0c315837f0df556ee1c08a56a8ff0ddc31686c70ef651faadcc6c10c5a1bea19bc6c7066d56de1c195b58dbe0cfaad9c789071e455aa9ec6c72a7956c68ed94988dd31c3c37455af83123a02ab9c1e703da4cb296fd2df010d54262a295092ae556b638a86e8ab57072c7e5534380624d0c02e53d5870a465236cc79b27a90e2636c8388ab4b56940ad438987121c2aad4c4db26d9569e04583db107e1edaad2c4af0139568e0ca95a183123deaacfc7350cad5676ace8e8d03863b82acec1d103824092acdc5b31c9156660c28de8ab2f244c01051d58efe455a048c1df034647540488015097202a2acac28305ed564e3e2889cab230654045525785e2495aac7c2c9033e022aac6c3a902d952ae06a810d02b5219e0d494aa8bbb219c2ee517f834e45fa58cc4df16314c361cc930ca29306448a4558b87220abaac4c04700ed561e01e924aa4c7498c2b455858072071404e558381ba4aec2a89581a71e1454080557f802e118c24b525f808e125a02fc05f24be03ba1ffc12300c1090e09185a504850b661ff82d8857705d400d82baa5df00dc8ac92ef249555f602082a7054247dc053557b8f6652caabcc19724a555de0d4922caaeb036c09d8104aae706240ad42238462088c4705571897a1952242c027090955be1928407106555b62078742aad7072c587529f89da4a7aab4c1c923f9559e276804d0c16125aa25c86f10da21c442a885f2362512c23c556587520afaa67c4db299d20be326882ea84b49e4262536d807a450c42f936d013d228e05a82df284a228c04954258972509298bc2bd05820b7498b556389960252a76c54502fe056aa0dc53f108a450c2d593b9039600bca0d54cf90be450c01e94cf013a1484a76556180620bec12d805caabf00c49a9555d806e123aaadc4772ab3223c2b25557823e14d2aaac195260715a49818892aaa7048c12255518dba1462aa7c0b32a9b07ac470554ba39a021aaa4d12306de551e2238316aa8b1cd43295543a9ca022aaa0c4d31ec954fe08986fcaa7b0dd437353bd809e4ef2a9dc6d907120cfaa9cc4c9090154de47987b0aa6b01b41168146aa670cd41628a54aa6300c426a87b10f6a450c8d8952f813e027402e805b021a102c137837d233554b60158486aa5700c426a9529a8e2016aa93c01b00220412a92c87309e1479e8f38086aa4700c426a91efa3de47f2a90c17b010d547e02684e70929547608b853690cf1bfc43388d4aa37096c12e83dcaa3318143215427804a509c039546f804e121aa20c4db299d2cee26a84f0963307448fe4b058596022a52bc6c50dcd0f4e2128756879f14dca208534878b0f3c1e983c516750f0652b83bb14aa0edc52c43bb94ae0eec1e08b04961f00c4a37805c96070344a84815e94af295c58183cb161d2c36a8c8b19161a0edc5895519aa322c3c1e18b04aa330ef41e68b02a5974b2c02d434381f60d0aa8bc32f065a0b02a8ac4d5013d544601891ef013d178e2f19510aa2744d416055118c02174a479d13f2286137c479550f8fd221caa86c293066a09a29c8c293052234e2997d391265e1efaa85c60b093554263f487b70115541e08c802086871b941a1409b8062026aa82c4d50141540e25e8650aa0312f432b54158d8e5052a7fc83511c953f68e98476a9f71304a7cc6f30de219d2a7bc03100b953d625e809700220b02029c4c306c6014c90851d1a3a2451aa79d143228d53c69c888a1a27a228296fc03125be1ec2a77c1a5297153b60df859aa9d723a40ad54e9831215140ad54e7833652cca72d16d0acd538ea2e94e190de215499454df8a8a15a2a6ec53f09a212daa6dc03d091d536617d8088896705e42594f9183123e42a6bd16b0ad94fde01193f6a9ab1cf42c054d387220ad2a68c2df08960c6aa67c03d09195336013849f1195532e8a0932ca993493407983c30ad5) (ReplayFast.packedGroup 6 0x2b408e8425071644da534c8ad015128fe43895ec944f1bd408f836e8edb1cd491d47538de651b21edc605253d06061ed82df057a09345b9818106430c6418d821587160ad20c0c18107b602ec10a8c3f18522e1c610421583020f6c16f82bd049a093c00b82bf06420c8c2398215062e1d4c2f686a50d4e1b6c36a86e3293a195c25c80af032a52540f78a7b14f228fc45a862d0eda33b23a9c3230caa194c25c871b23e602bc0ca949514ee295451f862904b6317a10ac18107b60b7c15e824d0022005c00d82bf16e60c4c15a838507220e4c53483230caa194c25c871b015e0654a4a81bf010e29dc53c8a75144e03fc3db8627042a1fec5cc914917f5060616f82bd002e06045fb80aa83030f6c5b980bb0ea62df461f8c21052e17640c0475381760b7cab283db057a093415f8753062e0f8c3298a698baa56b23a9cb73050e0c4c15a838507261d4c2ea8a7c8ea70c8c329873507d2065453b8a7914ea189c3bd8cec87b70b7c15e8017057e0c841918b9d0cb60f6c05380ab06320c6c20b84b909d62f0c32b93210e3647cca4e949503be07bc5349123032a2dd21edcb9d01760f6c6288c2109a651d21edc2df057a005c5ce80bb0ea60afc1ed84d318020c5c60185d516ee51d46144c038cb60c8c32a865309721c6c8f980af293a52540f9932114d206540cf8c2887b730d41ed90ae98030a1c60085d5030130065ce84d305be02ec3a982bd002e0afc19086550ca612e438d80af083a0ecc0f7912328ea2dd23a9c2bf2aca57f41d58c010baa1d4c18b828714fb060460147538cb60c8c22683e107be1d4c53e4c039842300c0bd93a89803196c3298c010e6a4632600c3230ca60f9c1f48a7d94d206545c68c0094d329f43338a6883030c9c1918180973b0b7c15e801716e60ca4193846500fe307490f88bb06322e7465a828718c700dc8ac87970f4d307619080bb183a56e46318c45192a0f6e0c983daab730b7c15e824d002e0afc27694f9113644cc89a842503e607bc8ce91232a9322d418b4c1d85be0c84ab29549171a3072aa4c2df2bfa0af41268017057e13b494f94f9113644ccaa481f7233a1cd422686530c660c5aa21d36f05810606a21826482b306040ac55078082238c0349506ab1b1b6c2f64bf789722f0a5dcc13b24e92dce36c8bd524ba2e34ac68bb908e657249ec84bf0caa195c2ea86db27ca56e45fb8b730082009406e936f004156e664a819f275156365dc958cab5b06549d4558dab1a56b2adbc47923d747acaf655ad8db22f52ac6c0b917852f2608a814897870b7c32b82bf07c60c6a5dcc6d909722ee49ec8bc9033e1b645e183db810e1ee4420832506460b2c5bb83db2b0717545ddc7230ca52ee636c84bd09724f645c6925d1776219c5dc452f823614ba022c0c3008955f60d09582aad702dcabe476786f61d9a9e3c17f278d4f260bf93c8a4a3020c928526f8ea249baa3fc30928fd54260c49508878b137cab543bb878a0eeaa5dc4cf28b92c0e0c08b02a92f0e04a4b52c782fe4b1a99ec4e925cd034e23380d284030dd410053078eda56e21b0c0252975014e1b08052809f013c983482d88ca4cf23e4c3290f91036619480d884970c9c125446988d220b2abac61b2b7d54e60129574812302cc04854db89b6536aa96c4092b59542e272950aa8fb0f9ca3e549f8812527a17ac4ed05e9142e0f1850aa49b0614926489f8c3e227a8f9c3ed2b6d4736015953898d71324a964343870e0d0a61ec6f523e5306e061844b063d305e270917297ef30443408c1a971347ac23c4b878bb22dde1658b7701112e0e0bb93f096ff105417b4b79a7360b1c5bbc7b91012581a5b9cbf30d022fea36ccb730db221643e9960d17ed2dce36c8853227e473460b8b73004a1b6442e87bb010e067c0bb947310a644fc8e6914316ee336c270847316f20b4c05081bf2b1a04fcac14b7996e61b6442e87bb010e067c0bb947308ca0204194832710a61e5c0178473187a03740128321027e44bc9c795830a2a07840ee86b109fa4cb40b983a918d52dce36c885d0f76021c0cf947308ca0204194832710a61e5c018803d227e47345bc8b8916fa2e1c5bf8b7327362e0a2bfc53f0afd19b633685808db31b6492e8bf6a96b0ea4a5a816cac2f1ec44228580ac2b199c2c051c3a3861602b09c661013d1b6665c8b8d0db2305cb098c3d225e141c23b561396ee336c270947496e711b45b983a781ba0e9c22581a10752571416083f3057e077400b8011067652a2ac6cc012b1a30a2b06c50f2c195846283912ea39b0624b07452f822e14bcac04cd385c20c6a5c9d1f501fd1b6665c84d508ca0204194832717261e5c36c885310da11dc2af84f0991b21bcaf64b8d831252bc8e6960e96ef2ddc5c681950312066c6468cd308ee141cb084cd390ae21c4af68bf7182e30f48c48cd2991b2ddc5c68195033e06240cd8c3517e63044646912f0a0e53f462882c718e62e5e1709564971b11940408329064e2e4c3cb87b10f4e214c436808908ee11e42af8b3b171a017412d8c50972700c45c94b7788ca0204b0986d9010e497401887b10f662e345bb913f10de1354af6945d2c1e2e5c5be918916f1584eb0994730f6621bcae68cb8ac271194464808724ba141c3d8913f2c1e584660b8bf7187a44be012813f225d583e19483252615)))) (q (q (ReplayFast.packedGroup 6 0x5b0605d82df06355afe05d939d85be2dca958d39d25615af626f87fead77445c6de88e721e55ae61708316ad6f21643e980f4ad6b011c24c45d38c06174a96cd2d92651452e8a58086a77b4ef4298849aad0b16ccb30431580624eac02e8123050e08ecb428314a3df00c48f756b38de219dab58c53f0ac90e9e43384c3074d5abe2d9931aad5b136c833968120ad5aae42a886d10e211e48a191b12ac15aa6008810685f71ea43df82faad4f536c87154118efa5042b12d625115d5a96195832d07e55a8e3de9172ad433124699569f827e01f2b4ecc491cc15a6e0cf8c491cb15a660cc808aa4fb022493e93aaad2f17549bf56958dde1bc43c95693808e12920b8c1e3034a0ea40b8514b89c200c43d887b5228646c404e809f2296016ab48c50f1ead5a3e5bc8174ad1b19142f794daab131284ac4568b8f7e55ec7ab568985c20c5c5cb82871f165a1e0c49342ad0b06fc167809aad0706fc11f514b821a102c16a914aad0313943029170acff59943c9567d809a1252adcc17b038656e2b36d55d26d70bc49b55433acda070ca19567b8a1e34ea466d135119959e62509677855a0a948fb80a724ee54e6b1085330d5613ecb179539035e0cfaaf7c2912bde4e6aaf4c5ab2bd158fe06d963eac6b58d402d5675819a481ab39d2872271552e0bd954b2cd959c6219821cacdf0cac08245478c9a151c3ff566d82f64f4a99dc65f0af93076437887126763072417c64b105d59ae1c1836eacd31764a1755f3865a0cbc16152eb8a8a4baa048d5f30121037e06f8514accf13ac0f580aeaccb19c432147ebacbe1fac97148cfa5c6233c92656638b4e5986994888f2cbd15fe29081bf0afd57ce006800f0166077c0d195f2acbf151428781850acd59762698dc0a5071bd4378859c83d3139c24b88e10c1207a40f29283228201ea37ec03700ba52c42479601021e1bf2904c4eb241146363c1918cacb756d40815659a46e3e6ab2bc42f204559560918102aca71b8428a565182523d5ab27c46510be50743ff514f8a1a14248a7564d910a149a467c1bf119d504e09493290a1e0644a09564b90860f72b24c4d32131591e1678676ac8b4ca4287819129af535c42c5643838615242c053498c1a126a60ec037099e21bc4368871183a215442f91b108ee11e4aae934900b959062568496ac7f03740ff46fd8dfa468c44f46d989da0bc444d86d9015d58f693b82bca2f330f40838101070e45e2b1dc33504c158e62d38d64ac6f16bc2c0563581ca1e5a454c5c7115217f2a19c219019e50cab19c4ed0de21bcc178867cac63133c2689086ac5f009409d80db020158b60209270ac5717bc9ed5629ab9e385ab13c1a902e5589644286fcac4704541b756218276036c0904169815612fc27580210586029c08cc11902d1587e0e1817cac3b16bc906544589422294a22849682fb05f4929515589ce4552b0dc33507ad4cce0bf812901a24ccab0ccc3d004158361cc92b4ab7f1514adf56078e8e226aafcc00701e556fe0bf8566ab7310cc2d8821aa46f0ea40d594b929ea48dc04b55a78322569aad6c0dd034e0402ad3c50f261129ee2a78a7aaa0f0ea41fc54c1882e11620b4c41d02d207faa36c5b7289710c410d542b83260664789542985ce02b420b831aa333066c0c49198a823062498d93f1a2da022a98ec04928514c6e2a281890ad14be67c585d91f894a8e0d7925d88960fea8e4c0bb009a23840f292a2a2ab1bcc37a804d093545460cf819b1e193dce0cf900099db143ca609328999b13ec28a4cc18116472423b4cb581760b9c0f480a6992b151429f8d4e8fc74ca43f192e298f3169c2d98dc298bf169c2d98ce698af112c22b90b698a31144154831e85eb04fc93a411d81760bac5b982f509da19ec08e831b0d72115c3aa4c49abf24ca261ac5b31ad530a66b486851ad5232e2d385b3206101a603480b929360b9c17188e109ce11b40208025177249d4908814327ce289c359c6f3093501a605c949b05ce238427395c900820aac15388cb00d2125c24a86b3023e44da465c2a7055602e4a4d82e705c62384273846d2b92010490888cb144e126c37984632a0d30960ca9308984312e432b4c1f89b252c260ec4cf182300dca254c0f89d60bac9204c039712573a600c4d10a921ffa5ffc03724952fee2a2853f1f852fde2758041017250aa5f9c549038605725f6c2df057d2f5602080b9004a45425e1d4110ad12e7616f956497330cc41968172971b06247b946d9837e1cec2c041818db206045ea4b87858e4c6c8aa4b7d83524fc25bcc55326990c8e02080b72471060619185d5030231e45bc8c5696eb0b0497c82bc86470604ab886530e462dd45c38b7d18e60c8c8574b87971a49745cc832317da4d1c6074323864a0c8c5c34b9998124d1c5f34b7d864a0c8c5be8c2518522e1e164819f2b4d2dd6329957116ea2e1c5c6925d18224d1c5f94b878ca61cd4ab88181171a49745c3934717ce1a445ff4b8798121a4460f4b758e6a1c8c5ba8ccd186a2e3492e9473032a30445f987b7035245ac916880f19812dd639a872303022dd45bed473032a16d43db947522d62dde257856896eb30943488c4883031b640c08bd496e713ac0f580ac94fb13ac0574a7b81ba05d253cc6a70d6a17b253bd1f72639047617584ed253e487c33d83190636) (ReplayFast.packedGroup 6 0x215404394af08ee3e142af8153230d0b3634282d6822304441668ee30a5a11e49d4885310ba450c3d78315203e204c6b3431590ba1ebc429914302ee112c34e83151b6114b62ea852d203e359c7f3825704b64d0c0bb86b0859b044404280c5059a14b423c93a90d3a331c1d381891f891a7642b887110ba1ebc4299143035e112cb528b3b0d3a0c5cab2828729ee22fa4e7d3ab09aa2cec04e81230b4a5a0a296c52d198e41946d883a704b65a1c97c452d8baa112c0d7852d010e1ecc4378b3b0ca61c8c39a8b7704b64d0c2d98dc68a5b17540d7852d04ae096c3588b9b074e22fe0c48d508d63135458781bf0ca652d43e4452d98c20e9c7c842cd810a03140d78d1f1d4a2f741d38e7d059a06249d442cd9cfa175412d818907fe194a088c1110a5a1ac4166847910ae21c442e87af10a6450c45f8d610bbf177c40a48bf89aa2cec2d28815186a113439a8795063e18f43294815a9ee50b48b94813806253dc26a942d013d1ac69d486b10fbf2f045df930f2ae254040c485e10bce1cbc9a68e6a8d632744225831f02ee334c4e7865307f218f41d488150f2a1e3c2dd93208a5b0214062852d059b11e49d4844b10ba1ebc4299143059a204c358828729ee1f7a358c3172d720b3c0c486b09027112c0d7885d0f5e214c8a183a7296a2e440df809a8d63352c60b8fc6859b06bc22596a5275211e442b887110a6450c42d880908e62cec166869d062e57f415e82870546006c123801104ca0ccc92e810701fe1cdc8fa86a18d62145234ec5a509aa0b3c16d82dd014206fc11f91f52d2a4a0c62f42cd90ae21c459d84d510a6450c232807f05f20b3440981890b66156445f87ff0d2a19848b98b81074e3502296d3a9010a031423c885710e21a744e8852d05460c3c1438085018a06bc22596a5275211e442d88090d4257f415e86330036091c00882650666497407f89cf2d6647d24e8cbd3074e062473b452d810a03142258317035e5a94b5c82db05ba1a842f085e7139e308432b92a307f25404a5c833b075620540c495ed177a39ec35f836f0b76079c296859a939f1cd44e783a717be1a145f149cf8e6a20560c48e812e0a39fa350c085018a194cb8387352b5e2e4a34ece9f2e024624af68ea28223175434e95610222194c39187350d42096c2ed9343010e1ecc43788151ad654446b0481585f206bc22589d11396273c32089d706f61dec37d91af08711a8604387b310de1a847f095111fd51a860d7844b16ed044634e81112ac1054e59d81bf28d104462ea95710ca605dc433811104ae096c0a985df0f9234fa2efc4db09aa1384b6a901082a705dc225831b059e205401885df00ba1384b5141118baa55c443386530e6a2e3408881530d4155862ea97030ca61cd4ab0825b2d1234646918d0d0896334c3428d20ad13175432987350e4655c443396891cd63a2c74a80870b661edc8b5931aad1306bc43383ff88ca021c46487b50a0e46c41ff96feaac33a0c74f8ea908960c6c17086851d4d4c3e0c488671cd51a7634e930e96ef021c3d9886f16ee35f46ba95118b662cea5bbc0870f6e45ac3da91b10f62450c9a193ab01360a1c09181bf062e08fc16785a516ee45ca7cace9f1f2a3aa2987c0870f6e45ac3da91b108ca23242838085018a06bc2ea9707261e194c39187352dfe048c9d58dbd1a9a5abc6d6530f8baa021c3d9886f0f6e45ac32987230e6a3b9c76b8f958b662f0a04dc03101360174602c2cf108f0a1c18b469d8d3a021406281af0baa5c1c5c986530222095c12d85df102b06246a645df806201743d4885508ee141c2ef84db09aa438cb40910282230be41668815108e1754329844b035e044426a968920cd04460c0811108ee215417d818918092e4e0d7844b2d4a194c0c48e7f177a0b8494682bf2bfa006c008824d28fa2e4a609c7a722b1211e0c48d408d3b021406281af0baa5c0c27097070ca61cd434e86a104ae096c0c48d550f9300c42ef805d0a0e4c3a350c1891f291a760c085d50ca613840a982570d3a141c23b885310ba450c3d786850312352c60995608d3b13840c48d4d0bbf5bfc091846500fe00c49d595110f520b3c00582bf057a033ca3e96a882a706243428f8a8223211c0c080e308ca01fc28386cd2dfe177c091869d0d4217246bb803105f647bc005815302221f22b83c3a72aca1bcc377830f0c855c0e2ea957110ce5c0aad7d5af2e0b06243428e76adff040ca3e82c100365bfab81c1891cf15c060c48e6ca9ab13842a481d129a95bfe0088100ad375a6c04556478bde591aae0d4db2882507c8a382730e82468cae056fd883219eaa15d42b215d4db626d84e926d95bbea9d864285cb0b94b77566f866259bab7dc453062d5be60d49186adef1bcc3778646adeb113418f56f389d607cc05456f1837e0b3c05056ef85d20dbab76c82d1e495bae83382e106315ba6ae696e7a3ca51cab72d1470cca536ab71d123063159ae195966aadc31d1cb6e56df81121ecc43787b12286135493e91fd041e2ceab6ec2e10cf55b6e946801722655b661ef83e101fd5b5e42f87b0adab5a0481056d385be44e2b68c78727315b3e2268316ad9b0e3c22e56cb89aa21bc43688710f66450c8d8808723fa081c9d556c9889a0c6ab63d65120355b1611392b8ad87115c95c5177a64a52848bb86a70eb1)) (q (ReplayFast.packedGroup 6 0xd46a7e80890f6a46c43d8914309aa47a4232807f24fa53dc3e4917306fa0d4409987dd118616cc2ab86950cc21ffa1ffc11107fe29647714bd78556306a52cd4fd0a0e02243d8885f0f6a215c23c85d517be3b5c04487b310de29645eb4bdf85560094061813f2b124a44a1380731dae3b440d7802f099e123c2f796ee87ff0ffc7714bd9832a067c7434bc3833e4fc443543ff8222021404487b90f6a21048d8885708f20ffc0628bc317b234647678e8b22b206542ea828717be42bc329831f0e46109ca8d8e9e97bf194c4e683ef063d2f6604487b310de2f5e74694bb1da12f0e76b8a5981121ecc4378e8d28ba134cb408ee487ff04441ff4a558b661c9c5e1486b8e4e203a1ffc0890f6a215c23c87b310de46c43d8885f29fa060403f8ed71a362f64af683ff1da21bf626794170dfa1974b2743ff81121ed442b87b310de57b477091891cf211e42ea86550a8a1eec232807f2d020ffc77289f50d0a134c773886b08ae197418f863913f10ffe04487b310de57b477084e30f6a215c23c85d5231239e452c818917ae2f6c25e96810ba60ffc7728653044208c4342859f0b363b9c3a2852b26550ffe68d80890f6a215c23c85d529fa141cb408ea11dca194c34283ff2dfe3b9c12e81410e620cfc52a4a59831206bc22595450ca62964773872328212f1e0e18e7685cb138c30282e508464ef25e2c1032a7655149cc42e58c0a0b9433c4bbf89a63baa4e5c5d5252d172604487b510ae11e43d9886f0f62217c8a194fd0eb22cea136c26d0b9252023e4c0892dbe54c23ccd3fb2ad21e622efc10d05f7102c8cd411185f60444165906c85f7044417d82ab0596177c3e48193010e1ecc43795cd20c11f261658fe30556009406189cb2b12136c26a90568bbf2f145e38e9f0bbe3a0c0c987c88bbf00945df42fb82220b2c750808505f608140c980c5010e1ecc437818105f257346ba8c532686452c14396ea85f704441658ea1033e060404280870f621ed48a191b105f603142ef8d5685f7038c6bb80870f660be49a1828717be314c17d914b2d592f7e3d9886f0f62450c26a8b3b2a6245cc2d982cf18ce2f3622b83169797137c8f749e98752195c39b94428fbf03740d080fe8d3b093c08a9448822304443ef869d13d25ba48804bbd838253b24f4c9e92dd242ba4f4c2ab004a11944f4817711924ea404385070baa1ec43d986532286217c437873507de0fc418b82cf228e57345de8105002a01e425090e293d30aac01284652dd2065446493a9010e141c2ea87b10f6a194c42f88570e6a27a4b7f8bbda3c2192432184a10bde5a9a4f4c0dd08f211dc2ea85072ae2194c0b983e7020d1ade25084948d3b1f7c088869d0d6e42ca3acd6e52b811ade23989e9198a331c80f81af018604fc225823b048a2ef418d82dd05c2238cb1781e70d6e45ec2de87590e6a1e3a5dec13f004a01ecb49807293d327a48134b9385ba57f2522c54f10cd27a626a8025035e030c09f844b047609140df85a5167621bc4368855228611dc0508507059e4ec4080469d85561a7485784d51ffa272e01280c3027e0c6403982cf005e027c3df87b310aa021c23b81770a0e4a4234ec2ab004a272c60d8fe1186e30ec34e8a452662305c18f469d987630dc0bb81890d3a3de24e5c2ab183627a49d485d50ca6272c7f183ef148a0c7a4e5d3a90556306c7f18a4504b6272a4f4c2ab183605dc26a8189177a2e4c16789e8977b1efc8a1885510da11dc2af8b3a9727028456cc1bf296a3dea4f4d5652b451f7e08887df177a27a45c94a4588ca4ea446485d504be096c28395710ca6219c52249e9855611940ca93a9010e23242ea87b70f66141cab8865322d621bc43387230e6a3e5412f825b148a0c7c1f689e8948b29141f883e915b20b040369526948b5bfc0368a448fbf0444771802505561f7c7438bcd17962efe061813f00e6489418f47df977e030c74587df17bd2efe155802518360c7c18c8bc1177e305e21d8447258604ec9054bdf85564ea404385d50f6e1ecc8b5886f1836194c3918735178616cc74a47df8556306c3ef4bdda752021c9a187b304b60bea5decb771db51ac65dd8bc2822304443588b9396ee42ba358c085040a031435896e917260654a3993a90f6e17548b595710ca6219c39187351a9636d42db931a972711940ca93a9010e23249a185d50f6a141c143865323620c7c9d583ef07da5952109c20b042647ba358c07f16ee346474f86b102ee06a49d480871cee175412d87b50f6e151432991b122d6488c3918061041e15a25bbc1950f9127462ea87b70f66194c8b5886f0e462f0a45fc1770f934ea404385d50f6e1ecc8b5886f0ca61c8c2da8bc28d6306549d480870baa1edc3d986550ca645ac43794b90e461cd41ff825b1f291a7643380dd26c6095eab885512379054e39586be82230444857808502a63a1c0628fdd1ab6135418a847904b6095c0bb9342862b214c42e91430f5e205212bc5d504ae096cab883150ca5054e08890af1d76363c26a80e305f200c40a984792596214c42e91430f5e45cc04e94f7059e09bc205810d050e0df418b8c570d0a14b609987d9102e0b5a0a9c18109aa054c0bb808726861ecc12d8c4d05f5054e2ea86532ae2060426a815304ae096c18acb0f037e461c3e441538062135462682fb0f66) (q (ReplayFast.packedGroup 6 0xa8426c85c3059601ec02080b9215e0b7c05580a709d606fc18e80270172010405584eb014e12249f295c9056e406c87f85f32d920f4a18ed0c9200a3d0cab296c91f5a433ca07854918390a862e182cb27ca01ec05c82a1063a4f6416f88bb09d6405c856956517910c7686594cd21cd0a8605c804127ca440416f80ab09d6029c2448bf9004e0c7415382a1250e409c5e4cbc923f6021c0bd8f048b87170c9f28cc51a831a047224d3f8d0241b2662d3e50b860b7c3408041017202ac275902701122f263d9886f16d7573c88745c39c720b7c66243d38b8644142d8873d07a62daa15bc2b70c2a01cc1ac8bc8998b3d5c02080b9014e06fc66291cf03e23f02662c041017202ac27590fe83e307c40f788e301720c6218ec31d00e5318619a826698bf13ac98e4c4d89d64f6261bc4710976195cac68654983b1cf42d88c1b8fca225c2c04c1790ae11d25fcc04101720b7c9f282bd014e129400891f897cb4c047224b8d832a2e32427c19f109d2f7e5dc93e897bb46541fa4bd58a1e3c525e2d6e729752a463408fe882b303440ac4a8f8bda1b8c370952680f702e445d807b08e64f9425249f3808202e403b801113a30b7c15e407b85be01ea03ac13b00e901ee03d84730172010405595f313e61a9435785ed115901ee16f89d101720aac03d80412d8a029a4e8c2df01720aac03d8bd513a127ce02080b9014e2fb415e841d002252b24f4c6ad232d274602080b9014e0c7618e8115071a05224e7ca8f0c422a42474c7bf0f8221548d88753a57a11e21ffc031274d0d3e101817286930b8422b831a862b00c495e4243838223a4a7640efa9de27a432a409b813603bc18a40f1a65221648b587d30a1e1f8c068965f037e090c0784315905a3d8a088c2470f2d03be04d811101de20b418a8f56867b3c241658f0c862b5ba478a40ef81de026c4168bd70ea602243da885708f22f5c06182ab1e4e31444f2833d04ba27ca088c0ef0136044418a433f899e13c218ac82d1cbe2ddc729426d832a51cc4e893a882232f5c730932910ba1eecb4d8ebb05963a82077c11101360c54b5080ef062a044404487b510ae11e4a7e809b08ca0be41368f56862b04440c0809b05f203bc6248d3501121ed442b847929fa1194136833e81df044418a405784c2000402b80ee862b026cb4e426d8d9a02243da91b10f6201fc1364111905a044214ec00b048e0af2088c3ff0136021408880c51eae060414e831509aa5ba45f2915117b90a7614e8315add2349a14ec3b509aa060417c831508f21754aa2829d16765ba42d98f1c853b21bc43889cf10aa46c41a4834f08f253dc12d829c822308140888f5703023cfc69a8bf9033e2966a98808682233d5c22582050302135469a8bf92a62273c0438b3b02ee157c0888476939f5aac43747539e7e0b2c79343ff813639821a8c4cf09e2133c03f886f10da21c43d9885523624bfc60e847908ee593c3668509105d09b693e803129ee0df4b1a825304d90446018885310ba215c8a187af10e2273a04dc11107fe026c1a896970ea527d60c488f28ea71d4c88096e9204d1d4e23994fd0a0e1d4a3bfc4570e8e52823a9d12f027e030c012865313ea5bfc25281af008e01cc15395b52a4e177e94c8b748b73150c3ff435181360ffc08880e305f20604880833f1b71026e04d83ff02225a5c2ef83510b721dfc3a990af033e022c3d890e32286451c16793308eff16e41a885df05560094042808929fa1ec4283885f0ea6438ca6d85ef0c8a190c0368bc503720374a9d81048ea702243d9886f0b92573480945b986a2177c15595450ca602243d8914310be16e4871914729b60b3c2f783172b66190a2dcc5c90b72404a1a8c655055612843248025008e01e409d86450c1222943a9921306de0b741a886528bbf0aac3a980c30556009409f8073005e562404494fd0f62141c8a1966f244a4ae41679147013e135487145b981121ecc4378b3b0b7243ca1a8d5b3062d026e1ff811101c6021404d80c506a236b41a880890f6a215c23c85d5236253dc14387b110be450c5ef94f7050e2054329831f09c256cca8c910286a3060417c80890f6621bc19f95cd1ac50cfeb6f835081370ffc088833f013636b2172c37d006245cc04e826f0bbd026e93e812329fa02243d891430f6a46c442b84790baa026ca7b828710be2f7c52c865305ca133427091030c0a19d43bf864297bf11cc253968d21c529662ea828701121ec48a1865314b20b968b982e5059e0c5c11c831894b3133427091030c0a19d432187170da61ce2172c50722e60b3c60b8317045e0c6204dd4f7050e1d4c28381af0896551418b81032d4a026c167833b037e45cc8a3823f09c216f487182e522050cfe10283ff0302044407182f90b920d4419f80890f6a215c23c87dd8baa194a19fca59067e02243da885708f21754a7e850709aa47a42d28da50fba1954398872b08ae12f45ef831a867f296404487b510ae11e42ea94fd09aa47a432a85d5067d305eb2d82a908a20c5cb78823e867f12f428385a51b4a1f7422b872b0e622f7c18b82a9067e0af400d80112a4e08b40834bdf81121ec48a184d5059e02840df92bb08ae5a541708b7505ba0b6c2e9801b00220cbc8fa86bf020a1414a9d852b2649296604487b510ae11e42ea84d523d255143eec5b31b79) (ReplayFast.packedGroup 6 0x170c832421f914601a41e9821f006e1364a2e886f10e221548d884772c02141c0918bed13a2006c008952707ca491a10fc3d308e601a4171821e87a717dc1e985f990ae21c4a5d43d380d217dc01b84d908f21754a2e887123620b7c5f689d10036005c00892470372058c1e945f788e600dc26c846705f242bc10f81931192021c9d487b10f6a1b3442f91b117fe557402e805b0bf217dc09789fd2901087e10f8e0693fb11cc12a49f384aa41324e6c00904aa35d2034c8a300d122ee0f980ae8b872ffcb6b9472867b305c3da407b8e4615b2034c00900f601a423982550b860cf403484d929c637822e1cdf9067b2f1403480091ac60cf401b807f08ce478ca7e80890f621ed48d888571e2a4d14b1a433d905a0cf416f8bed13a22e741cc80171dea46642e1406980d2002403dcd771c123f8c9e88f2680d301a403d88bb01c24bb481348bb81c222ec07092ed1c8922ee9e892ed1ec51f9e0e1940f0a92306a03dc07b0012358c0048cff09b251d223fc00919fd0ade1cc8174817317a423f407b801236b2034c00900d235c47918fdf27a23812034c0b904aa38a426c846700fe01a478794b30f621ecc42f886f2aba307c27895ed0cba14842d290090ffe13ac29e854500f6166a12ac8a3043f431c10f8255056e38e2334c4790cd217541f486528cd311e423b85d50a0e194ca3e8106856f0adc17182df17da27445ce8399002e3de40c485c3a95e1ec43da913f10ae4ad423c81bf0baa0f4e45680ae863b16ac15042e3806e2fb44e8801b002206549d480870baa1ed432991b110ae0fa492342b7806e42bc0cf8b050f6a46c442b84790baa0b7c5f689d10036005c00888ad0ca602bc38d9495248d0a860e1858084ab00246b08cfd032a095416f8bed13a22e741cc80171a960a843f487b728e50a865f992b51b5e06fc53e4255801233f46b0819509b2122432d90af05962c143d887b722d60b7c5f689d1002e0934127861704aa4ea42ea88ad0ca602bc39181f32bd236ba12ac39919fa35840ca8d4b037244d49288a610cd2299a10fd0c7043e0adc1508f131bee01fc287819b189209545ce80d11ef10a8615094131bbd0ade85782b71e2637dc1658c48856f42bc1508ddf0252063c19a850f2d6e4ca2150d3d11ead087e0048d611a6633f40ca850f043e143c0048bed173a0e646a580d10a8a493458187e70fa2215c079825f09f1087e67e8d61032a34cc85781bd066a2c143da87b70fa245ac0799309019e03446d78d4b0a9e07cc0b741f183e629ea0acc0dd2c4d038614b92ee817300246cc407b83e63dda034d3d11e89002600480692b92337a034c0b90012010403d8cbf0d5a01a416f80a703be2fb41d996c90d163382034c0b90012010403495f719b101ee4518009176a038403d86810172010403495f70012313467140e1801231642b7807b01720104004836906da0b7c05381ff0d02010405c82df014e01a4afb800918862fb41d481631926064c16589cc80f732fc0044069801201ec64f400980f60104ae4800900d205a4653406980d2002405c95c901c2533487840e180f602e4ae488bb218501a6004806902b101d64518dfe80d3038417180092b924444034807501c2572424482e3112a087c00490291f9e16bc0bd91e680eb0024150406980d201d4070c0e100120566ae488a31c8d038603480b9008257dc07080092b9241bc00495c903e23d94ae48159189a40ba0acd1fb0f6244fc05c80412b920adc9ec82df09d6029c7ea81bf02b20e645f642b781720104ae496f3222107c600495c903e23d7478d95cf10de1ecc0448087059605ec7a08b9d1e0d07c605c804100d257dc00495c9056e408481981f105960b7c80096c90d1640da0f8c009056e0024ae480b900820b7c05381bf239e07c47bf42b7854247ec3d9886f2b9d0a86ae4910280d3002403d95c921a90026004804100d205a62358027242101a603d8c9c8013228c150821f02d20b8c03490ed0542087c0b48069001238c203ac04108d6170a004c2a1043e05a40348075056e00248094187830e2c12004c0691f7216bc00442b78542087c0b4806921c500262a481c302f601fc26e954b010e00243d888451802197c2c040758542009402080dd00ea11ac18e421f85c600940348041017232d417a929d11c60a9c10f953882d30a8417180b900820adcafb8169221e1a0415082e321fe05a615b816907a61a0471c43d381720104afb8e4485c702e4275931d17ee0d5c9f3416993e60adc05c80412bee0a840b490270d02406a0b4c56f008202e416f80a72bee5724012816908c627f42f985bf05c6568c1e985ab153a5b240dc49fd8ade16fc88085af05c619944fe49f3856e010423582a10b87009406e831d8042010405c82df049a4fb2171c5af143101d605c804101ba009403a80ab014e12fc9c282e2856f0a8402080b905be029c0128169049a0b8c15b841d057d0b8e05c93ea856f02e40208075015613ac053802500d252b40ff84a505562ee203ac02500d2010405c82e305ce2f7c15588e3094a01d2150c2a127ca4aac16f80e1094a55ac4f940e181725334013846b008232d4ae482df014e55ac0f281df00e645041268021050a038435d860e8543228c15093e51a8238e2150c2a127ca34fc83082a185420adc34080b91176438a15bc2a10d02))))) (q (q (q (ReplayFast.packedGroup 6 0x509e23c861f0135508e058928ea833141c2b25411809a526cb3380cc9c17131c7055407804e127c02380789adf35bc9f8c291053241b26b7cd91052635ba0bcc1c302f104861028120986f11ac61b53ed85e25b6a9f5c2052c39232e2da88ca9a07455468140d38a7e034a6f1c4091bc54fa6265959ea7af152c9eb530797565332021c0432c410bd605b82f48a070dfc983411b8236140a966c1852599488e0419222a7cf04a490553e581a20614a7849d38a2e06f44e953d983be02ec47053c3818657da9ded14310be57029d8c03d0e8e13a4084c67b0cea0b3c2f78108a70b00c443287af0f8a017417f9514800b137c04091430ffe00149dc4179a81e16bc0bc812924b129ee023944483eb07d41d78a7aa6d30bc40f985d0a6cb1ec43da885f10ae536c30d84789f0b21bc7c2886ca68b008c90053258522017298ec479111e15a2987c02b18394c162d990b6903317543d9886f0f6e45ac2da81950d610b36018805d09aa45cc137805b06fa0274086840b0f96206416652ff852253da024d21f00920baca1496e2a5fb21c4a2e52f9a43e01349b252efa362215c97e94f682cf059c16052d18b6a54aa8a6d14d29ed02b627680aca587024c262801125c20b0295cc5df0cb12146428800d18394ab628380b8a547133ca94529d8cea108c93c52978d761aa428c40ada40e0bc400b8019098a02b497082c2a5231384a0c527da31242c211dc13f035e08ea928c85f2881491e86b850f1ecd490683d850f1e691d9e2018766867b0cf40455233a60a11d2912c4cb2335484e012957ca4170644a0251f983a24b8c89e941ea3df00c4a9742e585ca4eaa1d6c5530759469e0c691a723f547260e585a70a7e159c444889322861ff405083010435466e0d193a2a32f141c60b514b98d619442839368a22704a49e1506589d219e2810c54f08da57d27f3c02924013e560148f91835a48020bec17d0fee1fd47c2c7e52286090a7c0c4e3008e125cb0580769ef3119403f85451ef13dfe3df88612dc93de63ff87b1295d3d063d994ae9e0f13a4b704ef5812600445ba4b578b764ab253ec54b0a9a13a43a386570caa19d4398942291df23bc39445d1808229f213fc27f0ba2184a53fc1c1283d29d6004809a94e71b5ca0346a584fe0082350cc210cf50f0635286a087770f041dd8a7f14e60ee453a4a7f87920efc53f4b519dea2d5c5a8876b16d92c361628b0c96af1da43be8b569deb1dec3bc876316a937966ee81851bc93bae2d485a722093a9688985b321fd3a1e178921a9cd71a4485b4e1d8d1e42ca705d4012c05381605584210151378e38a839c8b17162c2c184c49ad706b49d14d0389ce4722671c5b72ce127ae01895ca93cf27ac18089e6998b01342738496996b1f940ad4ca789aa45ca64fc1a3273d324e2749240989b17bc99e4c23899602cc8c04c1f8362558a60ec4c70bd2127424140578006015a60dc3351591305e2d395fa980313b4899923301592a2e26385e90ca128c62da94e30a1e12bca614a29899e538a40ac815041e081c54548159462082c514436388d600ac9084213810a135402a80c52d9620542788213010d0cbe011832e84070d7c1b1832d066205b41018b9897ff1dd410d4bf9a87e1ec240ac4d50f621ed48a191b1102902e6263849d01712fde391856897bf00a4a184bc98b7e282a197c32f066211b49684bb988da0cbc198802525a12eae0208168975303449e34a1982020e1c08349fda5c244e2464c04d09ce11b446449f386ca490c30849cd852e0182464d67d2afe58621d6c0dd075a589a2fbc1f32da515c63ca87910e061d2c1b745578b5643fa27ac6e30d7d01a6451806882af47a4a7e855f275101a600481211ac6048403480e302ae13d42ab857105c61a042fb8fff098e1a1432b8735206917de1658fe68ae3048480f80e11fc1155e27a81211bfa1a046fb44f5a5da055a12ac53d26cd055e090825502ae11fe340902682af0954090806909b2119c23f855700fe0b7cab281571eee15140c4808709ea1ec20abc2df2aca01fc01b84d908ce2fb44e8801b048e0044334885310ba217c3cb87bb0f5e505c04391590d0a197414387ff2d9e055c7c0455789b2119c6f98b9d17da27446f1801b0022020c2a2866910a613d642f87ff0cba505a23fc255024213d42b8847f0c3206047fe807f09b2119c1658c23033e0d4404388c92752155c3d886cd0a1220bc3ff4571824237e227ac255024201a407182e31bf111fe7fd82cb1fbd0b8e03f803709b2119c8f180890f621ed43d9885f236221bca0b8c1f00b613c432e810f06fa1ffc09984f50ae21f648c7852684ab048412a8fe08243228c090421f898e120a090c21f0242136423f92ed28ea0b8a23fc009024236b2171c0090d02340a10fc121139a2f1423f812191461364171947502420b8c976821f01c239122e1c5eb22ca0ec4a2b421f8d02382a090c2e3043e04841f2c68121a50486034821f05c61364a3a812087a71a1486b4121806e1364090945d10e246c402d805d02460a1c16f8bed13a20c5c00d80112db104865d48bab006e136470e85b5032e5174436887110ee217c8d887fd183e148416f8bed13a2006c00b824d00b601740918287062e109c10d81bf015e04844568c21116a179c38d873885c7087c4f992ed1c720b8c070910085c7) (ReplayFast.packedGroup 6 0x8dc07d875b087e1e1420b840514a22abc89b84090e2a1cfc3318aa8880b239441a838725920ed41f683df07d6293411b80fb0eb61e1420b840511ca476c195838725920ed41f683df07d6293411b80fb0eb610fc3c28417226e4abc40b8aa7155a10243319498902f23ac46b86c11023273c37c4417950e2a245418a850e1e3ddc39488eb11ae140c52092af150110166f18a52873b10141ce440d860a18b41bf8a5711a6236c40b8811081a2cc46158b4704e20a7c02a8ba6881b0c14333826f081a0b5a1cfd2c907da0ed42048715073e527ca96873f02a215bc20b8abb1856198c5624ac18e2a20d48ed839f293e54b48db8ac0a55f01c45d351b782a215bc20b51a98bda570c2404a4da5921bbc1ef8a4d2731376620c87548503105414094a899cf12ec32b4aa5a3322a92025c4eb0095306660c91b71e1d30660bf81911df92a9655291a91bb52a960c8817f1bb1023e011808e954706540cd8f0e949b10fc501966a829352740a4966a9497292c501949c94970fb43c64a0582b20eb49a64a03849a0b02500c4c30041278623089db882a0afa0aac23727590526941815481f70e1c07d814893af07443f541558dde1bd44ed8c1919ce05544eb49df832a3c4a4eecfcd02fe06246fe49d9a5920fb4329476f8a1e3c0a0aac9dd13be05544ea876f13b1277e502876f140127764ee876f13c1275e4eb8a0302aa277a506d5991bc124f625d86588c573a9450689d4880f131c243404b809602a21cfc407073d189649e8020869f18941a78aa48c4b1894525861d14991896312862b15453e9633394a691e3131c95747658eca23c27bbc6c50d922aaa52bc37f14ad3bae2d585a71fe123c637c88f12a59285e2658650942328447d2817f1ff528460cb818b1eed28360bb8a0d14212856857819d03163c024f1c4b9097a167a4edca15142e278c2b989da9bd737ac8584a178aea15dc50b4417844e105c0ff4281882a0a04b354ea59dd63a920fdc22703f54d2602884e526913796766809b1bad2a660bf8e70909f2a640cd884e95332a646f24d5f80d2357a6facdff00d237d2ae5c57b2a7d4b2696486e30dbe194a50aca1f142a15ec4ee55c9ad6a125427284629f531bbc378878c9efb3df47ff817f1f513df60cb818b1ef9293e527862d0c422932527ca4f0c462a9a0fdc41703f5527637884192cd530ae20a86f3050659aa0fdc16d03f52e9e11b814c8c531754313862895332a640ce818b1bb12a660cc884e8ebb1d7457c4a6194c61874530434f954e187c527416d869e05b2314c95d0c5226f254bc24d272528362b18561141928e651c8ba1032e2e9a51cc195033e30aa51aca3514722a5c2bd8aa0947315dc2ba8a98946b28dc51a85731471287638d949c84173aec855820b1b1d28464ec8a110abe2872ae0c37f237109e633288a884eb09e413a42e589be4d0c41680870f6a46c43d8914305c956be0cd9450a8d30624a3452138a7e169ca7f4f81827e484a03bcf8100ed56760e5853f09aa16d43df88972c2a02820fac53103ea29eaac6c19127f956262c78674aad7176414b942ea9430a5ca504bcb83962f2aab0d1452771552e9bd93b8aa771974aae4109807a136c084553980224a32a9bc0230162024aa94c4d510a6215c8a1885f10e2507ca20857509e1546e8ce867682230444161551985c20afa13ac275004154463338763081a1bec4788742a9ff143ca7354e384ee0bdaa66c1891cdd1e7e19383290f3d514e27684c481e3061407854158b6a514ca2e5409ab3a3decad58e78958f1b1ca0a86bba81223520a9c6550cae179c2f081528b131c845ba45398b1214e235ac6bb0d6a155255dcabb0cce2b1a354c6bb0d521452a61c65b225552e612e906ca95b06cc7f354a183a22c3aa4ac46b28421312a43d4212ae1520626a8f852b9951f62da92632b9951a6a579445ac0a4ea43d9875928895126a0f9463067d5116437833ea5eb4bd4a6d543f89d24d9aa13c855290d4e1626395d4a45f077c9174483805a500424152c3805a3072928c0bd094d477e0cd91e6a37702cc60f80aca35f00dc95147598f62217c8a193650eb141962d594e6965b006c0ba4b29a95e0624a9b4b278e261ca4a7f91de88730e14ada443786560e141b7434788720d1c21b4ab98d8e46eca0a4ab7886a46bca0a4ab5956a2c9c55b857b16592ad65948ab50ae62ae2594c5750aee2ca203bc047093e009c97480772316582cb5a4c63ab9e518c9dc448d89964b0a166c46718c5082e26780371922323c1058e2120ca1f04438848d228e507c278886110ca102c42a87af059a50fc852805b29ee0434107837d04de20ac3ec95d0859b419424688650f5e0b32832d1b1284e0b3697f90488417082c3d8944924a1082e2678c91191e021c04490650f8221c42469147283e13c44329385059e082c3d790751ffa45641668287179a42da832d1b1284e0c148ac448d806e133c24694170bde1f044389147283e13c416786650aea42d483290b0a84f026483a91b110ae218ca0b94451c424564a1390a520920a5ca2bd2ed2165512626787b10f66450c4378f7f283e13c485a857526da42c2a22c863282e17bc42b91b109120154a1f84a7214a53dc23c82870baa187c32290b2a87f41d4a1f92c51ff950fe01b93a71e7e517ca3381bf03963e9ca3b854f2161)) (q (ReplayFast.packedGroup 6 0xa1c1078ffd01820c624f0c47913b7175447c49d991ea273e23c85d511da23e6265865491db38846488c8f10325ba44168fa71ffa3cfc8c490b12bda21b44389143236210f240ccc91191e206475d946711da388447bd4af105a54c2476c8191d76519c7fe88ed20ea23d49948f951e7d23d601884d52ba523b640c8ebb28ce3ff406084cb28c23cfc078966108ae4c1240cc4731031236e23980550416236c40c8fa691b742ac6488c8f11b641d434788ed1c4220b45e283511e7e3ff42d3927c91db42ac01b8055041602447fe87d729763cfc437887111bb03740d38029284d236e2398055094e082c46d8e21012202d47fe85b50fae282c79f95df0b7d236e02a820b215620b45e28f3f1ffa4d1c0ef80bb256d20662588083214a01546488c8f1c4252bc0c493a90f621ed43d996052362215c43795ed21621bf4855881920ea504434482f1216920666478c91214a020c7108189275252bc3d896050f6a46c442b87b310de1bf485588db017620647fe46fdabda217c37e48dbabda42c4026954d243e3ff485a84d328b922a6280858f0aa912c626590a511523e9c25888db09a6133c85a90ab05e20afc4fe92a691b71514041846525b21ffc79f886d184651747fe48d98bbe195a258d0a5115212c47d348a98c56363c0488ffd28263cfc450c1a71fcd12c6451907502a239ac25884cb0cae195439585d51dea11e4059885725fa3ff2442c037099e52bc3d887b310be21bc3488689091e57b485b90b50bde4cf4858487d816e4c1a41ac4cb0989205e4508b1890232c640e8854901a232d43df480d90a6215ca6788710b4a0cfa3bbd2db24991dc65e0915518651d861638fe28e2b0ea4160824f14091ba601892ef0f82545213ec27d05ed1b8e70281fe8d77014430684968d4b1a2445494168c8f1b7427e85188c57132ca9b4563806253dc3de915e809313b4024446186fa4a4a22ed33f275d10fe01b95dd00b910f626a91ee8877131c70585112ba9105e263802d292a101a209c5bf19261712207c0812d791036073813311ba54f2202c4130f160f8c22e43f78d8a572c43e86e687d7106493c43df8842588a1cfc57b081e572c374888511ed0e760878134870f13ec1e7434387d250d219bc7510cad0a7e3919302850303449e44275852e0f12135c189265d08de29f85a72605089e99f916683f70134273964082b302d428f415591b202220a6cae515fa1d843b8877716d9052e196832b089e0fda0a4c1b1230903e6205810d10550196032912d00ca0e1c0a6808fa592113c21e822700ca023c1f583df07da0e1c0a595c514060522032c9d9070e019409f919481ef3bac7fa4065811e4b240328a4d07be292a033d1d308e901961c389d9232a03dc07c8065149a4b241ef83ed0656278421d806702aa191cb7b966b19ce4a543524155a5920f7c1c383ed07d627640478065232a0d0c07c80f713c200240fd806d06320b0400f8281250618aa033d2c913b20fb437180670b9e570c32b406787be0b02032c9d90dc64b241ef83ed070e4f5407b865700ca019c25d802113b6173c23082ab2b85023e11b808f0b8903ee20a831108c1023e11b80fb149a4b241ef875b089a1e141ce829f0ac6023c0aa86f302b22b3c5928b2116222c7c28184090cc656c446941598ac60f7c1f683b5066e309c1cf81912a0230340ac8bea82ab023c1ce829f0ac61e14964843f089a1d6c11b80fb149a0f7c1da966b04d6055402a8275066e0e7c2028add1686140c1bf862d2355101620686c116ce1014a4f8b61106e30ac47a91f1166510363898729164e23ac20488d716ce140c578439f82fe06240c28def295a3c2a19bc30505fa2bc456e8ad318560cdc3318aec84eb2b3c5928b210a061c3c36086ba811f08dc1c3814d070e4b2421f832b226e0e7414f8563046e03ec0358a0f25920fac03589d927aa03dc07c8387255e10fc1ce829f0f0a1d6c11b80fb07be0fb41da808f2cd6339c13a408f811e158c1cf8a13167e10162048663293e23e4a4c439f82fe06245d0429f8f0a4b2421f875b046e03ec1ef83ed076a0e1c195839f168a2da414f8aef226e2d8c3318336853f4b241da83ed046e03ec3ad839d073e0f7c5a2878516d22b044068a4d16ca2c8c21f8387060a0dfc316814d00aa0a7c13582712cd61bcc5b1439f8f0a4b243ad8a4d07be0fb41c3839f16262d245a58405081a2b82202d2c907da0f7c1cf8387255e2d021cfc785259210fc22683ed070e0e7c59784052cd6105c9578b5e882f2bfc1828c7e880b4b241ef8a02873f0e743c292c9087e11343ad83b5073e234c19b8a4d25920fb43338663080a295c59c8c2b16e1101696483ed070e101459b8afb04ee0abc0358a22880b0cac615913715ad0e7e41a91db073d0e76202832b070e4b241da83ed07be0fac526823701f61d6c21f8785082e205c5558a95155e3ddc1ce88d3139e294489b92af10210e7638a8409106a476c1ce873f14e2198c6158aa8902f1c4c3948f770d822a4a202c38725920ed41f683df07d6293411b80fb0eb61e1420b88eb11ca23b446b8835118610141438817139e1c4c281839d14de30ac52788da939f4b243ad823701f629341f583ed1556295c54a48db860a140c5538aad0cc61a5240bca630a062992202c8e523b60cac1c392c9076a0fb41ef83eb149a) (q (ReplayFast.packedGroup 6 0x1ec4366828b10be1a92038cb3f186e04dc30c80712136026c00994311c9104f62368e37098612fca94880d1c9504de038909b003212fc8a94071897611ac0389181167101c60388e48811f12ec235846d1c6e36ac862919b274635ac7df81b11eaa284c85b4073a9f233ba038c07108d611b4253890c80e3441423690f3168a243410284bb00e601c448c863b23c21942038c90d040a2d1459f807300e224040a2813d027e186409b834d05920c0c100890b011e241a1a6c46b248e53f209bc2c72a2e17243448ee719c24e2c88c4073921a015430c8013003201cc47e863f0c8218e448a8919122e1a2436183810df6234c4538741069a04da5a2c90d168711b423584a496831a3c344911e9427060c5094b398a2e2ce259fc46b21ad2ce6923890e966f11ac009846f003a04fcac04b3389d64922598c4c729292cbe01b932910a621748a1885f0f5e451ca0f94db00ba016c205810d04e204b49494b2d91c65522098c10d041a04c2593c10f070246d43734557a7d6155a35bc0470d6d2c960df89fc96470ea459682c0964306940ef94b4963f135c01e81cb013a4f0492940df8206037c07f4b13832e21aa588c8db10dd2bfe29f85a92ab52bee7af85a91eb12bc6345909a95832e84b228b9e94cb2b040cb8a6495df0a0c8cf867495db14fc572c50f2ab213e2570d4c509f12b76b4890c695af42dc164909a95a73ad404d8ec88a0b145c2824acf8db6510a10fca63043d0f7eab091fa87230e441ef4ac5882a0c44119c23324792b068a88a65033a376a557c35706b20d541ae835b299529965328195155d29968a88df09057425c77180091b7110060868401105509e61398278883b1dd418484348687058c20e834291df189c12f8200907720ec4774a0d8c5a09641004945830a3cc2491ca0d0336299237fd3cd015d03b607680e91245160e2c183ea84bb24c449b825d12891b1e36391a0826f04dc37f4abba3ba5302141c675050619ea55ccae90c462d72557c191032e3772556c2cb01112aae924925a8907131c2414aa9898e1202553c27f0c2611c40104a958a7e135404085b52b3a5374330865f0142564c2c04a938e5619423edc5a70a7e134417584ed0fb616040df80af005e123ca2a95ec8fb722643ed43df84ee0f7a544c44f150f07ac11f4a858baa5512541c38907f52a062278b5694e306fca244a6f8dea1bcc2494a6583123c0a531d421287d295e25d8a4f949e195a49eca4f1279294e1ba8ab894a31cac398923e949f1cbc39b923e949b093417682bc949723d498f4a4189da0bc415e82bf002e007c05792e11069158e1488562944702cc60f4a1381a21514287932910a6216489f87d322d65322507c1ab0b41280e32b86550e46175498e45918b22555a500c2730cde1d024fec1a52969276626a809d28c65732409c85d0f5e214c8a1881291db143c2b3888d10ae4c5427c48dba46a523c2b448bf806e01743119416910b169c29f95d8903345ac3edc8732bd9036685780cf1b1e03649fb8e208a4b42c4291c4e92b52214a06cd0af019e363c00480d91d7512c62d5911281b3033c6c78099010a036485993f71c42026430c93970136429221ec581059e092e39d867a8377011c250807882671a3c83a40d99c423aec0678d8f2dd23ff40618681216a1a2c1a490b680ef009c03b40cf81b23ff42da81332166412414b80cf1d762ceca2d94f6819f12c485280cf1c4200ac0dd9075041702d4a1841bb8266387206cc4b1214a033c7108055037602cc06080d9041506ee25890a5019e147c710413389624bb485240d9887a41d2067c08500aa036426884d509a6133c8588ebb216a42ac067811b85e25042067c0d9099e42ac26990b509aa3aec26890b1095e021425890a523960bac7fe913928e606542da81bf03e61ec43db87bb1f4e06e489f87fb240a056c46282190a0e033c79f81232429036604284b1214a51d47fe824b0b4a16cc85b811b087a41d406c8fa7295e1ec43da8133227e46c479f81bb25c606fc29140d9a8ea3ff406c90b1049616cc85b84b1214a142c85a868128ad046e02a811b0415148e22b8241047e02ec09193ab1d7510f6344868f216a214485941338f6a46c43d8914301b242c4a3a8ffd096242946488c8f01c610f475d81eb0236238405d90750d1e4b0c859411ba8ea3ff406c90b103d613ac12585a50266046c2cd424b81b242c4a3a8ffd23be13c479f886f23121ecca578fa6823742ac290811b296221843d98087295e05dc0b78fa6826742ac01b846701b242c403f853d0a9e3e9ca5781890f621ed43d9945110be1ffc8d8886f296255748ac805b09e22214087865d04e2522a06cd4751ffa01fc25890a51922323c2d395ed23be47a4437886d10e23cfc3d9914310be46c40168087295e10f40bb8fa71d7603740ef93472b8a20648558467006e4a8ca5891592bb655741be85230a4a09c42e581330fb21f6c06c800b04a2092a40cc1df009a44e415c8a00896323b475d84b11c4222fc7fe88db103220b47d38f3f27b206849169075216213442d391e9058e41224e7c4ad2acd22fe45f89cf0fae3cfa45fc4b1117e38824e7c4b11c4223b475d881928ea3e9c268922d216112c64768ebb08e612c2476c9d920ea23b401884d5139e214c42e885722861ebc438809d013e4eaca7b8b3b059e) (ReplayFast.packedGroup 6 0xc1c481460f844a01c4b4a8a511235116e238846f0e66116c35f45f9844a242a2c6c2250efa242a29dc013003a24fc080884e8a3b0d741b4845888b7130c00e871b02e63dd21f1c7690ec626d21bfc6dd06fd089648d822508d611bc22d890e86ff11ac237851c86971d8c3bc89b8861b11c423689bd0c1d089648d8471003e004c2378019003a0d2c038837f0de21c5c11295972a2e1de435f86d31231089648d837f0b1a23fc8c18911022610641a5923b0ade1c5c378830d050e11c423795170d7e1b6c36982252b8224621bfc34b00e2246c48e87632b6624621a5c30d1236007c0098019003a1e0c3c58789123a565c48c862d06fe1b141a595110eca2414484832d14a2247400f801d00260064acb834b098612fc91394f908e211b489585f919c90d2e29d8aa6861b246c00f80130032007448083e316c6185c48e89170bf2184c3ad878b0f12565c48c86c50c421be446988a723b60c3448a890d0c7e33a46758a50861b185c48b891b16c6247400c84bf14025294482834b061a1054a7187430a7602a2309c91b00e21d8c48c87070c8224321f1c901097e0f8c4de86390ce90f8e59c86130716246c00f878307c5184e23884bf08da0c343094b9f8cce2e7a29dc56f0ae614ec488495b914e198c44f46a58d4a256c31689be954f15dc47f49bd8026006425f801d08da0a0c55386748c7b0e14a1d44f588e211bc19584f48c4f1bbc378878e8c37189c30d8621137918ee31e863a8c2719e413d86130c7318e4486461788e211b430b4533898611bc25f846d0a6614dc08f859e8a7711bc236811f0a75246e5b0891a936315d44d84b9f8cca270a4b9c66312e510761bb841c96e30ef44c3441d87fa0ef420e4b6d87fa0ef421a4213840a084a4cbc5a5132d2da61b991c096cf011cae44b65805256b23c2c0d920e9160e3c285828b2314042c846bb89ca1aea5b1c41923192d863918ce696bf0044a184b5d895e50722e1c32d0b851e66194879882f705eca194b4b8996452a2b8d6950ae12d2626d93b094fb12f453e42138132084a59fd6f7250128c60c88a30951f173c547454789ba151a4bec19728d924a6162950c903b07447bd47f188d611bc36b851c8a3711ac237851a81db1fc440e40e781da25f40738928932f2cfc3b48996968f2cfc4c84b4592b201c228ac6dd08d611bc28a4b3f8efa1dac4dc493d8efa24f21f6c3ed22dd2ce625f84152df918a625d8013012d0896314822494af11ac23684a688b71b7428a43e388b60f8c16049bb803e0af2313c9bf0c4e26ea527c6f10e2e48fa31dc47108d618ea047c08f186d25e64d1862d12ad023e038846b097e023c64d94f90d0a32a24b2d355228d023ea8b808e92bb007c160495992b21dac3bd89c492b3265c3b18994927b1dec4da408f8976007c237808e80e7072c9da407188da43cc038902b00e639245e29104841f597c9dd820f25c523f68a1885f2dc91a96310862312b918ee36a85ec8c2f09ec30b45f9922e198c48e407380e612ec00f86550cae1b6c94c873880e712ec009809700e6333c668807120462cfca5681ab127a3d7c7e485d509f24bac42c81c10fa63b7c99995371b6908964ac862d137901ce038846b002601cc84d943124024fdc05a8225201e368476685f91e96187e09492d08bf3069ca338fb4844b01cc84d8013286202d423682250c763b542fc861e8c7701cc84d93f7002650c405a822508da135431d8dab0c3e214c42e885722861ebc43891fd2756083c278463b80e6426c9fb8013286202d4112861f007a318c26184bf10a6217442b880d22861ebc4388dc3283e0cfc10796008c3f12ec98f422580e212ec746931f00e211b480c84c3097e54a44069030828b05144b283bf12f105161dc83b712c104f60df927080e71a2403995170976007c2378c37011f195432b9299237901ce25f807280e312ec0388b3f027a426c0478145016602f45f08be31a46295c75490b705220b1498a9438828b0514038846d011e375c05b8d07027a390471b84cf213612fc706915b0f4e217c344955d26d6393a047c1451c92187c09e909b028a2cfc25d82251496023a112c63b167e01c405e861f044a04f484d84bb1496372231dcb3f097612fcad48853263d187e112813d2136051403884bf08da43ac720910d017a36d48348291087d089609e909b044a158c3449068844b04f484d814500e21a246da80bd1c8104f60a28b3f00e212ec06080bb1c82375c09e931e828b08940a28099167e026c1a6c619186d0c0e9a192f50c3e4ea2145c00704c10896145814521362cfc882822d046a066c112423588ee53f442982fd29e5089659f8145051644141168177044a004c00e850702023d9a116d445010d08960428145013201c4063846f08da04fca8e8235045a0894036801d098612fc2cd801f002600644cd899d129e18942ba819b1ed90a2e23690f2828b2cfc0388013003a11b4145909b028a417c76a939b058e02dc3dc87b51b5620248d894fd052257bc99285070246000c130833301d604147aa41458516426c59f807109763b9c05b830320d231a46328d7d028a293c56b430380e23b9c05b828b213600649a082c71b6a133c34491e91b92482463c428b810a2cfc038846b08da030c05d8d231bca3b547548201806e4d4a0a2c68f026f02249bf94fd26b2)))) (q (q (ReplayFast.packedGroup 6 0x14542e285bf020a1cd40db801f02ea48a41968a50803f00641a18225046217143c5801d00ca10340098515020a1cd40df8225046216fc2d2846d036e07cc0a28ebb215e5124855401980ca10342358013003a11b411c801f01fe006438d8517127e24dc49d891f0da20f2c1b88b6901d620a43d08a5700aa04c41ce892f0a72250200cc01f01fa12ec009801d01fe0064038872d012e213a00cc43900ca007400980ff003e1c6c35386b90d5a08e420e83f30eb611ac28b80e70026006425f846d12b21a145a18635094e1c2433a835b06ae3cec99685c487e705141f990ae887311ac032801d002603fc28b801f01fa08e420e843908b201c407384bf12b21a1c5a18f5d0c6a19d222cc72d142910e600f86910e5601c200fd5170472107421a8b450e6a03f400f8b74869f0894235846d094a129c037864284bb0894235846d0186129a07ec4c3173200740b9871b086a08940b7822b097611c400f801308de11b404b8459087203f491f87330dba1b6c08382bd251a2994187912b069e0974321906c81fb0894261801d02de08ac21c84bb0026025c5cc81730e3610d42d280650e461bcc07e80c500da01bc07f86a501362b0207ec225098600740b7801f01f910e625d8013012e130c00e816f044a007c21c445989862e6400e81730e3610d411c841d168910e607e80c8886b1bbc369923e8473089411c878b0b8905160a289830c8225da1e5c3cb076e24e220ec4bb2a2e045432a440d844a11ac236840580da129a201d6ed1c0d0ff637786d308e211bc35f871b12b90fb677d90ae87c706ac900439f92620c2449d438f85a64e521a5c3e3069627121c0c60f0f2601c21bbc375137226c44aa437586ea254c2b9895086eb15dc2bd89ac86bf11c423786f080d701acac5430d88d611bcb294233844a08c42e241158db6293a07ec0a305790196032899d022a262c3be807101fa1e4408bd6950c7103f608a8065133a262c3be80712d2a12ec238801f002611bc00c801d022e26943ca95170466194431d86d512ae464c35f8377130a1c341de8b6d109621a4394855d0d9626642b0897b0fe203f43124233822e0454032899d13161df4038879509760c241c78956822f545c08a898b00ca26743be80712d2a294208ac065133a0c3408b95170229045e4d380fb061a01944ce8225003e004c00c801d0ed201c43c489a30e6a045c195835506be25ec119845906ea249c1028229045e253c312810d0819045e4d38117070225c417e896687030c3407d8065133a1da403887350f12268c1f6839f071610141c0439f861a01944ce876900e21e241fe4117861a269c032899d0ed201c43c480fb022e0fb41cf83fd92f2140a1f6c47108da196c331912b13410e7e3b480710f12268c202838b08e211bc25f83810e6653e46434381882a268c1128ac508b2249c11483810e02253c469857723b655b208bc30d134e01944ce876900e212fc07d89710cf6199c6438a5081f703ec11241158f06293c03886d30ef2268a07dc3111375019607d83ed13460ff44d3876300e2100c1bd838106ea262c493897b0f16146c03289a51332045c08a899b073e253a201c9a3134e1d8c0388405044a100c4c5831304721e2c1c589a50d821c3c37d88d311aa476c43491f112e2105422c83b50e51100e4d189a70ec601c420284270f1e107446f87a308060ed421a843912f510d61e489668807100c3b18435060e259a202c47108da186431091bf13410ff61f689a301f60ff43c08ce687fb0894038877b13160c4c11c838b23490fb607d839307da26943c3915687db03ec25d8723071f18ec32840fb81f60c365b089a481f70c344d18225003e1e1c03885f9134e1dac4c58239071e03ec20282c2861b255c11286f70c5a0ff4324899f0b1a269418680710ef61d8c4c589a7047210641f694b912f50c363ad87812b7a269c18688d312b626822c6c4bb264d0ff61fe807116c21d8c4d289a70db6545c52743fd87fa262c3c58ce687fb255c316951707fa26943c089a70a07294425f86f329f25bdc67586631341107637d86c50a2a26621fec4270eb61bdc39185030c4e1e3c46f87a3083a261438f84f512f60f345068966844b0ff403882251236242c2c6877b123217e63698a4f06aa47522c6c3fd00e20894485876b12390ff62c6891b0eb61e1c3c085f907fa1be41bd861306561b7c383861b123a100c34d8435076a1cfe528835d2b69186e2f7847108d618642f6861a8d3721248ed884d11ae17e420186f906f60ff43ad86fb0d36198c39f46138b1a246c3c0891d0bf2184c48385f908061be41bd83fd0eb618843b28ab68df3163448d878712310ff62c6891b0f0e0ff448c46f186561b7c35f43fd8df21bc448b83fd0e8617e42c6891b0f0224744838901080651fc3b2c3c912051d0e1fe85f90eb618cc483891512060f2447747078c2617e21fec58d12361e042fc86f30dbe11c4237832b0d7e1c6c1fe870d0eb611b438388d323b624747d2873f29862412383c91b0de61b7c238846f06561afc2fc837b0eb611ac37d86c522f6243a378c58d12361e0437846f98b1a246c3c086190de30c3448b46418792258a31cd51714a10ff620183fd13110fde4b6896f12d225344b5837b07ed183e49e89910ef226522c6c60f0b1a244a30bc997168d183ea8b860e8c27) (q (ReplayFast.packedGroup 6 0xd04049837b206511b60408037099e119c437886d10e2450c42f91b1228e507ca0b94b100ba09cc2058113052a1f2c41987ef116217f42e584b729ba15140ec434da5da404c1cf8fe308da196c30c82f9099e545c26586570caa1754237834d087212ee27895ed0b6611c68048b49201d10e6009803710da21c4ad4840d2362130427486cf0e2e0174143843888df00dc26784792596214c42e885710be1ebc43894172962523402e434d98620d34744446d873e404c26588a30caa17548148e8d11fa214c235c479200d116e437886d10aa450c42f8479201a5b94744409389960d0405a900d01264ca40148f1a88b30dd49944439862e1e0c6ec443590da21c442f91b1117d10762d391de881b00dc8a1885f2a2a591ca0b4405813637f2200d3dd0dfd0ff602a886f10da215442f847924fe505a1fbc53f2bda169c58843f3abda3fd21e5c68920510f0e344900c873f0dc48098ff31fc6133c8ad87a72362217c4388691282e57b427885ef073b483499e902a87031a3c836407b98d6141c26585a10cb205dc03d437f9ff21a3c819437ba5524eba1bbc47906eb23f44294371a0520d7e3448ff286b33fa43448fda81f7004c26386550cae0bac276929f28a6298c38c919f28020dac1ac83650aa203ea1aed45b2bd90d3e395932a869b02d4024434b8a8a3dea1a0c06920250cb60048d5f1ad10cae27496dc8653004c06e802d00410c9e0d095c4861b024471c4307864e0ca43cb427b84f618cc8cf429983a2137c0c493b484b3033c6c74239a6ce1aa2112c7610111084640a8211041a082451541758dc249a20a4c545118905160598148822b0cd4afc8c60820b004ca12410186f2100446340fb83fe1bfa073c195011f47b47bd406589b65614a0f914703924a4a00ed3f1213a0a6414b904080334dbc15e401399ce006404780130dde11ac64e8a508027019425d846b08da03ec00986510c621292009c013137e039c4c9837b01f627043608019011e1d6c25d86510c4e1e3c37388d510d2007427a870d0e3e2dc4394401d81ce006404780fb00ca1e3c25d865108d611b400e84a481f7039c009830701f6264c080832b065a25fc1db89868203004c07d8101136600640478731098611ac25f8a51149e1bd491389c3135e15cc6504101802603ec4df80e713260dec47d8019011e0194235846d0b4a103428a8781125a545c4d589c314a21bd464b825902ea26bc26c865f0d02043c8dc95db297903ee00c80fb011d039e00c808f19ce039c07dc6f30c71039e00c808f19ce1e0c11280e7062208e4a8b825914a1039e00c808f19ce1e0c00989c30e6a1e2c31c8019044a130c23584bf0dea489c28e8ca104520dd200ec01300ca0064047875b08e211bc30c85e70c62464c4df89c112fe261c38983c3158d004e67380130656006404787350e7d004e0738ce700ca004c00e8515081a0412073c34d0032023c25d846b08de039c5f78f4717e2054a073c4bb0cae039c1bf811500ca08944b0896901d654d449040e781ce0194009801d0201039e61b80e7003211ac25d808f17de2fc4237815281cf0c340a280e701f50c36206806484b3006423584bf29f232a20bac01908d6326a08ac1150976195208ac4bb0cae05d400c808f0e6a1cac235846f097e30dca8b91bd022a0d74a7c8ca9189e56d412c8663130105d61a680650032023c25d846b0cae05d431f8ca3194a29420bac4bb0cae545c2f78019011e11ac25f811514a219d40ba895e860f0064047873508d632246458a5084bb072c0ca93b484732e7c4b989748467072c54a41758cc632a20a2c4bb0a2a0c3432841318b4e512208bc4cf067e51542474101881a03fa07dc0fb127d03f63a291bc81f7039c48f80eb126d03a6148943880e348dc0fe401999ce107400c80e901f6185c03840fb81d2006408b40e981d20fbc112822f2a2e03ec22f851d14a103a6074951707f903a60748019083a089426184bf07020d2c03887352a2e294437a922729f214743148311147224d44a589431282199c2b98ce481d30194112846b08da4944032822508d611b42028019083a04040328225098611ac25f801d08da129c59b85150a6602dc2cc8ea51352250c49580fd01d205bc7ab8f4f14e23982090cf27105a3822080c019083a089426184bf02021cac39a8121070208a42cf951714a21bd437994f906ee37ac672894b0cc6251a090d5170869040611284c3003a2e640b9816f0e3608a421a838081fb2cdc491401f9bea38fc0908e2e80330064b688065083a006400f80fd003a10340098515020246cc25d80970dbe130c098834106ba0e141af871b02e614ec427894b12660e7c4a4893907721d9a098c019003a007c032840d0026145408091b3083a03f44ac80710976025c19585a50e460894261847108de0f9c39981730dea1bcc1a785d5026208ac12e83f7060e31fa098caa527522b0207ec019003a007c032840d0026145408091b30976025c36f841d01fa01c49ad895881fb007420680130a2a04048d986df065611c4237846d0f0e265407e898f0dea14dc399835b068103f6492810f12761d6c1128013097e0074080898d0d8a03a4add84f3292e2c9c469820500aa463c22d80cd018a14a4a7c806917f9007e119801907e20cac39f4019803208941188065081a130c00984bf003a) (ReplayFast.packedGroup 6 0x3ff46b18613099e183c6f98fed23d20f0c2d385b30682226a307c6131fe637e434494fd26fe141c2ea86530c36185c307461b949a0104012951701ba40a4b1982f124e20afc943816327e9185e0dc861700da5bfa30bcf750372296a309c2cb058a37ba1acc4cf1fb637b47ef8fdd0ec2067c1168e8323d20d6434885a711363fac3a38fe48c1f3dd4942454da59e4932292d4c508e91016123928c869b10fc0119431017f0d3405f843e8797148ca948d64869b1014065834d07963fbc74285250026309c0119517099652b490093e91e1606ac84d8f7b0b6647e47fa84e9098a152c2a696611fda4bdc53186bf252e101a292c4051d0a3fbc7fc86811fee52b49cb8f0b08b23fb21e5c34d080a0f2c0654505aa7e0b448d1874087970f2c9f493970d1e1a4481a43cb804648040d58f7b02ee52b420283cb27d2141434890188a0b1414267852509e21a44465900f1e3a148c994452590de21b43f2914311e6451c1678525249a173e1cc82be8a4b4db478b45059d12394cb428e948977143c91a88550ad650dc27c43cb89961a24348959f206d0d367f98525080a032c1e58505272e0d343479016869b004c20284cb22ba14149cb85cf00460d34437886d1006450c8a382cf1142480415e8177048e3ff430784bb0a7e169c46d44bb9fca12ec78b460fa72e409a2e7c68f1d21141600984cb22ba008c2e785052006405429f85a711424804788817711d917e628785668a0b004c265915d0a0a0d34437886d100621548a19147059e228415e82470bf2183c7ef8f0f201612ee16284ba8c1f4ca43478f188bf33fec9948f0c869b1a3c1a645058026132c8ae88a10caa1754282885310da57b480484f91e2d141626586550bce1784450914310be56a48a394db2882130416785ef0a420af415f8677003614148c945cf880a3a322ccc24704c116263408e908a4b101406583710a4a3dec20285990b11167e479886c8b334e5c29d458da46a298c03d452586e23dec20285250b133fbc74290750a8a062c0988ff50a7215de5a4909a8a731c9c2d99263167514961b884052026032c74680230a4a48040bb85390a771a3c8134539802600f42658f7b2a2e14e432b86550bbe17541238537186214ec80484e9106a49242b9c54b237914ee2a285a72672236c3df413183a204c2292cf7b0a8a132c9a281770a4a0b1429ccf7b0a7221b4af686911fca2d247f5453991e656a42748fe48a4b3fec32a8a030baa169c29284788a6f50bc23c82ff23a114ce7fc85298d023fda28ec421238e0bda237c5890581103696e92b484fb0b04210827c880b228c202846f0a3d059600993350996514c0b2928e880b1474202840c8a3b103404980b11aba14747bd8a41295a4fa46938c352cc1147600984cb22ba3594af6886f10aa4ca44508d26897f14fc2d3856889770a4cb1d440d8c56024c206446f816210fe0498d62881b35643448d68880b0bc45af82bc873f11e42b485d50e46285a1bdd1352a310d36af6902c8683403c3a3900884b700dc233886d060e21b4236885f0dd6505a100c6f32d65012627680b529f20122084c27f13a1024e04981091fc60e7c80984cf00aa096c1a080c5069a08041bd93af052e1e9c21f8b0f086a1a2c42f840d09d2308427894b10ce615d418d878320610dee32d84cf188230fc23684f12bda16cc8168b4920690806748820128a2131c5ec868b2b3e3a521a6cdfd1b964ebc21a868b2bda1e9c7008dfb0e8e10321a0c25b073e4a7c18fc27f2519096e7f1839f2026096c1bd831f098e0d040708dfd1efe1ecc3428aad206a567c7ff4341899e40cc6ff829728a22c3c0bb818915b23dca18fc37b097e0384202900a84b7404c1cf83411bea40cca2881891ee62e747bd4109a5da0e7c0498fe32026096c32d8619099e01541a680c50a3a204c08485d508f230bc616846d0975042601b8653115a56a408487a700ba0a1c18c831f2b6659921a6c03705d613b494f867b29f217bc303941710c221943d988550f5e017402d828702460c5c237834d0ca511be20c84ed05d6545c3c1871723e61d54200844708de29940438df32652376a237c71725e2549c946425b8c32024c7f1839f2026015423780c50a3a14a4a8b881304b617542f38479186237cc7bf87b3010e52bc7bd94b305c60b2c55187151ff5096e01b865311fa1e9c02e828706320c7c1678b632a2a1f0443194170cc627ec12d8a208a5337fc04d900c8a3b372c04d8e8888df024c7f1839f05f2404c01b83411bea3114623900d06a216cc23790370d2a1754aa288c11ee64004455808705961ec48f1885f113e505a28dc4ab239914562f684f38b9e4a32235c86f10da21c442a91b108f211dc02e82532c69060e0c18810869b17542354093869a3f8c1cf901301261324a8b815909e6195c32a8515087257b428d93af0f4e56a427490248a37310c531902c8a2b545c7488bc1275e298c8d88a3f1d1d140e2ba94b089e713cc814447191fa21b2049c34d1fc60e7c17c9013099e132c049865b0cae195436d85d50bda173494f8201087213c4af685b308e213d6aaf846e84033a441008e8881273f8c809809306f612fc279c0e1204d130e04084cf08ce21bc436887110aa450c42f91b1228e505c5ae866b0ffd12fe819955f20190dee74880e11d25024e7f1839f2026))) (q (ReplayFast.packedGroup 6 0x318cab48307040e20cc46d88870a82149a373ce5b295a228450886e68e7f3a6c791948111423e1a38ccd091142342a365c86f10da215442f84791396123a282c4e90c2e1c22024c4cb016a012497c42f391fa1e9a09ec093027a0bcc36586d10a091be626386250a7a4e5c53183cb28de277492a46d18da238a2365c0930d961be484b871921664fa4396c691222d1c660cb84cb0b6a133ca2e88770ffa55e40df93351dc62c7ca40910f07963f3237cd397099616d483d86f924ae42947628197163e43441e58faf14fe07043e187fb2af11be69f486f18d22435a365c0930b6a133c365906d09561c643969131239a1d0ca2e85eb0a0e13f443788710a3248d48d894ad0ace065c83a915b1b211b2e04992ed1b32413c378907a85e704f404982f30a0a1b2c368d3971c891b2e09e82f31c5114167048e150de233fa179c2f30a0a4e5c39f45b98c563aaa282d07b07fb1a2486a439f9f26228479542f381260bcc37c909685e7024c2da84cf28ba21bc438923523620bcc83d8d85005617a401b93a7080e3cd428395bf11423e72179c86f246a024c2da86d10bd201ea09ec09307fa0e7c2dc94bb10ee1ff443788550b6a28a432d95171c2a38245d98bb1176a3784012847908ee176c2eb85070a1214146e7804109da04f41da86cb05e637a2365d2350b6a133c233817f0a8a190c2b487110f4a23943488728827b3854710813d2af116e604994bb10da217c2da8473094e033450585bf0b8a13a43a386750bde505c67f439f812652ec2da8a2908e6133c1cf93e9295a16e42e285171e4e129c5ac92410de234d21cfc093073e495c26594bb10de215491a886d0b6a28a432d847908ee17542838a170d9600f463195a90a0a13a484a439f812652ec4378855246a16d423984a70e8614f42da8259032e0e7a3a1c4cb0c4a0f0c06584e917910bce06e81a9004258bc1b0916905e64a1c60043fd87fa1cfe84b8689222916e643788550126132ca568023012e54dc0d584770ede3e1473043fd87fa024c2dc8e470d1238522dcd4bb10de2154514873f207e11e479a90990bae18ac75888a10b711cfe31594bb10de215423c84770d12141477247338d1241ba1fec473094e024ca5d886f10da21c442a885f23620ff423c8d850baa00dca0b805d0bde0a1c32243fd812652ec1fe86891b750ff643891b108e600dc9af83fc8e5f10b493d472d8a7a14fca1f909d0de236fa38cd07f0de23672389c2f105791c3e3fe95788e1313a4a7c916107851c1e0cb964b2bd11c0639194148dff04a48d746a580521a9237dc24d16fd1be683686f10d123712378d4bb28b6456a377c2c5066a1c9c1ee46e78996228473986e18a8a236a36fcecb2902451c7d982cf246e228490090a9057e3d240bb842d058a0e64b0d46d190e246c404986d122b61b3a368c871236221bc91a85b5099635c401b93a71e4652b482281971142195c7c3872329bd1b3e3448d9e8d971c8c36283cb0d36398c72c81972bd11b1636285690a7a15141e184e92bd239ea362c19715311ae60cb817f1a891a9635286ad819650c2352d4ad14811a6e5b295e724c916e6a5d886f10aa11dc436885f2286133c2338081290200f46319585228e536ca208307181619ac2dc914e8ce71c8caf44505a97621b442f9143007a318c4ec914729b61414a20464381065132319c4e9098914ee29f86d88127024c809443f972e3dea049c0930a7610fc1a686330c8637e426380271fc60b8415e8655057e195c97b8247049e09fc2ea86770cf2464c20f84e9233a1db43c1831706360a1c037913b15520b2c28385112162305c78646678e5e195a321d0270d0240a210ac31b0632093410a464189d20224ad487b08c7706fca8446398e8e1714a674635a5ee0e7229dcff30a7618ce21f9397012518b62838c171e15004e0098b328c53004c5554627802620d2312c01328a51236009848c8b17004c2c546218026484230bc0130e311316009924888b7004c9b943cb802645721e1c0130989008600980208757141c20343a5874a0bbc15f439d8026567c276945305e257f415f82bd0756093c13f86bf0cfa152c082434180260104276945305e249c497082c3065b09fc33c4093a00e0f0c1ce8341012629d4004832d1fc6186498088570d1621c419f85a50796232c22695450e6a1e5436a8514879713a429196e11d290cb61e1839d0682024c53a80090c2e0cb454885d926021a0422d88531d2657b48a18189205e507c7bd854f16f90cb6340882d1e35024e049832d0c42343404d83cb2602355a310c82d1a4e4a7c17584ed0bde19ec39d87db1aca303cabb8c351ef60cfc8f294ae873b0f0c1a0839d200d186e3ee93a8873b0dc42678ff30ec20894348937f23d21ec481585d50b4a169c42f87352a0640941ce962b25c9185e11686811d250cb6049832d1ad2184e340809a8683401c1a0834d1bf245445ea960486830d04803460fab5216cc436833e86830d0404983c30c1e184c0048a750d02176498093a910ba2f647b987bb2a52148c55690b08c27133c0498d5b0596067c8f4822d0b4e30d46868d65181e0cb2307cd571fba00240cf822d1d050f0e1a68df886b3175445695a886830d341ac80930681036e00d80db2c790d067fe8613068237e480380890f6a215c26791e929fa11e43ac8e8c8683) (q (ReplayFast.packedGroup 6 0xd3422c83f70ac61a2481c45638ac641ea1fbc3f70d8a411481c93e90d224152362c081099e096c27885b30a7241d42dcd3e9213514e647c85d522b60a443d39143228e0b3c17e82bd048e45321fbd517099614dc8298f230caa195c0ce85e10bce14141fb90508a6f0204267825b2bda13c42d988f90baa14dc840881120f914de8ad8291058a1e9c8a68523a286091c4b244599a5e35fc36795170996195432b85e10bce14146cd85a70a7e57b48fc886f0d8a067446d434d88b20d3425a868920ea0ddc34285d52a8a426a25ac4b509964c7c42988572a52450c42f8871283e451ca6d9441067e044c16782730b660af447c9489048e175417e853688b3132c27a84588a37214c99444f5a62a0dda22cc8f90baa11e447a84f5207d0d361a6868908b234aa1a6c34d096b34a46bd93290a4654a46bc434d89964c7c42988572a52450c42f8871283e451ca6d9441067e044c16782730b660af447c9489048e17541628536817f0d3405f851b0a724fdc25a85b8836706cc2d044b5899e122426494610126517401480e3240250c40bb81a7016a21bc24480930b6a13242678467096a020c21a8718896b1a0446d84b50a7a15143d0943f1cfd16e601484cf0912132c900943128c205dc0d380b5012639cc2da945d0a8a2c4228dc539017e0d343c385b90a3621243158eb090931a3c29c451ba95a12247ca80931fce069c347851b1d2e1a0452090428a37133ca2e8871236221bc91a85b509124ebc6a195bf0a0e146a2dcc4cf091221240d6809328ba21c48d888350d1e16e2424c4cb1092508c39f4849a97e133c244873f0166024ca2e8871236220d63479039275e35fa39fc68f1d5510e61709519226a19da1cfc1c1052e2c3a05fc34d0f0e14e405f803d0a721a0426584cf09124fdc6b5809328ba318c4ec948110da06fc347843926da425205fc03d0d02545c26580990052038c2448835240250c4a3081a7017e318ca40884b040e1cfc603839f10923e3a425cd471a9e354c5bd884994c64a8241ac099105300a43bed201035a1ab229cc029010a12243be434d8a72132c6b58489010a049c3c38489099635ac9fb834d099e51744378855260220a4a5686810d1e4fdc2658e970682410a414c4cf28ba21b442f803d13b252046319587037e1a3c345843921362d24820481b85ae206c441413d91ea04f229cc08509123e5409380930a7200a4267945d10de304442a9301105250c405a8d0e905302142448f95024e024c267945d10de21549808c110d1e35b229cd4ad091202147ca8093024e228429c4815969218cc39c4539807a1a0463184cb08e6133ca2e94811822045c6a28d4f0d7213a45a483c31aaa14f429c4279810221bc436825b10aa450c42f847708f2451ca6d850d04f120462748b492b52415484d87a722b51fc62d38ee08fb713a431985050e72180497347a1a9ba190c73d478ba7160ab417a4789aa52203484f47878052021424486190efb3e44093477b89d622ea21ccfa328f2427a08bc03d022e367c7d994bb28be318c43881bf21b646c42a793a728ee3d2208bc5b5007a020451494bb022e5124631886f10da1bac0df81c5039221548a1885f228e510413984391aa634eca3c8dc08d8b1b146a3476f8a9e4d9a3b3c0091c291d963448e468e5f1cbc84d843120e91d669cb8ee28e8721bc380c85513c118e6342909a85770ea415d45a38c72168a1e6c3cb216103d64378877246a1f3c3fe856d01ea0f3410e46e1807a16d437094bb2892045c631886f10da071442a914310be11dc8a394412c4a55d2373c4e9098a1c2208ac2c50229081ea5d886d2286451c42f941704e61bac26794b110e246c4437923528be07140e4803d18c602042da846729ee4eac1838295040e4f2a362d2371b19063e4518e60822b063c08a45d789d253ec913443988ce46bc23b8307278a54fa09ec47708f2456c9de87a6824f04f409384390a834fdc7224439812610e49cb93f71c5110e600493f7297621b421c8dcf007a318c261d5a909d2390a21cd4bb10da217c8a1886f10aa00249fb84cf08ce382437085d708ee2ecc5d88dcf0872391a093c13d024e391409e812709864bb471444c3827a049c267809308e652ec25386cb19fd10e6040803d18c6451cac294db2882453c3358543096d049e04995170996049c02486550baa130c21c86e11736347c8698a63007a318c6df44c3899619542ea809325da1b843628d98824f024c2a0906d0986049c6dc44c3899e517451486e71dc644546dc8cd519ae130a2a0c4cf01261d0c2a0802b0bd21684203865302ee141c3804541914615046cc47438996024c98a86e08d9721c48d8803726be1b2a21cc4cb0caa175437086570db61c8ca8b804929761b1421c886f0b42179491a81770a0a57a477446e1971252ea362c4cb0cae1c8ca8b80490b6a00dca5d886f10e248d48d893a70872396ca5688a10d89049e3a185b5099e119c01b94bb235e21bc4368871025204bc09392352286217c8d894172962017437582890eb216840bb86e1010255a4631830727951b860bb84cb1cca22843708e7c8eb33b247a3946711423ec23a1c06902b24372373c069016a2f7c7b74541899616d42678467006e52ec437886d10e2450c42f91b1282e52c49d386eb0e7e46bc02e812f024e0a24373808113b2) (ReplayFast.packedGroup 6 0x21409384c90d1e0f2c84a406590da020401e8467060e06448a185b501ea04ac03246cf807a1a0426480bf086a4e9c367870127ee35ea380d3f7079635e2367c68120de132434783cb208110d679583cb1e510d3691b83cc84f303c40d1939f01e2068c2d080f103460d3413c868f086a078c901922a84f30d3413c80f10d1e489429bc6811b150d3607881a30b420d321bad14310be1c021a6c53704f21c6402a8099017e2124367834d26520dd485047198a6e015407881a3013202fc9008011057a0b3c8a387c123624bfc38c427984f222c445f80f109960f2c3478435899e10d481c9041182257b221ad55f20fa10d4af648b1916222fe43480f091770a4c44048b184f203c40d192250d1e227c6bf427981e2068c2d0853701e2068c13c80552402004415e82cf228e1f048d892ff0f4241b213cc5370cb603c426583cb00aa081404c80bf10920d3413c95ed213914de078853710d300ac0d192008a6f132c07881a3233621a429b889fa40223e400885d5057a220e23c82cf23a121a63d08d88902702fc38cc34d20d9177e00382648b7309fc21c45398d023ada196c32d0e250fde1a28ac8859b13a423783c2828b0e64a8c40f1828a03c405f8085099e12249fb82cd07ee4b140ac8093024e5174436885f0b721bfc29c45b989124b1404981592a2e4fdc2658d0b16f600f463195870b72354c2c6ca630ca914e66928ef7040e39421fbd3f7099602fc2448efd1a8e1bfc1fb8092859b051426584cf0912151416692c50b42024c0bb858c859b15140a284cb01e202fc26784890a720b340498c190b1b16d4588945c859b186426580c12862307c00885df059a2dd229cc1450996021424483f7024d0b3653c8658828b227c0a280f11f2e00ac6068c7b0a72133c2449431059a350c31580bd1cde024c01e8c630b6a51743408f9f10de16347d142cd981a31ec3408fa3086a23e4af68a631f3d05162678145113e14e424482cd00561c64409884b0125204ea2e948110de1f94971940f037e3ac491890948e3300ac26784890e3235b434090430dfe024c427886914823a5a37fc5b50dfd1c6601584cf09121c6440980928e33132c63d84cf0b6a5174a40886f10e248d43f291b12b7e503c9d785071b0e2e144418d10859b05140688083113e14e40788489059a008c42580230126520438c8eaa859b40e42658d7f052e0b3434582470cae426c39a85de914f16d4049489f8d1e14e2440c19d058a0cd41458880910731ac275949491030b1419a92d48a7314e40a280f1099e220402a907b272e3e84434882a910314e40428489024e051407888491f3a00ac267881390d2204c758486988ce00f4966484f83624802424c7a120fd14e642780f10a723ebc9cb8fcc8a73213c29c80850912049c07888490056204c73c484f828a14e40428489024e03c4427802b109600ac409802b0996034404192ed1a3e4fc41669201048e06c446c484f810a122409393371093021424481270f42367476482b309524fc49d04539810a12240939337109203c429b92ed20da14e46a84849828a00f4267846725991b165a48d7c8c9f4bb483645d7a286217c8a394db05a2172c2fe88ab0c9d14de34480850912049c10287a11b3a41b429b86c4828b03c405f80850912175c0a28093024e213c4248f2f1cae1324a9b4849810a1224424484f899e517443891b1017e1a3c78f93af1a55051605f814510231a3c79a4145a66e02fc79a80f10bae2044a8b86890289204e0599430828b02fc0a286911026456c79348138f4e217ca0b85ef017e3d9499e8f66828b132c6978d391a76342401585e9028a2a2c24386dd0fb5204605f8f03017e3d842a280bf0b4e57b44378871246a46c440880371a5e34e42f48b4a902302fc69a93251e4d175e05f80850912175c049812729021a3c77c45d78bae4cdc408459f8b3e57b2408c03d0d0202fc267868f1e3e3be46958f3b052e459c58787a703a256a42748f368baf4cdc10280f12a2e204c2eb80bf0d123cd22ebc0bf109e57b459d85a50b663d9405f8f6111f2175c5318810909f0204436887104b6450c8d88f1f228e0bfca7b4813817e34d23f7c3e90cb103c6042848901e2049c04980bf099e5174514886f182221549808ef71a5252040118e550e3302c4a184701a83e451ca6d9441081609cc08981d911021fba1fbc0c1183e0fda25ac01111b1063e380915a81e312d401b87190182063c994885d10ae1ebc438805d067e0a1c2d980f128d63f420c7c0c1017e132c0c78813263d1c6625a805508e602fc24487190a2e129c427850f030a284c54681b104b1213e02a8473017e3cd434787a11ec51c6601b805508e61c64994885310ba217c3d788bf00ba1e849f88fa08e33015423980bf1df21a3c3d0884e8d9f02fc3d08f38896b02fc24484b508e6145c06093f708e6129c504850f1a6916e69fb8d4e81e3284c62b80f0896b12d499b85b8896b4cdc25a86cf1a3516e605f8d431a561c64b3085b30b71213e3478f04896b02fc344868f09692136a7095ec909702f4a1848498d1e049a3d0c0850912049c05f834d010a122436781268e031c043d4478796be4ae238ccd2b20ea284c6a146cf81660244511856389960fde5af88d8869b0d3476283f71a3511663448eb087ef3ac44f0885d0f5e456c750434d840a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x425a2ebc2c320f5172e3ff885f2a750b0e34482c3027a43522e1c72b0f1d0b0e34482c30b8604f488a9397268236ea2e1c13d0e6515de0328e46858704f40328764827b04f4161907a8a731ecca3942c3a5da425a09ec13d058614e42bb93411b321a4486b85c32c0e43422e1c2c3027a133c2bb939b00821ec442285a70a7515de161813d209e14e6327934100ca122429c8bab27361ecc43787b722d64e5c66c95ed221e4e3445386f88a7336e45ca86911b7a131c54587230e6a1cc46c787db033e08dc6db4537989a557209ec13d1d8a0b0c09e8ea126821d6468d42c3827a019471480651c2a019472282c308d912d639886508587019416186911c910b0e2769517098e17a4328936729f21d2454987310e6a0bc42f186bf09fa1544203926d00220b0a236c0651b9d11863d88435908a1b621e6d1e52bd909c60328e4480f3004403c413d84e204f484b42d1837e4aea09ec271027a4e5c83d427184e20b441e684cf007a41b49cd87b12286027c167869107ff443c6499116879b0b44138813d007a133c9cb904f27361a443d89143013e0b3c8688c9321ad04462a28b0301a20e6408842d184e2133c2d382d120da0dd616391e885a309c409e803d099e12249cb82d104ba024a168c5a70a7e00f4267904f27360b1c3dc87b10532202442091431f5e027ca0f82cf06020bfc0df89fd214a067caa18507225e3d1419a83d7249e098213cc0651c2909c609e80651c8a01949cb8e28827b04f46c28271027a09e4af6869105a20b1c3208db685a31b146bc427990de1ecc9cd864f1ae109c608b813d807a020432d84cf08ce04f413c8177010e4d0c97a93b50f621ed437582712286217c18391b1013e52c402d840b05fe044c2304279827a019404c80c70cb608f601e84cf09122f14049827905a257b427885a50b6608f484d87b3295e021c1ba819f0f4e41d402d844f2aa50b465e2803d0102133c233886f10da21c412d87b322860c1c8d88c4b29b109e62448bc5012600f4267827905a213c42d2823d0f6652bc0448375060a304a168c86f10e21ecc8d88089060a017213cd5ed0b4e21b48f4914305fa027a09ec65b00ca133c2448127040a04f47018ba3174a11b427895ed0b6615dc70b413d8cb61224093820501ea00f404084cf08ce4bfc148825b0f521e9c58795ed2286217c1ba809f2aba52c40e6864305a2172c2eb85fd0d3e5934457411780ca33fa07ac0651c11025ea9c809681e31a4477340bf827a51c2052c0c1183e01ee060939f2862132c0d184b480cb0194267848900f6029405f80f501e2024ca2e886f10e221548d89301275e228c9fb8d1481e303c405240f5814a0214244812701e3327c07840bf814a01ec03280f1017e02142678489193e024c093945d10de21541e6800904f1029603d806501e2122407a8117014a4894049862b099e5174437885526021cfa052c11701e2133c24480a50122024ca2e886f10e221548d893011069029608b80f10d1e132c68885390796029208bc0f1017e133c2448117244a024ca2e886f10aa18ac1e6ce9b2652395208bc0f1017e133c24481170122024ca2e827984f21bfc5148d7084f334a46088f2281eb03c40428489024e489407a80f1010a1224093809100f6019405f87a11d6a39947648d1f040f4ca4954915a81eb03c40428489024e024403d9225102501ee03280f500f6081c9fb84cf091203c413c809328ba21c48d893af10de48d401584c9240250c40bb80b5079a1a0469043cd8796195c3398d1c84f3068c0609184840f03d403282070c56082e3478eb0840f01eca8b80f50056132403280f1017e133c24488bf0126517443788710f9e200c8d893af040e0f8c3479075032e14dc5c283cb0c4a361c2a88553079a2212103c02b0992283c6888d091176344a052d3af23621a3c43895ed1d6501ee07a802b00ca03c42448207012601ec9fb80bf0416395437f8d0e80f7019407a807b014a1a3c3409042814b495c750407b899e122405f80f1040e024ca2e886d10be21bc91a85b52a2e00ac13c83ff1a1e34a45c08d7b03224e0c2909201286201ec97b91650c4e13ac0528d79057a0afc984801b0a0e170a1ffc6810dfe3caa13cc4cf091202fc07882070126517443792352a2e00ac26482791a1e34a45c083cb0c4a06446bc85510aa64c241e6d40125a509e624480bf01e2081c04986ff0d1e3c7a103c091258a045e3478e9681eb03c4042848910d2049a032c085091209e4049812700ca03c40a88681079a03d49fb811681eb0f34267945d10de215401e868118c603c407a82072602132c1e593f71b350f36267945d10da450c4378855107a1a0404c80f102a202fc1e6811700460ffc98086df21010ffe8298a291e550f36267945d10de215401e868118c603c407a930109960f2c347907c81eb133ca2e886f10aa00f463180f1017e132c1e584352652414202fc3ff02520a5c3d4805f1006177a032c085091209e40938093007a03c405f84cf13b25174631868110da21c442f91b129b6510437585f50d9e081c07a82f9141e0f34380806527ee364a380d3f71a750f3650782f90912024c042812710e246c436782070d02132405f8701079a01964369143228e0724032881b2a7d1c0626493f7079634da07ac489010a049c34080f502571a3c84c40f58912) (ReplayFast.packedGroup 6 0x2184432847700161f143cf810b01ca451ca0f8bb305f5012e32d847300aa545c03284cf0912129c6e786cb017607ac5b984eb0096317c19f82e70b4a4a0c53b912308a22cfc1ca9484846b01946e791cb1c8d084e03280cf022e084c09e8e43010200dc26784672a5211e411a914310be0c1c1169147283e5574a58833f03aa074c37582730af221bc43884b7236219ac02e8741052a0d4a11ac86d2bd908b68a1885f0a06507a109c489019e049c05f80ab08d904f606792ed00ca38a208bc0cf022e09c2098c065019e391208bc13d019e045c24480cf024e02fc098800900ca373c1098e47169213a43078e488427019406181310012373c5da82ab2a2e13d425c84bd2662203416e8c5126524a5490e8de083af0b849984131801201946e781311c8504f606780651c8a033c03286d125da33ea067cbc50912024c05f80cf0156026a09bc3612529043e7c691891e4d033e08780cf0c9d043e82780cf827a2f1405f8489012604dc16580cf021e42cc88781d70f621ecc7bf936d2229075ea5781711f99043e01e84cf053233648598fcd074e27f47b181bf0425033e09b82cb0912024c05f82f9019e08b411a81d704a2043ca57844b02e25b0473e4251ad7e3af20ebcee903ae42c211acd1f2d7e36fa067c22d2bda21bc3d994af046a033c771423585c636420ebc0bb29a104de2448093017e08d404487b310de1ed48d882f9099e3b8c415803700b647a4af681230b4a16cc887911708ae5212087c037059601fc26784670f621ed43d9885f060e46c4437955d2962017402d84f10dd6043c14a828904a216cca448797026e199433184f70a8615140eb42e39a3e2e746a641d78a4e21fc44388370f461fcc41983a1068e075c208425b84f6194a109c19b276904f697682e3017e133c09e821304b613c4af690d10b660bd486b8b4921a904f605f82e306a20b2c09e9473276e1ec48a19147059e4294ab28fae827b02fc171835105961224049813d1b310d462678489011236643d887b3228621bc8a382cf06a257340494351ad86435c2d991e8860b0a1c8a19483062d0bd603f84cf08ce3dfc3d980870ab212dc330865d228e4714aae425b80fe11c412d42e3a5da0b8a067c0bb29a2033a151c4eb05460aa420042e3817e2f1476284890587024c055c0bb17da274416f8017063602ac053844b1842077c8ff423daa72120211ac4cf23d202243d8885f2882450ca0f85750f663dfc88a8641221d08b60048ee2827b2f5c85240f585d608049a540bf817e03d413c413788ce172a07ac0bf207e04f405f813705c617241659075046a02fc09e813705c617241659075045a05dc03280f50132031c84d868528d216cc11e82c31a850b8e09e80bf01ea060463d82e3059641d4758882d1e6a361463f8c7d035e0d4452683a50b4a16cc2d391f521362a2484a42e3830201fca7e80890f621ed43d991b110ae21bc23c8d8518fa1bf207ac13d091203d417186e101250b8e09e80f5017e17241659075046a426ca3485b31f3a0b0e5929448846b551439a85d51842540423c837710a656a43c440f581ea04de244845481eb02fc09e847301ea2b4c9c6909d105a57b479c886f0f662154a5784772c223e8207aceb1016e010463d882d1e6a31fc19182f5055a0a9431f91f714d102fe05f813701e902fe09e81370d121a4411a8065058633fc26780bf22b50b0e03284cf0586341c6eb8e4f22b613b43d3885f2cd90b0e03284cf0aee0b0c3d391b110be21c4af68cff0a6e390a161c06522b633fa11ac689027a122409b81270d22019411a85770262390c5a48e4882630194a948477265204c42838de1225e37a211ac46d016e010403292071c8d04de09e8137046a172209bc691027a1a2416185d7026e0b242448bc5105a024c18282e31afa41cc7548ad71e5a456417887130f520afcab2801b0022215433442e3a0de0b8caa28735089e17545ab95b720d50b8e1718e98826f04dc6bb45d78912115409e84cf058e1724161939b0d2247a42d287b310de1ec442f93410d1257b46dd8d1b1b7a36dc0f5933d0e8e17bc9ed859c8abf233444d42e389da0bc444d8713057e44d400b934e858704f424482c3046a0b8c22acbc5012508d611a822d05fa451c8a1886d0abe0cfa171c13d0d120b8c836951700ca41bc750812118b21e2a161c13d0d120b8c83684cf2a2e12248f485c926fe1a442ea88a701121ec442f913f099e47a4161845520e10b8e267848927360b1c3d887b523d244fc42f88570d22175c45394fd0a0e172426791e90bbe4e242d284cf1de24ca42d38e651dd244bc27487471cfa0b8c33a45df9dde4e342d3911a8baf133c163939b23d21a449bf87b110be44fca8b8489114e17542e484cf23d20b0c22a8ea5271a3b9a22ac4cf23d216942eb8041016e13b43a486bd015653e453b82ad0e061154b3f45d7899e47a42d284cf0fe213a43a3850b0cea39e4171c5ef091e122c000852129d206fc2ce42c39dca4e3412ac5a7222104f603282c31c2a0b0c09e9099058640fc2ef85d7058612245e28093212e08142f4825501c6361417182cb20ea551431c42558bd208142f186852136361412a82e30596551483a425580fe133c23394b30f62425442f88fd2aba095475845e3899e169c8ef8f3484ab197427582550ffd177e2eb82c3272e)) (q (ReplayFast.packedGroup 6 0x155c58f43a185f20e848eb806f1595172e28d8019005650c4900810b007a136c04c82f90096119c24485d709560acc1bb857901962b3485781a3058a172a2ebc02b25ee50c4263804b017a168c2eb83e3079642bc1a285d10b7e0b1419a84111611175e01e84db0096119c2e892cd1f8117460258f568b973c949668f8a8af3213c35645439fc22ea47c5451b8216026417c804b0912150c255851a8a87042c1ca804b0a86168c9cd87b10d1a44148a19147059e324ca0f81bf007a012cad484c10af1172615e8655048e4fca2bcd0ff27724ce480d92bb1f81150e2a18019004e0e54263804b0af242bc0cf808b0f721ed440487d10b460a4c4408f568b47012c83045798a860064013810b072a131c02584892b3e4bdc382906105264e6c3d89143228e0b3c15e82bf2aca091c13f913b0baa1fbc530819b0aef06247804543872a012c29b4019809644040258019072a431c02585428033012c8638489094a0be40258577215e00641598377159a0b148304019809615dc2658489094a008c9a29431017a006445083a10cae23e446c873126dd0e8685782f923ae17141d08b15169e0b1429190688033008ca1880bd268a132c24484a502160be402581b7079615e432b88f90e62175444180188af316fc8eb83a11d4a2d3a2bbc10b0aee008c2bc451b818e146a2bcc4cb2402195432b83e9159d0e760258481073a13a45fd457781320be40258377091212a415989ed019652b44278011246e0af416082cf0732451c3e091b124ce35d46cb8d331a9615662ec87768217012c76b84890215150e9c0906085f7009c26382fa8a6f0b1c83045238b6e406a28dc2b306ee27b2281cec327023a7a27bca7900d913d62d58b1e80a7298c02983c280db1ad42aa86ab0bd9018e012806300da2a3c01044cf8d6a0f0a261c7170f021ce225bc0dd00411206ad4851a88e33a6c72a94131a1d11b60258ed688ab4ca442c916b0fa6214c89f850f2536083c76c83cb1ced1146a0183c2863b135c18e43af9ade41d21d0c3af215d0dde1bb83a11b6110462ab901a875f1cbcb2b8ff087430ddc6c182931ae90e7628794c526510e560258e388723091c3894377a7e2424414b903c81f74a7c08e86f301f50d4e74f80cb058a213c8574351a6a211e21a3c4cb0c4a13b41789517148258cc389839d2aca005c13f86ab0d4e155493885930cf90d062878524867f3ccc83c94131fe10b8e7ad9413203d0aee287931084ab067c6964251848209141c8831a82df1a3c88a4127833e03b60c482e280cb169cb58404b80ca03b47048255009609449d787a7024e03b403284c302dd09560258251275e1e9c09384cf236221c411684f0824f049c0b7804b04a24ebc26787a710be55742f780ed00ca4a7c6e7416f80960944070825480870af415f82bb003609341d7816f165a010c0de42fbac6609e41a0425181da019467f80ed0096019412882fb067e390c5a4868b1c910cfe17d8251007a012c30c848918c6024c11a812684a303b4025806504a20cb63478e1485f703b417d804a824f012c347812685f70194179c6811c8d09e6263863484ab03b42bb42518012373a093c27901db012c24480ed024e51443478bc52b5e067c0c48093207e31647939049074e3e32093c12704aa0944076804b16920b5e3459070824f049c12a804b04a200f40768619091235dc8358c63046a024a15cc85f288214848a1941f037e13a42d1425580961a0412a425184a2049a139c4c707950956076906e83e307c415c85d0827b077ca63412781da012c089c68f207d03b602584cf09121a3c0939451275e0a5c3d391b12286217c438955d29622f14ad781892bda024c12a813d161e451c089840b01da44a209ec05526f20b2c12c84cf275e1e9c42f955d0bde04f494f82d6827b01549bc82cb04b200dc9a98681027a435212ac12700aa012c9bc82cb275e46c443884cf04b213c4a288561052e1a2c244861909561a3c159909b0e6a2baa093c04b04e60bcc24484cf28ea024c3478619024e0b2c3c2825505f652bc3d887b32b5221bc25c84e909e2567c75242fb822e2e5c0618d4c84ab1a0426782551f9e51a486a868b098e567c88c425599be0e9c0b88f6504aa477a179c27304a3094402542e3a16239648c48e7084a3122426794750126186434082f3023a094216bcbdb1cc20e9c73c427380960b8c13941d985ae03b607681d885c71a04347909905c641ec26382fb059641d4acf8af085f7133c8f485a70c824252171c489099e51d4049868f260220b4a3495291e6a3e748c4909484e71224267804b28ea024c34782e304e50bd6244823485e736ec173c0091dc90b8e6c293891d6109ce34782718d024262128c1170186346a11ac0c3022d084e17095190a0a546a09ec4c7275e46c4438868b0f521ecca5795af2bda567c7b8911d23123f62098d59f2161049e01e84cf01121ec4291944e822f0b849469519063609fc220845722e219dc274871f0ea9042e27682f10659033e23189d0817f3ae45e794af296639cc1d38e5a809704c403280cf1c12045c02a8489019e049c05f8065099e084c09e8473009608d42bb84a716921b2cacd833e81cb52acae8404b88e600dc02a820500ca133c2338489009602041bb82f30baa580402e8287052a0a2412984a70c8a17bc47e955d10a6) (q (ReplayFast.packedGroup 6 0xb3c039805f1f8901ce029804b02160c0c00c85cb073a08b420294b30f62131c18f84e901a601ca18fd143228e0b3c244831e880b3d6c7928d331e020a3614b9686845b0e7418180190216014c2e584c700960f2c0398405033652cc3d887b7228645ac8a382cf01a641b4883822d215e0b2c435829b221508b6acf8657045a442a069d4b30f62450c8a382cf0f6e45ac3da91b10336012c24080d3275e0a3485782cb10d636d414dc457108e1722146d59f0cae36d4116c723101d034ea5987bb01a61ec404095db09b600f40cd93b503a614fc8a1914708161ed48d88467060e012c6ba8c5322b24bd4116829b051a17c498194e70f8e1b2438888788903012c6d793af20c510160258f5b1e4a34cc1efc45d05960e865cb90ae80e700f426d804b00e652cc3da91b10742101480f83df220d101602593af0c1d0e866d783df1ac10e7600c85cb091208d40858053007a0204233839d2332021c3d887b5228644fc8a382cf0742100c02f8f7a8807450c9b684808743012c78993b71e010e76181810b00a6131c01e84db00960f2c039839d07be406a1cec4c707960d6602590fe80e7277c78980731eb1017e068924d249e1e6a029c0190606545c263810b007a012c0299091198e3d6c71e93f7258a36c432a901f0252298c905910680a70c0ca8b810b0096177c31c8053258a38e2029c4c7007a136c025805f06b2195402580531e2630ec7bd91f914c64072029c03d09b6012c24480531752352c60a812914c62f2c7e14053898e02645fa8ddf074200ac274805286b3150c792405f898e00f402583cb06b200ac50792010caa42bc0bb85d500be012c6b08f131fc24ebc14b83350f52200c202826480bf00f426d804b073a0e8419a805f1b5e14fc2d581cb27721f043e188631132536c2c085ef0e760b8433b43a19a6609d47ac439d9aea3c949f3906286b3377c67e8df727ce38ea181c10b0132012c1d08303073a100c182804b06b2146c6cb8623275e4132311c04b0f521e9c3d982d1295e3eb228dc04b0a36188c0c48d4b2abe3e2a311c03d00960b443d38853260211e495e8d7485a3450cad4941f09820b4228dd365010d0d6602583591b2e40140ca92f50c464d0a201c39d0742012c2018a75219514567e28299220d100e1ce83030742042c244823508050c7e18f867888070d640259005276e3eb401e8b97215e100c3d891432b524ee427490c888072ab482643598096100c857819f06b1100e20191432b52507c26084e9115a06fc2ea96f927521204ad0440380961ec4429947326023f821cec3030742042c025839d219638f426594ad0c82195432b901f1142175436d88150a350e7618183a10216012c201839d0c82145471346418996518228ac04b19fa557c703439d86060e84085803d09b6012c1ce8e27200a3f9c45081771f5a07040a2c14508190e7620183a102160e7426586550cae1b6c28a451ba87a120601e804b277229fc7e1439d807a012c67e8df7073a1e9c429875288070c0c1d0810b007a012c9fb8e27080637dc703930110a6450cad4941f098213a40df8e3b25764ce46f3440380964fdc713839d10a64c04703439d807a012c8a195a9277213a471d43038742042c04c804b073a0c0c182c09b21950c0e240839d0742042c0258403060a42bc0cf83031b2e4d0c14b904c8607012c41683031a650c16025844b0a363d0c6cb819b29664d0c18287b08a37012c41686428807012c28d882d13be100a28dc51b1e8512061ce83a1021600f402584890902432c7ad94b32c12143c3d887b70baa450c8b59147059e190411a901e8c83066c1ef91071926442c2db8bbb0ad912061ce83a10216122411a8085007a136c0258481285606f42018f43200a52cc1ef93b7276a1ec48648fad037e450c915914700364d52201c08500964ea42ec84028903012c2409005276e18fe5cb8fac8903012c41689df06b3021c9d483590f610e761d0810b009618e41ce90cb1eb638f46d8850f09020b8c27488ad18424e7c88385d50e4605dc29f8524873b012c32090af0c7e0e7403d8e26873b012c3218481033a19149cf8c2103461c8c1ce464599fa557c201463f807a012c31f84cb0caa195c36d88150c8a193e7a18d97200a4f9c86446418c82193c331c1b1273d193e32084cb007a136c02586451e86365c802904d17520a5c7d683c507964322322c04b0c864ca4240885d09d219143d78d61275e3f82322d40d253636ba321cf252abe34ca320c04b1c4e377c2878481097213a4610959f1c761c8c57f8e408c7f389c6ef8cfd281a37da31cc04b0c6b4fdc71c43a182160064025909120f20e846c1955f20790e86025801920f2424408583a10c6a0e5431c90af033e4ea42ec903c8c73012c81e85d926024ea44298189032a450c7cd8ff1164a507a31ac03d0096132c6b58ff1207a4c044299143277229fc84783cb1f350e86025801920f2042c01e84db07423ccc1ca84cb004618d48578a131f36466c1e58ff12536423a31ac84f07c63fc45d48f9a8c1f35d479293d11fc117f626386548beb2e5c73b45e3805a09e22efc0190b97012c846451ba00a4f446cb43a180963ccc41690788033012c88080190216146c01592012862172ca5681ad009642bc2d182c50526406c04c82f90196012c8578177085a0e845a485d7a1fe) (ReplayFast.packedGroup 6 0x96a056c63301590b4639194192dfd092e8b18928845b072c40e41738d1a4412058c0b1009642342d1804b27361ed48d881728163012c84685a30162004c0128019272e0b1c9cd87b1228611b4a0f81bf045a04fcabe936d08da00f40258274845b11b49b68207807a012c80d954b21fd04562eb901a822303740d09376816302c42d1410b908a034a058c01900260094020862109da53e43c5939b0f621edc42287fb0082012c80d889b2c5a06540df818f220a1d1c87f855709ae14ea009c04b211a02c4009801902161744a5987b12286451c167803d00fe012c2338115040e0b1c08892ed1f59081e976904c822b02c4009804b0032042c2e894b30f62450c8a3819b059e1ee442085a3058e55948578335022a2a2c391830107b902c6025908d0162174400994b30f6a46c402585a302e7456c6d641158096431a058c0130ba252cc3d8913f0032012c9cb810b1d8602c44678fac8163012c00c9397027a401402094b30f6221149b480b12191042e009882d0ba102c626b853f0b561b62009c013009604541ca908d003208b4058804b040e042c97690c923f23eb2085c4cb0032012c274863329f20f0c085854b02e5081e00c822d0162132c01e804b0796168c10381a311f248dc2f390af068a0674a9942078132032c32785e9151631ac50785bf0dba42bc1a28335082227fa058c65b009602c463a8c73165e360a058c4cb00960b4405882071a9615140c2828c8163092c02580b1113e06c4857424b807a136c025824b040e352c5d48d6085a3132c1e582d10346227a181c01124010b46287803d0096092c1038daf2b1a3582116c04b1e663c94699822d25da3d0a116c291007a08b208ac01300320e5401185d11096012c011811505ea4e5c01e84db05a23eb45d4900485eb05dc90042d18096132c1688bfb05190b4626584e9078614f4146c50f0cae195439185d515c1045601184cb272e012c91283cb07c642bc0ce811520f2401427a90c8822b012c01183e3215e067426583cb244a00f428781151fe24ff48474115809600f491284cb0796008c1f190af033a143c146850f033a132c47c86570baa1c8c27c8ae110b6216429f88090fa6045480e428d9fc24ff4831418f886616dc10d405f80a619542a885532379014e0d294b68027012c029805f072a063c0098ed70996006402584670c4a168c0858d971f5a41e401b808301a20a4414687a900b204a48dd9004851b0e440054013831e012c0098eaf1d3e081c68c4013899600648dd80128163284c7c5401388e6012c1258013040e0cfa009c4ed29f2132c312850f171e352c6b080d1258e36bc00980b08497012c7f0940b1ae9063e265801900963ccc72f8d330c4a063c7a1810b8bd231ac27e810a831f012c0c78f24845b276c1a8405f80a60064025939700be0e5411692571d8508b6011884b0a1e132c3158bd117a63a2c73b80d1258e3b642748633078602c62a5816480bf397c92b8dde80a7006402580530ba2017c05880911dad02c60258ed70996006402584ed0c4a53e42a885530162042c0b9cc9902cb46f447c410b8bd22a2caa88c6a8163012c0588ff11ac2081c7f040b18996012ca058b8f015b46f432a405f80963734186804b19fa00dc7038e13052203346fb8191025201643d687fb19c63904a058e27098e2a2c39a80ac80a70064025939700be02c40298eaf1b9a3a7c7618e8b0996008c1f1850f079642bc76c8335085a0b14ad387071122223439188090fa2285c2ea811480a700649cb804b0082014c7138df726d238ec26b853f2b4e16ac21a888881a713b40df80a304961602058c13d244a373202fce5f1bbe014e0588164803300640258489021600f418184c72a2e014c02f80d3254217ac2f2817305a208b417a8515098e00f4025828d0532352c9d7845d0f4e0b2c42f8657215e536cacf85ef04250a366d7828d1f850bd67c5829920c50b466c183772d0e3e6a0b9c489098e4a84a8b82f506b2068402582d10f621e9c03980dd005a131c6ba8c552756500c043812302e6067c32b80ff07ce42ba1acc4c7079600f426d804b06b20e74883825d203d0e7626383cb007a136c025839d04ba0f7c6b0439d9b5e407414b819526850d667f0825d20c50bd624484c72542545c26d804b18ee360c1bb940326862e0c5874275a1fe0a647e040d38032042c02f85cb01a60bd411ac04b028a1ec4201901a828b52bca398f7a81a70c0c26383cb0032042c02f85cb091208d401e84db00960d6412e901a80e72ab41d0405f80a60c0ca8b810b007a136c025848900be01cc069822d04ea38f47e29107295a4b140e88f7d028909d626d804b04ea4b146f38cfd1c0e528471d4275807a136c0258275063e136c025839d1ac252847bd439d807a012c9dc87c12362218c9d794db19fa17bca568438863f3f847c581c102fe051213ac4db009636bc7e19063073e4072116c4c72542179401684e929f22bbc3a692b309562aa2069c04b01a6228471e40d3898e0f2c02580d3258a33f470393af05a21e9a069c8a11bee33f470382751c7501ce24480530606017c26392a10032545c08584db009631dc6c1837729ee2c3c53187a7037e423c8a195eb03a23fc47cd94032575017e02586350bbd014e085803d0102012c2338053073a08b420294b30f621ed48a1913f228e)))) (q (q (ReplayFast.packedGroup 6 0x545c473805502ae0a0c84b8f630d22143cb5d8c1706570ae48874283905a20420abc1a5004a04fcabe87df225e03749c781e103ba0cec1e08ccd26920dba093c04f0242045c47382130806049c8278157295e4e6c7cb41578f623ebc83d818911e61a4486882b921ad049e236907f0d220cac86f4121809e045c10981270242055c141834911ce0d64771831d1d410a0e1ac88e71dc63a8425a831c82af084c08b804f024e3b14090c8e700aa004c21c812109aa545c272815720da425c8598fcd19b24e6c348819f0f625aec8a188f3221e16ec6498747059e19d414195050c1606fc4f1859d0dce14c4398844516ad055e08982b10bb2055a090c8e7008e03640cf80870f6a1ecc42b886f14ea030c090868b26022cecaf6921d20e216943bf906a86930ac474c82c91d2d049e08b804f09020d2447383df1dc6129c071912f0a0e11dc42b88712c0a57b409344a7894e20b41588e5487bf239c771804707be129c75084b585960362253cc491caa0e7c72c434991ce011c1a484b5094e1cb484b44b587be03640cf80870f6a1edc3d9885722d621bc0908a55222d0d26285834909aa239c253906d221e0ac42d391e8894f20b4408912f0a0e53f4158811282434c0409044898d1e2bc2240c117042610e621c88e721a611b6347907a8873239c1a490d30d16435a1bdd5ed21a1013e027811711ce0ba2195d4ef2b3d0ba670a81e38d1e3912027c403022e10e40278e4306f60caa027c4e529f2030ca8b82e1251a5464b6e831905d20d2400d824d233a238c8a081e3009d10e6272856f06921066a8c919d2db90d2606183488807030c2258cd287bf009409f8aaf0221095e158903b0592411a0ebc68f2075045e21a801320b2004c08b81d707be38c20ccc3350332095a1efc05507be004c7688619210a4e6c34887b12d760ae4876840313ea3ee2201ccb108050f7e0098ed1056202243d891432a2e186402a8013210a42ac348819f2d760f7c7dc88f321da13a42dd8c930e8e0b3c33a95050c0206fc4f186e70bce12d21efc50b07bd100ea8b805e83af004c08b821303ae420c82b8e2f21ce4e0485d41d78026045c10981d70806416400990ef0bb24c049c093a910ae066c0c488711e623e64af69189210d100e860868f20ed075e71a868f1c21045e06181170186075a1aac68b20bd0ac6165840284274e5c26382130832127c02395d52c06476435d85eb09f6146421c813f06aa0ac4a03445d8d7611068c5940705620d6c29a4439898e580caea849f008e47642f284e514de05d427d86bb004e4e5c0a7813f280e0ac41ad821f0a69106620c84358026438a20cc01304264e5c84284118d1e43ba202c1891f31100e163907487db004c7184213aa2e030c013939707da53e445c821287db030c013939709ca084a1efcaad0f6621bcaf690ec8763062c2cf431b89a213547694213898e0b8494692f70cae0c6c13f824f04261e0c33b42e985d2110418d4037983e00da1cfc19f06390e562748a7d07850d660cf81891ce10a9e153863d26ea101a19fc4c7068a1b942f5946e863b17649be42b98e6a2a02145c50f066a095e14580f2840f154c12b405fa9de017a060c80b112500de26585630346025200cc19d085e1c9c40788430ddd004e00c82070996004ca8b804900964bb415c8ec3006e3a2c06094ad08aa397a060c0132a2e081c024804b006e3a2c9768ec30996195c32a86db0bc2141476c90af032e16ac29f8a02806f004c10393f72a2e01240258d19006e4bb40608ec28573081c26580130cae195436d95170bc2141497693f70096122401e84a7057252b49f486630b7e145c7528b592d22193a15cd2ed0096431c15c82070996004c32b86550db60be4a8b85e10a0a16fc02590af27ee122497684a70c32196c1ac88a1068a145cb488b1b16b22cf475283c90d2e1d6c5a688c12b66235ca9e8b5a8573081c0098489273e068c08a40c18026081c060939f034605dc26594610cae195436d95170bc214142ea804b06a20ae4143946a85732fec1468afb140508d6ac1856c840f081c1ca407380e651cc7f042078026081c5cb8013040e006430c92ed2a2e012c15c8235067e0bac276929f0012080433d8607073e004c00c92ed00960c7486342b98026006430c92ed2a2e012c07a82b9013600f47d68299295e43249b687b0873f1d3c151954708010c7639d804b028a1ec43da88452362215c18e9159050e11e418b85d508321db4329431d97f6352c6b0831d1b5d081e1ca801925da012c10380190c320d640099517067e0e7c1d0c1f327d90e7e17082bd0402546400b824d113649c48ce928705525bea15cc619067d081e02590af06b20e7c0cf906105962c1410387b10a9e0ae21cfc04b215e067c0259061002654641d88019009642bc1658b050f620e7c25c95a8873f0b8432a86570b92179c1438bcd0e710e762d8944a86b3004c244811480fb450403e411585c210e4a8c91352dba1a8408a88ac867f373404d8ec2822b287413d83168163062c6f34013802602c47ca8013022a1a9405841158096423400980b1022a069c9a241158162132c00c811509d20f0c2a5833e822b012c00980b1099635aca5683ed215e012c3158ed70096045219fc4e929f2132ca8b80ac861b236c3fb40b181620e5212dc4ed05e2226c33c95fd0eda) (q (ReplayFast.packedGroup 6 0x1a3c0ba421faa2e002410f9076844b545c712821fa72e0bea0bed389009d05d6af690f4827b013c9b48175027a013c10f828302fa16d4153939b0f621edc3fd822505e258b4ab281bf2af242c2112c8450b6a010411242a791ce39120bec8e70082002470c817d21390a0e980885d10ae1eec438868f28e60024b14421f827a013c02081a7043e4e6c3d887b7108a1fec178962d2aca06fc13ac5b52af242c4112c4d10a75087e09e804f034e004c0208e3309a216bc29f82f12c5a1b64ab281bf113a1c3c70f41a78026002402090872c62069ca398e1082eb013c9b4813d009e0544a8b8041001213b40ba88e722aa12d41128e2b067a087c83f42258d1e41f4707817d89a216bc29f819508c2021a0bac041001213b4009817502fa4e5c7129077217e087e9cd84d1034f16bc29f846082fb545c8448cb31c6a43d486082c70b6a065429f84c7004e11441d5954282eb1864347951700120bec83b413d809e04f42768093096a4da409e809311ce002422e8359204e4c0442e88570f7621c411283f282d30b14846404f84ea05f4473804f2201018e4739100809f05d4011817d05ea41840b485d9009e05d49fb828302fa3b5c7e0908d03824bac1498f57295a42bc16293012cd2214c0018007228644fcad2404f82fa4184141817d02ea055c85784cb079609d4953853d27ee05a447384e5009e17640cb84730b7e43fc2ab8ed7211a072c08b92531eae1fd48bf81a701ba506c0318a9a82eb05f413a88e7220205f4830828302fa05d40ca8e3882eb05a42ec93a902fa38e20b4c17d04ea05a4197821f218d05a60be84fd218e09d4023817502d210e20bac275098e5754023849f23b213945379603009e06e40ba918b2a2e2cc20bac17d215e09d4272849f14de011c8ec84c72c061794aea8027009e4ba4a0380c9054e0c4ca8b865707761c6c0ba44fd82fa09d427cc4e5218e12d602384c702d212d49b3424b849613e2141c04f203605f60be827511ce3b8c141817d27ee082a26bc7f70fea1f948a194ea88db450c89f94ea82fb09d4473846d02fa135ca408fcc89b7132c27e44d784ea0a0c265817d11ce0f2c887846d2b9a136c436417d82fa11b414193f70d1e135a26dc46d0b6a21148a18283099609d495384e509b5135eae6886f10aa4c0481f446d84ea239c027902705064fdc027868f1fe505f613a828302fa545c10f8ec488bb135c805417d89aa0a0c9fb951704ea239c027821f08ba11b483f85b50a2a3ec40e0869121be4fa40be90a68a2b16d44738ca527ee41fc265951709ca05440ab83cb067a429c0e5819724a61fec43995cc89fb4a9c27b957088db09d41419517043e4fdc23644db89aa14f40e5843d887a541222ed517043e239c26d900a843f008c10f845c89eb4fa424444db8046545c26d9007043f139410f44dba7ee135c22ec4cb254e4fdc47380472baa127c27e845d23b1135e3478fec896b580c24f8a6f28050f063458ea8850709d44738283078212d426b94730f6a3a8477188572601135e1418dce896b0a0c0278e8c894f3a0c74883491d1d0f0613a83c10506545c20f8ec487830a0c762951704ea013c21c84a685070f0414182752dd212d225bc025096d12d647395cd10de21545f28e0887830a0c1e0951708721354a3a8e28878309d41e0951711ce107c869868f0d1641ec78390d6894f545c1cf43c185065ba41e0433da1b20cf47e943c1aa2e09d4027839f1c510a0e13a88e7009e0f041418fe31bf2409c34785d91fe64ea45cb95a289035bd4573878e85073f8c1418ffc8873100c13a43c18782013c13a90072a2e107e2728027043f127c537821e87830f0426a804f087237b47f285a72bda47a443787610f66107c7ed44398872013c13a88e7204e0d248124439809e09d41e095170806401a20fcb970289100e2728047098e5754b01849f0bca4764537866702e90f0602783c11bda3f947ee819f07bf0f3404343c1809e09d41e088e707be3ffc1a490b087bf239c14143c1809e09d4a8b9007073f139402384c7004e5754b01849f26ce17ac8ec8a6f09fa500c28c8c3d224a14d40dc835b26ed0d666fd8dfd069347ac98042839bf20a0c813433d898e1144b014275886a013c19e84cb2a2e09d49cb88f90baa179c2f086e70126004c85e8c0321d90cf60098ed1009e1354049947507d909d621a8275002643ba13ac27500261a3c8424275809e545c00993f705c2546410082bd002209fc12791710cee13a461088ad0e3e107c8ce87230e621e0c2f694010eda334c18b806f235214447188a65046e43b2133c5d50d6108d628782352c11084e19e82670a0e49aa0b9c0132109055e01183e2824f52047cc404fa66e013a08bc4f9111e17e2027c04f1dae0d2402781170426049c0ab827511ce05ca13ac4030691055e15c84031c72418447391010bb2423465d8293058e582489d8f570006055c13a4173a20205cc8464349809e42bc08b88e71c72049c880906105070b2c1cf41278426013c86341219e3e0b24790404faa2e045c109804f0242049c2018282865714fca7f428391ce3b8c762882d0506055c75085d9270253349d442839cae4e0472a41278242013c08b82130026049c20188e700aa0a0c1a4906d212e3f349cd869103121ec4b5d88f306550d2608985d90d1e4ea40c48f9c8507) (ReplayFast.packedGroup 6 0x4c07d8109001e16cc17881ce801f013c11384ed0026069c0e6939b0f6e45ac163829109da47a48f18691095e000c89d85d5001e42fcb0390c4801f131c54582190e4606540cd819f031215940498507090e23c40078f511e7a57fc77f41cda0ee421c2638219079610120d3d51700264304659908921ea131c9cd8a6307961edc7de916b264e4c6a084c0fb07da013c03280f509da004c08485b50b66024c3479087213607ac15c850b0abd042634786192a2e004c6389077210e131c9b38a63079614f49508f99128a4c9c98140fb87da019407a84ed002603ec87794f90b4e1344a8b91e9043e51d412b805f012503ee2d384d12a2e1864347841d23d231c483b8f310bc6095a07ad5170026069c08480fb039a03d45bb8092839b0bac87a81cd239616cc136809284034ea48b5886f04cd03ee27682eb0cf6080494f9517002603ec07a8607012616d4a3981950f6e45ac10c90bf181e1d3c86282a30802551c85183a10e4e4c6c7d54219a6ce2a2c29e829e81f7545c00980fb2181069e2689475023a024a084d29f0c320422085c53f0b4e13441758063005e57b490f9133021621b2032c01300ca38c4009804f1b4a069c768939b0f62450c26a869122e60b3c0e7c2a721d9073687a8c9321f9069e1e6939a824f0d7497f4065809e004c7188065034e07340c0809b1b023ab46378f99024e23da0e6c04f002638c40d38065047a3b4432d84d500620864a5781890f621ecc9a193b5227e21bc14a8289039a073cb078b3b0b661a544608caf0f9508f66ca92ed1b51069e03281a70026089c14b823d1d5a5a1c7cc423d80263b4414b93430d1606247df8f071f75089e0098da4834f004c0d384d10b4e0d2411384f1013647a443892ef1d59069e00981a7043d089e6a48b291a2d087eaf6886f0f6652bc10ccfab25da3ef20d3d5ed10de21c43d991b1295e353473a8131852e53da032c01300ca04c40d38ead210e5ba4416809323123cc20d3c013013617649d481950d16024c0d3955f1da6142c76a41a79b4e142c6d541318302054400981311b023ab4637808e82630d2404d406580260194098907704e6421a098c013026242f426383cb25da43d2098c131098e3b046ca81a70062089a098c3cb1b4e3b4c14b93430d16067c09890f880cb004c0328d811d5a41dc018806325da42220bdc03104b9019626880130b4e01940bd91e9034f0b2c5cb90a282f7169c26891e905964bb45cb90ac80cb004c0328ec11b2a04f6018806280cb1864af6886f246a12ac26386570e460194283823c81cf07442d39464811f119401880810b4e57b4a32886f10e211ac0e981d510aa46c423b847929ee142414a828904a6516203cd14325ae324a031c35d22cd013e027862b00f2418409e817b01ce013c03c808f034e018c0ca8391170d069e004908c82f701e471c413d81ce08140478079027a08640bd95171f1641342a2841f270a069c831850720ca3c920bdc13d01ce087c10c8205011e239c03c804f04b6069c865817b21921a34b0390ce834f2ee40d3417b8ade00941638205032a05145fd85ab0f721ec43db9543101244fc3fd8507270a3eb486593d302f60a4c00393ee84b704f410f82c701ce0864102808f00f2013c552808b0f621edc89f916b04b60a0c8638bab083d0a0e0738205011e01e466181a72191096e6128507270a3eb4a078f42843f039c102808f00f2013c0048c7b034e41e210cc08f00f213e209ec0e7040a023c03c8bad034e389a073c079009e039c9c48fe081cf023c4738079009e0104073813d04320b1c9c4901f052617649588f13043e001c12384b71ef618ecb16421f8bb244ea10cd3891bed04f60278079011e4e24a8b81a72009039e00493891fe1023e21a807980f2013c04780e711ce0e02073c07900264162047c009207d01e6027862b009e04f403c8219011e087c473800901ce4e6c3da87b310ae21bc9808b6b27361ed442b93010d22581c88b40e781ce176484b40e7840a039c9d4421f8432023c0278079040a239ca8b81a7043e4e6c3d9886f0d1e573c86c86912c0e437a0d3c41f034d087ea8b8009043e107c83d421f840a545c0d3907a811f023c10c804f00f2087c9cd87b510ae4c0412d42758dc602a212dc8e72712409a10fc04f00124e247f9408f80f2545c027808f271a107c803408f843201e409e804f011e1a3c47395170012087c43e90d2843f069c22e408f91ce00249c380b71ef6051422e808f01ee15143db84c72baa45ac92a421980f2239c027800905d1069e201839e80f3004c027807902fa1a44b0390f282fb00248424079809e05f404983ed043e04f40d3939b0f6e1fec3d88845008213b4009865b0b6a065414182f12c5a226c33c81bf084a086413a812304b61db432987130c6201e2141c1950b6a4e6c3da885726021edc3fd87b1108a44fc87a8fbd09a215240e18bf32b72587caf841a7809e05f40d38092844b1ff4b0f421f809e05f409e821f00260024049822505064e6c3db916b0ff6545c2da81950d1e0bec9cb82f10026300464981bf031e431217dd0c119661be2153cc9321e50a0e049951720ee31c4073802714c616d40a284070f76141c902421f8026013c09e817d0126089410f939b0f622114b1681bf05064e5c44d8fab217e1cec2a284d12c6d0a0e9cd87b310de))) (q (ReplayFast.packedGroup 6 0x349c4338d5a81db2e5c858401d80c600740278d1a81a7114432a40bf80c60194007804f017e034c2d381d91b09034e2728db90c0a19d46c286911b6e1d1c6de40bf801e018c02796811b71018e00e8065009e196c0698619052e02fc06382b304161354018934328ea018c8f1848902160ac42b0873513e102fe0698065003a003c272951729f203b426885a70a7e018c1a4841d2bda51d48f4803110de21c416587b3246a46c4a578087139a05dc09181d5017e131c32b865508a20b4472841d5887e2f62076c0d3052e1864032801d001e1394027865b01da13549a18b0f29ee51d43458177033e06fc3d3810b2286169465382cf0cf2183419080c518ae08fca69831681db019400e800f01da07542d987f11e0e3b9a0eacec5098e1394a7c951703aa52bc32a84511cf1075626384e529f2545c3db916b0cae19543918451263639e20e9d315227503b600784e529f2034c14b861900ca0074a8b93010bb24d4c416885b2752000c4048177032a067c0c482650d160ccc0e980ed24ba1cd439b8e810e2a39a20e9c4a71e0e3a52069c065003a003c27280d309a2169c0e9921b059e53e4078968103aa45cc8a194bc83b313441ba41d5aa2e13c48f4886f058e0ac43d98e85295e017c73741d381a6169c2688065003a003c272804f03b2074c06382b303aa3b8c869909705224e6c4f787b126ce450c65382cf0cf6160c4f341d589e247a443882c725de3ad20e9c4e505f20814771853f0b4e134432d841d2bda54ac4368871228603ec8d88ca703a60754a7b8295051214b20ecc0d300ca409c078c4d128e9034e032801d001e139406982012436214430282cf0cea07640788ca70dd24dea100cee300624d5c84b41d99d8a329c3df87b3273641ea085c4d506ea042a078cee10e8e03c475840d3803a019400784e501a616cc04d81d910a2181433a90d10e8e435a0ecc2e107fd034e007801d00ca034cb40820505f2196c771810b89aa00c4a958b3b10de21b443887b3228646c4a57809d013e53dc086840b05120762069c00f003a013c062968105c2139402786790c1a0c8200ec065001e013c00e80d30216073c29f85a709a2013417c921f00f2225c3d994732945042e29f85a70402013c085853f0b4e13440268d8908c24e6a085c53f0b4e134402683db244201e46b38539112d034e00e853f0b4e13440078065009e196c10080d30d1e0a5c031810b09e200cc01a82b310de21c43d991b1295e27341788099293644e4066822b0452077c56a8ae31812302c1bc82d88403134402684e50c0a19d424d873b0a42524c27840d3801e019400e80d3009e0bc4a4d9139019a077c2d384d123d213c4163886f1e823e82069c53f0b4e134402683db244201e444b87b328e6409a00ec065001e013c069801d0402046c6db4201809a139417583db244219ec89c8dbf1ace164c2da9473032a4d9c3db87b30402367200ec0d3001e0194027821902360bc4027949b2272486c06681bf03be00740e68fd2843301341ed9221043216d42d9902d181e40d210cc4e505d619ec89c81bf009a48841ed910f181e164c0f9936713ba05143db87b30ff645ac43784f1095e4c0c0b9900b17fe437a0b9c2672751034e032800f009e034c0b941cf8d1e36120b9c17302361a3c6c34173a2aa013427282eb244219ec89c81bf084a073c6b285b502e5073e02682eb2272139433d9221181e164c0f99367028a1ed442b93010d1636820b9d5171aca51cc0ca87b10f6a1edc89f88570ff64c0410d8d9b098e4d9c082853d2b3e4c0c8588723077a194495a84511a9d034e0078065009e05cc2da85b301a60bc414b949b2272504406681bf03be3f2c0e6c1890a8a488a069c04d09ca0bac94f92210cf644e42f780d3204a303c2c99367201d05ce0328619001e013c0b982b305e20a5ca4d913928220334115822103be29240c4868f1f3d05ce14b84e505d619ec89c842502e6131c9b3853d0b2649e4acf90b1033e0b2c98191e30e46000c9f9865082e71394175867b2272109494f860d009a487c91082970c32545c02784ad0826547c574859522ea289c18983930f2a2c7439a82cb2161034e14b93010bb24d4c42d885d2752000c01988090f3a1ebc0ca819f04ca18bc0b989cc80f30134175921f01a644e2032c00f00f201947438e4480cb019403c800f009e0cb427282eb021644e433d81cd0c3212b4a8f85951c8507369b385931c8501e600781cd00ca373c03c822700f2073c71480e7024e2e945d1808e80f3373c14b84d5006253dc031868f09121e9c03c8e16839b003c03281cd1c52087c10c823d2d02374a11ec219044f089c01884d51c8a392490d85b3059e5244278422789ca390c72287470c0a19d210cd55f0432374210fc065039a38a426885a709e221b46e78465010200c407383071766023a0e6c1cd001d08663458f071bad07360e681cf90a239120e6c68b1c92131c2729517034f567c084417386e61b1a084c4c729f25b74a8c865508a244d207dc4d52286211421e40f5831623ca032c04f19fd003e009804f07da019407a8227001e03ec416817305224e6c16395ef23c61ee4a7e8123000600bc404850704c20ccc08492092ce9042602780131ea2040c991967481f713442d395ed23d221bc12b82c70f660bc4ab294af1f31003e03283ed01ea) (q (ReplayFast.packedGroup 6 0x4272017c00f009e018ca8b806502ee1394a7c84cb254e540430b86550db61ce41ca8049023600bc0b08d9b1a2a167c6a34161aa2e13940844131822615a2017c5550a021754272847300da486c30282cf093600bc23c88532286545468d411b8996540432a86db2a2e4592089c5b52c71018e007806502ee018a032c4cb012d018ea8b800f09ca53e426592a72a02185c32a86db0e720e5439180490a7a018c07585550a02044c90d88510c0a0b3c24d802f00ca54548a1886d06f5044e00784cb254e545c27294f92a02185c32a86db0e720e54024872300c603ac08484f680cb1fc42b4888d22d646c443991672bda0192075d4f92a2e11442a88b79237a173433c82cf01d61354018809f0f7e1f0491a91b122ce12fc86c40eb9d8e206425f4063aa2e1394a7c84cb254e540430b86550db61ce41ca847300c65a04036406389961954a8b84e529f24a9ca8086db09e62de2030c47910b245ac3918525097e141c287869b1ed2557c731401d841a0402007c00f20c2003c00990e3001e38e4031801d001e013cb408061058e4232030c85109ca181433a921b059e186432d80890f6a46c48468dad00c24c94017849a80c30ed46d680890f721ed441188092362215c8468291264a57bc907830b000600cc01a8379227609840758339104e209446186930eb610a421991750f8e30e41da8dad01121ee43da8823101246c442b805d00c2000c091913b04c20dcc846830b084e03ac7ab8339035e209c11f88c30b0e1a4c3ad85bc81d703ac23b90c680c7003c857801d0c0a486c30c804f0026018c08980c7211a046c1488dac82372ab43dc882305960b3c32d830b085e1a4c46088ab13f217fc2fd82490b8e44ea089d6810039018e743801d803a003c71c401d809e0074159800f06ee018c063908d058e2792031c04f001e00741bb82b300c6131c089804d058e0ac4acf909b240e0bc4ab29271019a50447cd822b0442423c0c485a91491044e031804f003a003c1bb84c705e21722031c063001e431a00ec00f1c72003c0278dad001e018c880829709ca53e4a8b8113059642bc00e811b218e131c2c6411b8236131cacf841882373b0c8648031053218fa00ec4e5253e0bac08e860d0c1644e433d81bf0236073400e411b884a013c3b686530cae570c3538755172e5b3c0ff835b0569044e031800f2202431c26380890f6a46c414b91670006074a00ec2eb227200740f984c71f5901ce2ec943880c7003c027807319fa38f42ec9301052e214c42e913f0f5e018ca7b8dcd009a0bc49039133282203340df81df06a22fec6f380010b9e0582031c00f009e01cc67e8e3d260221648b58853227e216c40482970bb2018caaf8dcc80c72ebc5d684e5009a4a7c17592212266183433d8df7037e1094a09943906a2377c001800104ca53b41998de703e64a1c71d8113215e111c0d480628227065c1ea95e880e7003c02780731b62044c9c08d82822701cc027800f1b621764b048d3317224ea40cf8195031242bc6b083a71a9501ce239800f009e01cc1bb81130236557c2818eae8237424476d939b0f6a46c4a7b411380e6003c880930110ba1eec556939b215e52bc17895651f3501ce00780730226557c980885d0f764a34123956b059652bc2fa90ae8227003c039809a821f1c9c4be8431037e0adc1ec4073809a4884880930110ba1eec039814482171a3c81c40fb8026013c6d240eda10e1a3c87a40d39da604c487a40799f422c6475a40659d8e2144774400f809e003c6bb800f1c12003c0099059001e01e403280ed021d019603c84e5001e545c027806501f615bcaf6886f10da21c43d991432362021ca57819f01a6329ca7b82cf050e0c6433d8317018a115c22583eb26ce4112069d4f91d36034c73640fb801e01e4076906d01f63c1c16b40fb801e41aa076c851209d019627282eb227219ec0df873b01da169c29f806481db0f6c836868b20d6303c00e84c720a901e6007807901da57b4437886d0f6621548a1808708f2067c2ea80fb021641b409995450911042e90d82cf194e3a8207dc0ed2bda21b442284d10b4e14fc02686d881db03b407d810b021f044c836410b89ca181433a8747207e1a4483840fb905a0604a8b904118ba316c75187c90d1e5ba4164906d2a623f9485894af00be3e3a076c04f1d0e41b408d80bf8d1e410203cc00f017e03b483584d10b4e14fcaf6886f10da21c442a8845236211e403c83151d4103b600780bf0c3213944168181009e03b407d80312dd223a465382cf192619e43068321018a042ca57810e821754c43458c6681f702fc78383c081db02fc0268c0f05d6488489c81f3028a2e343db87b322d621bc3458feb0b6a05ca05fc0bf20d90076272801c817f0f6c04d406589a2470c27840638eda0fea00ec2eb0c4a44e42c9867a801f013c03180bf039e02fc0318065001e1394027801d01da0d2429f85a709aa53e4a8b95ed23d221bc43682cb0f6603eca578087037e05dc6a6810b01a7131c069410ba96a3632076c1d501da042c2d98f071b79042e26a9475167647a443782cb0f6652bca598d4d0796153c263810b231234ba076c1d509ca545c6cd84c701da069c63c40ed89aa2cec8f4886f05961ecc07694af1a9d07562ec882d27525ba40cf81891a9a1a2c076854f021646242858d3c8217) (ReplayFast.packedGroup 6 0x12247a987d7218103b6093800f2a2e00bc03080ad099613a41e1853d07964fa4a56804f0cc6012432a865702622bbc04985d50e6e1414254858b0b26173433c85b514162afc187831115722d3c10480ec82e7132c27483c30cae1cdc282860b2b12542a093d51700c204f40078127015b132c27483c30a9653e4056413d801e04c626584e90caa53e45984127801e132c03084e9078618cc0179517009e195c39b87090c1619d42c784ad0925046e244811b20fe1a4486f411b82364ca409388f50d223bc2093d09b2d0a3e8208dce6514963ce2076c0ed206a402c78c85b3022d03b62da8a031d92519c7d84061801e00bc9f494ad0996013c009806118f203b46d38d311b5614fc3458da925da195432b8d950baa1c8c57240ed809e003c01784cb254e03ec29e806101da00ac2d0884f02ee36dcaf6886f246a523c09840eda7d2132c953813302e61a4411340618236003c01793e90996004c03092ed0caa175409e80ed024e05e4adb8691218905e61178ed2824f421c11e8eac81db004c976813d099619549f484ed0c4a288c94e85c1119609ec318908505222ba2031c1290062482a030c11b001e00bc027801300c200ac03180d3868e15e2031c02b109e024c2d081772a2e132c02486570e460c6ca2e886f10e248d48d884bf01a5018608d800f005e4fa4265804f002612a409e82b300c20a440bc8a2301da018c0938ec082f317044658ae8827b52b4a8b84cb0cc6012432a80930baa074c6018ec10396517a08dc00f005e046c01583e3109e4fa426592a7026652b409e868f221e3f347b18179204d04f601583e3109e4fa426592a7026603eca56909b0d16427479c8ff72a1e3e8208dc00f005e4fa426592a7026603ec08d8a2300c604f4129868f024e4362129c68f1d9104f683e8eab027a41fa031c063149619542ea95b70d223bb2031d09b0d163ad403180e72139046e007802f27d2132c9538133009e170408d413389ca181494e411ba7d2232c07d84cb254e0acc129811b026648dc27b413395a2132c32c8af304be2b6c1f8813284a7132c95383b511f2175427b95b7069904ce1f394f481f713949f48418805f00bc09980fa8493067408b4133801e545c0b58132845750042fe4229858a50e20b5c4cb09d20f0c31994f902d504ce082802f001e013c00990ab026608a49768013001e08ac1178127047b31bc636808f20ed08be2659087149642fa115cec11da6276cadb42298566132c114802b045620a428f85a1041608c407685a7045e3ab409e9088845f0a441628ad084570acc0b082298952018414882c5159904ce0178133022908362dc928c8267003c26586550cae1c8c009802f020a42ac450813325da083464f8092841b0c6c0cb85b503a65494af441d39ea21f5c85f41338baa0c6ca8c82e1251a025c38d8343048e09fc0d191ad0cee024c3c187810b6a0c5c099828704ca098c19a83c91cba3d440e58abc8267202443a84f0811f039c0474061a11241dc1a49086805f041400781d3005e1394a8b804f00c200aca1892010bfa032c118822125062cc2030c04f005e003c26581d3079604140d382b300c204cc25688291b0a08341628293159908366ce8d51142634e20e9c00f005e041411481a703a600ac03084cb254e13940279431240211bc41492f7019608c41178221002e0d146c78d85058a083428085550c2e1c84586420d89ca126c1068ab51b6d069e26592a709ca18140d38675002e544a0e9c1d304530414017800f2a2e013c0b28161020a0184017804f0266013c25682b3001e08a40d18173058a22845668a5b033a4e42114c0cb0b7e073c505416589964a9c2a8855309ca53e40b242279b42371c1a48dc2826704cc6c841d9832e067469341739afe36241a48d8680c300bc00784cb254e545c0278061020a05cc31981d9059a3bd41008011240208c4110821fa50605aa10cc5b32135080606581b701290766007802f03ab0414027882882d70e540b54173809e00bc00781d5261e00ac26592a700c2041427281d90402082ca1892012a0211bc11782310c2e46b400b85550a02126c106867b0f260b3c37b817327e20a5c10c417389964a9c23784e5002e540430b85550a02126c106867b059e17bc10082470baa05cc31788b3116e200c3d7826529ee1a3c83a83351cad05ce015920102ee4c3c10c8fcd02e6034477194f1221d086675a8fa11e724f9484e420d8ce244d415f420b81964982100cc6b0c8e285a0ecc04f005e003c01581050ef90756030800f09964a9c0ea81a7002e23620eac06103a7136c00741cf8b4e48320d3c4e50c0a19d424d871d115105ae32a91ad2a01058628f85a10346032a082ca41001d018600784cb034e074c0e7800f09964a9c2a984e529f2545c2a881a7237a00bc0b0806102ee153c0278b790b9a108c33a810503aa1e0c2619201012a003401480cb2a160d14892823f037e05ac1dd90b1075e13445878eb906923af20eac4cb0cad073e00784cb034e073c0e9c6db0cad073e007804f09964a9c2a984e529f2545c2a881a7237a05844e78b78834f23e400741739cca049c7b4416189ca53e4075c4cb08a223e2030c4e529f2003c26592a70aa2154c2a7853d2a2e013c32a95010baa46f436d872316f2273c03080ea82374fc414b907e80c732146418eb5011e))))) (q (q (q (ReplayFast.packedGroup 6 0x59e0b38127001a1a1486a4167801a1a2c342911482cb1a14723414d8d0a444209ec4e12286584c20741339632564ca6a4131840e52da093c619013504861658bc2823716a488441159786442204bc097143e1d8c50d410ba2aa59ca084c2b1024104160cd825481db020c07640fb832a3dca046c775011903de2d9852281eb1bb48a740ed88ca4b6203bc47d00ed034e1168bc71d1502fe2d485b3211d02c62da80f6815b281c3b58a1e812f1de43b48a24809301248574095812a0c0417f8a42812b28f41848a6a811b1d7c3b98b5480db2bf43ae8af480cb1bd4359404f8b864cac3c7402f805e42ba024c19f033a377a017c19f0161004e1828e3c801f134420e400d801a004c0178cad001e132c024804f295a4fa47a686550cae4bb405690eb0baa1c8c85d90e50b522bb2027c049005e00340098cad001e132c02790af020a4bb405690bb21ca14fc036882900ca3d32036c013005e00340828ecf001e132c04b811502ee01b2032c19d05190126017800d0026415c0278da3001e439c14b8049295a48dc1a38ecf00ca00340278013005e368c018800f27d243aca568f4d195a132c3319011032216dc094940500b243943d483cb026248d47db965f217501260068013005e415c0278da321ce0a5c00790af148202547db818b041a420c1598829058a28ec7a689e5066a0124046806121750256009802f001a3b3c0079057009e22847a6819d00da420c0b08049217501b6017800d0026003c4508f4d09960f2c872804f1b4600c404b81a309624042017c00f09964a9c006802f00da4fa40998cbb015901b6007802f2a2e034a030d2f707ed01262ec824a805f013c0068dad001a003c027804906ee00bca56806d20da40f479280951d3e15e4018802b00c10256006800f27d241a4a568f2514463f840c8812919c61eac3fc406d801e00bca56800d009e01241bb806d012a01962bc801100560b041cc80bf29ee1ea43f2885500ca3eb49268f42817f3b6c72f8ec30ab239da04ac00f005e4fa4a56800d009e01241bb82b3009a288c04a8363027a17040a38ea52d8e28b204ac06d009a003c01793e9295a0034027804906ee0acc26592a70e260bc49388011049e0afc0df920109b60d0c3f783e10b2616142f686d5029a3d7c86787e31f9101b60079237005f0034024802f18aa545c857804f001e132c953806d1f16062c52088291d3e3c94068881720c618cc2a5822b14264132036c00d009200bc81e906d001e013c0828e9f006222840b08f2500c30aec826402f801e01b40158105005e0034857804f00920ddc15984cb254e0184105846f006e4bdc2fe8247068a175404a8169229902567578e5f06a6306a036c00f0092545c082802f009e132c953806108de08040088b5f2402088411884db0c66087a030c00f00920752017c049020a00bc007804f02c100be0068105001e132c953854f005e012485780610346013c1bb920100220af4167809500da3b0a04ac03109be53dc3de809e80db3b6c75785d904510196994955f1eb50186027800f0996032c5af816701290126006800f0996545c02480611d3e0194a5693e901f6198c792906907963f840948f8b0b6e0a02032c00f2a2e012400680611d3e00c426584e50cae185ca7c8655254e05ac032906309be02fc03692c5063d02fea0181a3114241347f0929b1e49018600795170092132c00680bf295a03ec33183cb027a01840768fad200a12cc7a140edaabe0b8a05fc00f2a2e132c27286570c2e1954953816b017e042403640bf801e545c032816b001a012426586550cae1b6c27294f9254e013c5bc940303462284305867900c200c416788a1005e137c04f87c1236200c48b382e30c9d0186006800f09963b0c72f84551d1500be76c90c92abe441a006d517001e132c009802f017e0034030906d0caa02b497685d520b656dc8254061a7d20d52006c00f017e4fa4a8b84cb254e00340568132801b03b4017906d001e02fc9f4804f0912132c953853d295a545c33186550cae03ec09881730baa1c8c006920102ee0182076c00f005e545c02480bf09ea41b205fc02f2a2e003c0278013017e35cc82380ed14823a7407a80ad20b503d601884d52bda21b48a180f5013e57ac7c482cf01260af40d1830281db004c01780bf009e35cc007906d14823a7401881d72a2e132c0b5865720b61c8c29f85a72bda318c4378093246a51ec9cf40bf801e02fca8b816a817f003ca8b80bf01a705940d340bf817e003c017906d009e041406981610d1e03b2069c00f0b4205dc27285fd09964a9c29e802f2a2e195c96294f90e46034c2288569036e45ac08d88732b9a573c75140eda0ea410474b83b11f05034e2d385b51fc902fe027800f005e034c83684cb254e14f40828829021602fc2d3868f20ea03b478f411b9fce22847418fe502ee167c7bd40ed833a33b2069c4cb254e14f4a8b804900ca195432b81770baa13dc39188a1034601860308fdf06823c22030d47d08e100bea8b800f0996013c009802f295a4fa403083cb015a049c0698b8b1a6236ac6a485b301da046c01582790af1046eb308d9481db013c009800f09960f2c6a495170cc6012404994811a2d034e093800f2a2e00bc03080ad09960f2c9f4804f002603b408d802b01a5046ea5684cb02f2024c511811a82f3) (ReplayFast.packedGroup 6 0x8047e0820b1eae14dc29f91cf037e02a425c8208841732ec65f8041016e04fc191967924e908060ef8f81245e3d5c25c82010413143c0cd808b25621edc2ea916b2631079602080b7004a04fc19192750c4212948aa84e729362384702827703ca10dc22291770446040c08386a9224e126a103d08d02d63b5c87f90c705a6081c8308fc1058e09aa103d06127361ed442b8477105a141c8978f5683af00340eb9102840330841648735215d075e341910083ab510c32941d38116207c18541b7a10e3cc4b318f98835741e48908ec2834f2fe40454179835e09120b9c6f3093105a6025908482cb34340e18d0a82af012c718414daa3e15fc89c4133808e13fc27d8b670041048625c95d4820f30f40908106826314fc0ca85ab2a8504868c580fe81830304134411baca236b208bc33520c104569619551017101de263960300ee4e12077c6852131034e36185c70c3a177205ac00d222902b6009800d0d161a1400fd2ed2229004e009801f21fd023627093fa80eb05fc2fc93df266501c60ca947322da08d200fc14d002702b42d8807500261d6c00685c100e242bc218801f08be065c393808d10d62d4c265888911261d4442f87fd16aa2d4439e86d30e72185c26680b51dba139c87480d30c5636ca069d4b10af60e7205ac1cb0739023621885b10eb614fc3938b530ea22d5439e95551c7d007e04680ad00ea01c4009875b0b82007c3ad800d09960cdc23290af086216c429f819710d6222405a873d09ba26dc5aa87ff0cc22cd41888a1e816b065c9fb800d1b66034c4518edc803f02b403a8071215e004c05a84dd0e7a16c4006853f032e21ac4448893108a1eec2c081bf039603bc08a96d3003d04560cb886b11261eeca3940ef832e021c6e640b58b62003471f853f032e1c9c981408d815a01d403890af001a02340cb80b527ee365c06988a31d85034e0e595eb27820e7205ac1971c4e21ac44987bb160a4132038c0ad0b6201d40068071011a02d406984cb295a1a1c0998f3281a701d4056801300e20034046875b0b8202d426e873d0b621a1c709853f032a00341958f3325e6225c2be85810a4206fc0e18f9b035249bc51a40b58b620034849853f016a38fc0ca955529fe51cc3918f5d0f6e1fecadc818f1f8e06fca8096f8816b14fc00694ad1eba06444ed8116811b41e434390cc80e3004c3ad80ad0b6201d400680ef011a132ca568337022a1cf426e8071016a558c0bb81ab17f623b446d8f01112e0a82038c73d0eb617042d88071246e034a038c07115850456006929b1eb9023607780130eb6170405685b100ea003408a811b0cfe04840988b93173a2fb43ab8de702fe0232098c5b10eb600340ca8b9317da1d5c046c08d1541048626e95170eb617042d8800d17261d5c04d8baf1c7a373429f81cb158616040fe8897026206a491a95a71bbd046e00685b11c7e14fc0ca947329fe4c0c3db8f5d0e461dd43fd9501043606fc0e196f91f8d04562d8873d0ebe38fc29f955481df004c3ad85c1015a16c403a800d219a1cf426e80ef099652b419b8f4303221f9c55081ab1f5903be00690cd09ba1cf43ad85c10b62389c0ca8b930eae2a840778bed011b0f841f4808d16dd03be713853f1d86072cb0b9472815b004c80d80758d2201d204bd155196d01d6009875b0b8203bc2d6800d0d0a045408d80751c363fe4265809720ea117c397872716a61d445a886d30e72185c273804b2115025e26594ad2a6e3cec3eb8d8a80eb1a1403a81210b5a134403a875b09e2300c43785d5246a055c26580b5115a0cdc04b94292d9a02b20abcb131c4504862d6875b1806175432987511c8e02d4ab183ef0159046e08a86851c5a228c84041158d0a16b408d81211c363adc7fc81cb28ca362c0ab811520e9055ea5681571e761fac7d141218d0a1d6c09086850b5a05940b9816927ee375471181cb022b065c08a897c82e713442d684f110de21b491a91432bd62c4c75f41698b5a364c6828d210862065c265853f03960c3410d416582d205949fb8e4682d313442788c0310da17548a186532bd61c8c6ea9645295a399a0b2cd05099652b469d813383220592090ccdb1bfe311c74993f71852023c7f4411b89a216b47658e2d201a42040e593f71b3e47f43e187fb12fa452485494ad1e9103be3428013001a435426885ad001a03bc07d91e681df16b400680f109a213c4adb80ef10de17543d9957110ce051208ac88b10d503be9098f1a8033002484a401380321a1c00940bd83123e2a009c0bd002602ac84640bf8176314468140bd8d0a00660b58691003100de006906e8033004c00680ab2131004e006801301de00648848687211d006600c868700320454077801320f202fc29f811b20ea00dc47c80bd0baa20a41248f3282373abc60f80bd1b0604ccb2c4019822a03bc009800d219a424c833800d023642bc00c8f951eb9046e00694ad246e046a08ac1150d0e004c077903d1c263abc09090af18ee545c02f8b291f3504560778013001a424c76e8e3f20ce00349cd87b1058e332c6648115215e017c4fa8fc682cf0034772414d801a0532077c0130d0a0034348909880bf017c0774013814a004a08dc11b1dba3f1c4eb8f5c82cb14fc4764013802638e4009800d02c9004e0b4812702ce05ac33f801282d700348814169a18e)) (q (ReplayFast.packedGroup 6 0x4b14264809d2042228423f868100623d8c9f3910e83cb1a0478c409d813a056601592f70992138c9b384c50a9611bc00b824f00ca1afa04ec1cf0062134c278886d2286502404e40f182b2033c07881e503e22f6434080c51d1a3b8c96181bd028e4ecc73041f181e205640f280c525da07c4043819f04b107c626987b1228645cc16781e9842a0af20f3c24f057905660ac81e5a5da35020eecb792575056607892ed02b207563408ee282b334fc26384d30d0209641658aad0f62450c8b98685059e0a6c88b40f1a5da1a1434084c72b3e445a067d2ed00961a04877401f80be007c006811d019e03c40ac8e4681e3139c8aa95172052075407894730f6a46c43dd81950b6a444488a9475240a141c83789cd0252105caa041d581e21274a8f91110bd214ac08a8652823b003405b40cf823a033a053c2df13a2005c05340cfa55602da00fc05f019e059c0068e47003e41bc0d5c03109aa459c14b87a723c64d0c8a182cb031245cc85a81a51f9d05c6888911501724b0c2838c171ec9033e96280cf022e52040b340cf819e00347e740cf819e059c30f8117801a40a2067c00d11423d9202fcd9900be029402f88a3200e017c0678ec529023eba067c8a3200e22847628f450062012c0c88129280a42f406790d0800b14fc00240cf8996408202fc05f1c5102fe06781fa80bf366402f817109a6045c05f904f214a2ab43d887b523621a148a18ec521ae329c22b81aa822f05c405584d3017f51d4803405f9b32545c05f817109a6017c10294730d0a03143d89143227e3b141218ca7059e5b24ab28fb480bf401c2258ec503aa52bc342805f0e6a045c7d7405f9956017c7da41d588961ec43da91432362329c0d5c2cf062e0a1ca7b41a5859e55920b8c00d21a902fea8b817109a651d416183e5017e401a0b8c04b02e251cc0ca87b1227e00348618b9d2da62fb47d981bf2c1905c6025800d21864aac806416faa2e55941d482c10036093412782f716fe0da41ab842116465a3c25e873717ba19620b5c4cb11f2195c2ea872329ae11d20a5c04103e607c425b412189c607d435b4117834a541a081c1bf250503be24f8047242e5ad41c3812081bf138c26240bd8a8a0624a7294ae8153134c75b409589a20772037d145252100be04a802f00de00340774095a11a01be0178691005e1a1c0b540398d121a3c777402f805e00e4006820d213500e6037802f2a2e003405481690072082a045c681212d01be054802f2a2e01bc0b78039808e138c03285bb007101be0eb802fa66e00bc846403989421adc08b925e805f38e401c80a9005e01bc0c4820680df00bc0bb85bb0e6a113c3ca806f272e2a0a037c02f0e6a16ec22787910e961e540bb814b1f5201bc0b8819b0aee138c012813f047e079c53d838902061b5c06f406fa71a05c4006806f058e02f2037c18903c900e688280a9271a01bc01c81e1272e00340458edd0d063b6a045c00d22065a2c104403980de02a401c808b271a00342dd87351f52113c3ca879102e2138c3a280951e86545c7d694b303d21ec40df86532a0244fc36a859b249a14ac1cc91bd03a9025639a8add0fba48ca045cadd271a003404387b10f6a450c42b81ab150a11d2037c0a900721cd42dd844f0f221d2c006938d027e06bc0bc823f037e16542cb808b008e125424d806f2b2a0252045d0e31dae418416381a6807342bc054938d0072022c0f082c902d63d5cb4c87b122863b5c104d3970411022e0548039215e4e340458ed6822f14c42958603043d022e00691030592022c3d887b522861f448af800115ba3d5c08b80f2843f1824222834f0ae100e605490af001a4e3409f8039272e131c10f84e3242e501cb059602843f42bc0b582c91dae022c3d891430413448434190e6807300e486340498856082201cc2c90092022c3dc800d22061ec489f914310464e346608181059214342848cbd1dae0b4c270915f25223de4000803b0072192c326930b0d4655bc215906104130a3c1854049a3123f02017c02f231201220d5d0cd035642ea0bcc13f02f1081e0b88fc883d352cc3d89143227e4b8c7e392911ced07967e38fb7071e39da054d3370151075e0068689016f012c87840a9816e02a49cb800d0416012c9cb81d703c210420ebd397001a04fc0eb868f00961a2487d40b7816e42320f0c4c7004e4e5c24f95d52c0617ac099851883af131c9cb849f2baa580ca0380470a2217948938499079e0dac22040b781524e5c0eb40a98152385405480b7022300343b240b79c7202a6054811103c207a483d90952a2e079402080b718fe484c79a813f2cee49d20f4c0a9001a04440f0804b2a2e079434490f083cb010405b84a122aa07a20f0c11101520034105800d1682079410381e104110836344911883bb13545df411181520774106909520f6545c63f8eb10a7e169c0b494ff008e128479a88a5004a04fc0888b291f39044602f8110841b0774054800d041709c484b41dd815200340ee8689222108264168f6083bb02a400681dd07f9081e344868f21b9080634790d283bb02a4006820703ba0786344820083bb1a2409f80250096337c77290f120de06ec9cd82a50f6227d47e78f810fbe07840ee8436840f02a40b7c00d02dd08069098f6482df1a240b740a9a11a43fc86381d7040e441402080b70a7e) (q (ReplayFast.packedGroup 6 0x21bc42a84790baa04e409ed2350a8a5782091c4d30096048c3a1945c82471dc4091809282731a0473e40ff817e003c01880a501fe04e40a4902f01ce57b47bd886f10e221548d89329027a3c6a0a4c03114625204ae68c631faa21bc43888dd1ed504e600781390e86573209cc03108ca04e4812413d8052578a07fc00f017e029407f8149027a40a20a4c8a1205252047e7413d94623d92091c4e301f5042e26a8545097603b43df86612a2903fe00780bf014a042c69f804b2abe03fc2658123281a1a142879329012640d442c84e322d64084acf8f7d08b5048e0f28f532902408478240ff88ca03fc4f0410baa2e003c05f80a509aa27844298857228621c48fe95cd09e206fc04985a509c64a0c07d40ff80621354040885310ae450c43891fd2a2a57340df866128f20d2c3ff40fb8996131447c85730c4d02fe0068123001e11cca8b813d01f603fc08580bf0096024c87d81952752176482e410b81fe03ec025810b255643ec87b834920b9042eaeb90f081ff03ec269947501fe05bc04940ff81f6012c05d92ab2d7e03fc43787b3295e02747dc40ff80961a040ba40fb905a012c07f809701563d9407d8093032a51d4b0293a9112a141c2ea816481f703fc05584730216004c08c808728e603ec817903702832a14adb41198f6621bcaf69110821703fc055804b012e052207fc82d0096026423984d328ea02ac04987710292004c0a082df2da62fb44e88a4d0216058c08c801105520c5c1c68453070603fc78e414189a651d404981451ef61ecc0c4886f275257b42ea90312da62fb4aa2814082930b7cb698bed149a07cc0fc93dd0546551c7ba91ff0c3504f6091800f027a0524723416f88e602fa0b2c4eb05be2fb44e88a4d0036005c0088653015e0d0c50c93dc8293134c0258df91c6216d4518945d1bc221bc91a885508f217540a484731c86004c72495451c42194c0cb8672829337e40a495770ca637a4391854502fe15a20a4c5f72da62fb40a0d1ff0ca504f60558123801e048c09e8ee50136557c837413d9c8e048e00781230c26055a091c00f0c26003c09184d308ca373c6fc8bb3010200c42da8a3128ba517ca95886f10da07140978855228611dca8a8509059e0b543cc829c8247545c09141398a7e57b409e886c8247373c5d88e091766557c0478e451c861a147248457176a048c42a847708f24ca428385d51bc24f5c2e9834f0ca5048e01887a90f7e53dc6029514822b06fc0919522821313446e040d387ca4352065c6f502e5007e990926f0e6a0fe2007c00f1b0a003c0b4801f001e41ea00fc00f003e0034065820a80f31eec03c40cb893a547c26380b90bd213ec08a86508153065c0c58f7a814f2a1c0a0813924ed01e60438e14803f00340078079003e032c28f4079801e3ac4007801f0056545c987884f20ea01e405383b102b2034a053cfa30d023e8203cc161003f003403c801f1c2a05143d891431d623e747f9808d2131007e7588e15014e007c84a40a7815201e40bd8533258618b405c4079801a3ac40538079021217a405c92c3098e425427193670a96554432841099c2a022c85081ab208501e670a853f0b4e042475b8e6f295e06243d887b7228645ac3408079255a159a084c03105323e8c3408fa1258602e48cb8ef8814f003405340a989aa02a2053c4c72042029c84a40d3a13e1a0484e40a78b4e14fc05392c3017205bc28390751c2a305c0cf81092a85029e26380a70292034c83a41498a7e169c0cf948f2605029e70d86811c3102760ef80a680bf012c6d2400f80be003c04e8129801a36ea08fc1d91ab6064469641038b6a358a078c22d02c9034e1d4805313fa0b042608591002e4f3a051c1c10291027634092ed1b71007e271876e801f017c00f809d1146017c00f809d019e545c06980cf013a003c95581292da5003e067809d001e545c2739155290e040a007d517019e0274955865b023e03c40a392ab098e4bb45ce8aa5036a028c89c8311001d03c6273804d098e4bb407896d303e22e4c0ff40f1a2aa06a40789187280655c208fc0cf013a4aac32d811f25562384094c1bf25da04a208fc4e7009a3814470802d2c7e00840788275023e06ca078c1a903de139c026922d065203c40d9d51f0936127423140d3a556034cb6981bf02521274a8f811f198a18248aa80b9036613ec15493dd0a6904a63408f631c8a409c2da8129234d028e273804d0cb6073c2df89d5014629b40f881ff06ca1094550866f03aa2a720f8c36b023e126c0eac4cf0c2106ce24e80b90bd229cc3244107a90e4d9a007c1cf0b7e28dc1088681205a37f40078f188207131c262841704724aca069c02d183a034a078c02d22f2144429a40d3ada60b7c95580f11eea06e4269865b01a627440fc802d09ce01348aa801b049a118cabf8401093616442958a190a2611ec31440d3805a139c02680d3004230f4b1f811913e6126a069c5bf039e00b4273804d1192118c24d8a9d09e245e4083886f0a0e11f49f083890f66221454d8a2b153e021c6fd812f01a503c6026832922aa5b4c126824f250e03c40b18bec81e3037401693632566286204ec0cf01e2027498781d4813b545c06780f1261e02749628a0f036600ac264847f2b3e4bdc2e281f109c6189c2a5851918d65084081945e83e35024a2f409da61e) (ReplayFast.packedGroup 6 0x1ee27393670a7a003400d800f0d121a3c85c906d2b1e067c3d9886f00f657b488d407b898e003400d800f05f2504481082cf00f63f5a044c05100df006c100800e80a3006c007806f00a20444344800d0c3205c2037c00d07f9016e00d8689001d01462719367258602e4545854b2aa100cea9081c100dd006e02886890066006c08184d309e221bc42a89e100b601460198128802f005c02882c108360af202dc68900b500ce04e8033023900de2658786806700dc01980a7011202a404e80ff099652b400680af001a1a4417e86e92b3e3bca057cea71e5623d499440a9813a029c019800d216a0034162906e814f022404e8033014e23e400685d508f223d40748ea6814f00dc07f4089811202742738037001a391c05384ef095e132c00686272a02280c39181772ab63f9c2879540814f00344ed847910ae21c4a2e90288113027401b808f01fd017627380b300b900de019803703ad020e3448166806f00cc0418689001a060401b882d19ba1f247724083813a020c0198089006f0b1c01b4089801a04640444083809a021401982f9001a020c06688e12de606fc34481450f6e1fec7e795a3205207342da83090435020e04e808500660be4a0882cf001a020c163906e810720b41028181001a02243d8808319ba44fc8c48fcf20de06242a282912bde4d5ca5581d3039a00d4080409d8d1200ca041c82d1ec901ee16480870f6244fc3dc880905224d5c0e98003000209841db815e80f32114041405b803600cc02d405f83e6238202dc00d1b76134c6b1947519fd006e019801b00bd007e00f87350902551200dc01b00b6198c00680331b76003c02d92ab006602c200dc00d001e00cc02d8079003601ec6b188a31142047c45084cb0b6a012c0539021013a34c2053c5b5014e59ec0b540a78b6a11940538233013a3422053cd37013b143c0b540838a7e4cec9f1407b803601e402d8033001e003467f807b001a020c0538cf91b260654269809c814f0b7c4e880170ef6029c2698108814f020c0cb809d810616d4278886f0f66021c67f408399ee356c049819f2da607cc054401b806601e402d800f0036029c451809d08ca00342658113192a02ec0418d4f1aa6342c46d959c8107325408984cb001a020c06380ae8107132c08980bb192a020c00680950cae236c39187bf112e15a4444913f0ffe090c32f96431a3902ee64a8d0d1ef6359447980af8cae22245fb40a7813a06e405380c503fa27240788d651a9e070468e40a7813a00345f68399014d02a667b83df1ac9029e053886f022657b4b2e84f0814f1ecc3f2808719ea34045f98cf6813b02a435c8d5a8037016c00d80790066228c6b18d4d2902346a00dc07900b600cc0078f750372003400d8d4d00f633c4a408cf680f7184c69096e91ad1006e23984eb05be2fb44e88a4d0036005c00880af03f207dc1d991ff13d2186c67a80a722f6286203cc05b00f6016c019800f017602fc072809d00f102fe03c800d273a02fa03cc0e7001a02ac03c40e799fe00346dd804b0c2655346d240e599fe003404d80e50d02067c6c940e5810e184c3d98c8d1b8102fe8c48cff020a02fa063cd2111e6370203ccd4d00f2031c678859f1a01031e04386130f6234844fa8dc08177003c01980bb00b502feb0286132cf502ee0068dbb017602c63098cfe814f33e45098cf280f306240c58cf880b73614019c00f017e00cc02d80a70162003403c874309e1029e02d80bf001e029c7f98a311e69029e02d8033017e00a435684cb09d60034313854b2132012ca8b86850d02426c0538c7102a64222053d15502a6425a047c0b31446029a02dc05b040a00cc05f800f08ca003403c80c71f2a0394040803101ce023c994885310ba215c8a183070f5e21c48fe9515275653dcaf6826f081604b40928c8122f9023e79b8be917ce023c78f40e7806201e4073909f1e6e4ca407688530cc22342072ceb3109a395a063c04b016602446118a23036e029e273805d891a238202dc0330996003402580bf001e016c0b490991d6200c441490211e6a3e740c2810a80b7553c8424033817e00cc70a800d1fe65924a3a4033817e003c02d8033213611cc009405b817e385405f80330432003c02d800d2c91016e41684f110de3cd43d99189295e3e72019c0bf001e00cc70a805d00b501e626984d1213d01760a0909480b741d40cf8087079a4252019c0bf1c2a00cc03c80bf001e20b40b49411089e16ec0f592832a2e3cd40d780a6806702fc83a856f00f202640068205001e38540c0882d033e021cb0293a918fa426479a87b10d9a14242699189227e3e743408f790c96193441787a510f21f643f6805b000200cca74930b0736076a02dc545010e1ed442b91b10f6244fc02e805b052a039203cc0bf001e031c03c8eb11c2a060484a8c7d011e40fa03cc5bb00f2081475890751c2a0604416819f18fa296203cc44f08e63ac408a8177035e490423b807910b9045612081150489048e340906e81ff003472340bf817e228c00680bf001e545c07f8123012a052409e84cb273e198c0bb81a302ca169c29f95b719da175409c8e5082cb42c47318a131cf50526320813d8e8657b4a2e8e8e8247048c772413989e204f44374123814a048c7468a311cc1048e26580a50052228490081770246134c2c485b528ba)))) (q (q (ReplayFast.packedGroup 6 0x18dc20a808880bb003400c8039009e009c025805c804f008c013805b003216d40068195010e1edc8b582351ec9017604b805c804f009c006801921a9016e009800f05f200bc00c8116804700640118038809f006408e40398032016a009c019001a426400c8013001a01ba00cc68900ca01f403d8039001e014c02784a12a3e148426985b50032119403f947300f21ec200cc019001e014c02784a100720104065805d00e100660078019007101c60078039001201f42da806500f601c479a407d801e00e4004802f06bd01ee3448027001e01ec01c404f8d12012c007817d00731a24032804f00fa00e2027c04f00ca134c0098027010651d474440838ade014c0098027001e00bc06182ab015a51ac766404f8d12004c7588065009e01f60938052809f012c0298013004e2f3c7638ec10d0a3b34344804f1d550176029800f09ce1adca8b805c80cb003c032862b0d12003c3b3806580261164009800f27ee373a029c00d00a644540298065001a003c004812a80df0b9c0074023801a008c723406580a6016e009816680a71a24029402185824c3401040538026003c02a8681105500e60098eb0804718ac00740138106009c03280130072003488c805300fa072c29f803900b616d400780ff0996008c037800d2402567c0bb90b511b61fdcabc407d80ca00e4006911080cb00e4a8b800d001e01f408e804709c6019407d8e4680fb016c01c806f0d1e02d202dc083001e4fdc07f803980b601f43448053007211941199094807301f4344803880b7026403e8053040a022c04280c90d121a0426a9517004e003c84b819528e605a43d88c7f228644fc1218f9d0a9e048402d924113a5022e344807d2a2e003c0458e1502d2011c27184a1019603ea045c07d0d12022a03ec07d01075ba4029407d801e4fdc029807d08ca020c1198e428107003c9fb8157008e1a1434084e300ca39140278e4880fb003c9fb86810da101be0069098809f003c155804700de01f4027405b811e2c8a029c00d00b60dc4041805b001a014c04a90290d0a40ac049800f008e128406582ab00de01f40278089204a3c545ea8c16812b014c041805b1fc6003404a90330d1617649809037275221740bb87bb155a400439a844d2a0e051204ac05b08fd022600784a1008e545c01288a5277e06ea027c00f05561284023951709c61adc24b85310a56180c45a836f0e06192407e804e80df0934037407d88860b7418b405380a6016e0418099001e00bc04486190136020c044800d00b6009c007802f0186012ca8b8685012a4314655807d26610256007802f0556030ca354089812a0274044800f005e030c26a80992a2e003404d93010d16176442b93a910e205dc27885a52232115ca35969504a1022604a80990d02022204ec00d024641b204ac027001a034a047c1bf034a5412044c00f013600ba041c083001a40a4007808927ee020c1af40899bf2020e041800f005e4fdc00682f3011e003c013802f27ee004c0618088811f003c2a0802e80fb0b7416d84a100f9020e007802f27ee003472386810d0a003c01793f70186020c044c2ab28d63922041c00f005e4fdc0619517176e4afc726405d8a62017203dc00920f501be30482db0509016e01390d480a7009c8034039804e41ea00ac0c3089608ec0d7813f03da0054ab94027801a009a00ac015026d009e01c8027019d011602983a92806154400b401f803e16f201cc0b7004f003c0139397008a01ec1bf800f004e4e5c03d80450d1214a2013c06f001e127c01393971192003c9c2850700ee4e5c022807b00de009c064805b05ea00e4442909e8073025401c868f2392446a02dc00f093e131c94585eb0bca0114a8b80470196009c9c2939700ee01ec06481330d7e01bc02d86890d0a426c3958c2080b7127c8e69131008e485c24a960b00b501ee007806f2a2e01b624f84c7251617ac2f28077270a011c0659397004e04cc03686bf2d6a462c90c830f26260afa037c00f093e011c27184950a56545c06584c703c213142414045801e127c02380cb004e00bc9e195170186011491c927306ce0d94077887b224e4a5c242406d88c64e4c43d405d80a229ea02dd18b243101460fc82ef2271003e007805b0239003e007805b0251006e265902102b1005e26382c10cb20044aa88406801f0144a8b805d0036003c00b82f910520034037802b02c215e40ac86890d1e00e485c911b1ede060c7eb40178036003c17c8829261e132c00b806d2b3e006c378800e80db132c006868911f2195c82990db21523d242ea872305220b140ce8335018212fa00bc01b001e0be4987800d002e132c271862700ca01ea02ec05122aa023c2738627149a0134265800d2a2e006c00782f900ba4fc4159808301d600ac97b80890d6a16fc0e7861115a2126c28085350aaa0d6c38686170e421c743858af715be2be40368af5078e10248c886c1107502262739155020d020e037805d8106006c007930f09ce189c8aa84cb001a1a4434488f90cae438486d85e70bc21cd42d395ed16f2017485488771f6608948064083a61e139c31391550996003400d807b8a96054c1e990d480a3014403d801b001e0444018868f26ae41b203dc051011201ec00d81e3001d01ee03d801b0106003a03dc4e726ce006c007807b001a1a44a8087351681) (q (ReplayFast.packedGroup 6 0x2e01592ed001500ae416807c8017014c00580312966012c3da91b122cd00960068078804755ec3df400b8072003403c882d00fa00bc01180c3001a01dc027803d08ce4e5c029808f2a2e038c040804501260344ac388610fca15340054023a72e014c01780c3001a01dc02785f301c60254025833f066a0b2c5858a970c29007e00f843a8043064402e401d895a28ca00bc0230096005c451800f002e01e400e8069009e004ca3987b1227e01340ca82df17da5b4c1cc81bf256a024c5ce877b02c602542df85570596297a00ec0ab002f005c007862b002e003c012802b0096007400980192a2e023c900802102ee0b1404a94ad246e01ec04e8093005a020c2ab940f03864962010c017001e009400e9517011e2934010802d89d6041a010c04b003200e414880130b7e155c0104025802e003c315807d0096007400984cb003200e401282c5012a52b491b807b012601d407b959f00e1009603e80250096006401c8291003a00d427584cb2a2e023c3138a4d0a96054c0164035807201f40398052805b012c00c80390522004c03885c501ee0082012c04b003200e4148801d002616fc2ab8a4d00420b1404a94ad246e01ec03a8092804327dc56882b300d60abc30c8a2f07160e4c1c280bb162e2cac5848433085a294a00ec019005e288c059809118460254025807b058a0cd403080370012145c9b88b06802f012c00e802509d6006403c93670a9e005c01680190026024c0c480850072033401081b5028e02744e3401789d64d9c2a780930a96023ca8b94210a7a0064163802f0072008403d8b030732005a010c2910312571c3da91b10041009600c801d00f20094016d397014d00960258085004a033400c82c7002616fc2ab89f6804b012c017803900320b1c00e939b0f721ed440487d1004a01ec0cd802d01262c8404a833500ae4d5a016c07b003200bc01c8291058e131c0a8802d048e004489d85d5090e22b40a7928926cd00b69cd87b1227e49149264025803200e49cd87b523620a4400e8079004300b40538c1d22b2013a00ec079003a00d40258019002601f404282c727361ec43da87b7227e1f448b5819500be009401080a6804b004c03e80090a2e01ec05a80930a9e07cc59181bd14b9008600982c700fa4e6c3dc819500821a1c03887b110be44fc4049517011e00940a5803f012602542a283a501a6293401080b7048e0094069954506de175409d8212807f052c0498013032a15bc03e80852a2e023c03783b50372014402784d91ef2192c3268cc10cba123c245803f01e9014601284eb00a21adc2978a7a80bf004c0ca801927361edc3fd87b50fa21ec489f87b910460b1c0429517011e00e406693410522317c027941111c2017c1679277037e024c185818f266615140ae8427085a01c403d8399012a1cd419d83f4806b006400e801300fa012c03c939b0f6e45ac3fd807f010611943d885470f72202441182c700de01942ab95a70a7e065409893e32aaa01ec28685090c9620c435188eb0fc200d410d821d01ca070c0e38039026a024c02084b706fa0dcc2cc4035886610b4394401d809601f4232807901be020c0178039003201fc163939b05221ee43d887b510124f8c3e8801d01262c840ef8095033e030403d865f064e06849908a66803b020c03e846500fe4e6c3d893e30c961edc8b587b50fa2151c3dc880905220b1c29f806f00ca062400e800900f6019c05e856b017e473c06885db0b5215d439484692bc9007603e939b0f72208c041846500fe1ec49f180e500de0194071829126ae57bc0e680350039039614882c70cc20c2a06fc079003201f40178039009607ac2759517011e4d04163939b0522013c3dc87b52272208c42b82cf26020c2c0298687084e0bb403885bb01ca13141e1854b237a037c32840e5897a278c2cd87450a5614c48de857101bf174c99540dba0d60a647c640cba12a0a647ce405d82fe0172063d36113d60b3c0df81e703b902260638088819303740d4836104060ea406495c50d5e093c92184210195034e0a18703055a0cec2248396819f0ea4ab2827d2969032e94a84b6819303740d483a9040628141b6836902d9031e0e095aa81370ea40d482030582004406e88672aca0eb40d483a90aa20b740b695c505820db434e401f898e545c00f406180564bb404d82b300c103060ce828a817f0b2c0cc401d821a0072024c2c5009101d62a280748177038c04e4043abe6010a05cc197021d02de19880da816b143c107406d8bd6144c478401f81be01b200ac1af089600940618015003e05e2058c13f01864ba2057c4a32d3d02261168088815b00c4148935c81530ed410281c115622aec58040a78d06014a004c00915b90276004811a813700241bb409780122fea04ac009215d024e0048fc0811f002465f408b80121a62044c0092039020e00490fe80fb0024863407b80123d5a03cc009220501c6004910480df002465c4065801232f202ec0091e01016e0048d4a80a70024880404f8012438a025c00920c100e60048dac804f0024792402380123b5a00cc0092119004e004901a801f38e4004c00f0072002401780230032014c006805b0b6a012c04b8013009e1284662951f0c121484013819528e61ec4422805d0b7e4444268853f046e0534348857d0e46446439d878d0f22) (ReplayFast.packedGroup 5 0x6403d9237012603440e08bbd227a4a42002d3ff01c2009a000c025000a008c000807b0072002c00c92c10f7e1ecca57947301264624009400b8016024c0028039006201bc032802509c252bc0c493b50f660704015400b85f2001401c803100de0194000807b004a138401180850132153c06e9189018a004c54b809b012a064ca3993b50f721ec43db884122861fec8b982cf05aa012c16580b900160c8409780f90c3222f40454005804a00b432d800100f600cc03e8005002a030c058804f015e014c2f98a970c2a27e200ac08f2a2e012c1658014800b00cc03e800100f6196c01680990026001400f804f00960b2c9db80950136024a00fc08f003d0016009803300fa023c000807b09c2196c0168085013201b49cb8053032a564400287b90f621edc0418841228644fc42f87fb0486024c00f80dd0192153c02780d9007a17cc8a381a70172124416781bf00e21484021401faa2e007a019c033005a02640938053011e000403d84e10cb600b40258035002654843d89143227e090a01ad517260221743dd8187002b005404a4033806600f401a805325f6012a01ac02d0132049a019c04f08e600b40008047006601ec0478093006a00140094035aa2e030c7c092a5243900ce01680012a2e01ec047809301064624522801301b2012c090819305960c74029402d8002003403d80792a2e023c017801900260b4c019809300960b1c9cd8683071e1ec4029804f22860484a238082805700c400087a90f7e54ba011c0390056008c976807c804700ac03e8025004601b4041804b00a60a5c0479517006213848b383c5161e1e9c00981d12286031c049402b804600c4012802b005a032c27082d302aa0b1c01880da805b00ac01284e10cb600b496082d30f7e05543d9808702ee0b1c1648099019e4122016c0190057020c0158b29012500ae01582050302019404783a7012a067c172402b804a1384016802b09c24b7c0e58012805b0264a0495a325bd00ae17c8099033e026c3c24023800201ea002d4730f6221148a184e10009002e01887b10f6a450c8d89173285a0162000c00b0026028c049802300fa47ec3db916b2b4e020c2a780e300121ed43e887b12286003403c84e1031a00ac04f80a1000206fc0798b23012a0cd4025402b8016004c05180930046038c0048517031a02141679565009602540de82cb14b9008e0718023007200ac0f0804e8057008c01c939700a6003403c803d29661ec442f924a800b16ac29f81cb000a19b4a23402380460154006800b01c6004c03c809d003202b402540238046003403c84e122e60b3c00580850132015406292ed03d1))) (q (ReplayFast.packedGroup 4 0x4c0038039012600c417c802509c215140e084d708da10349e3897d10020c941cd80d50caa17541318295052e0a24045801f1181001e001802909964fdca568095114248040bb9317048e093c0099517004a1384003856f00ca023c0378093007215140e084d708da00c4046897d100210349e387c100e20e6c1df83b901ae03544318655042e195c2ea86db025e1cac13286bf0512152c4198627110e138c2939441009d001e01284e1012e0224003914308da47f402d4007810622243fa85ab04360f44af44003800622840038095004a00641698003001a026404984cb1fce06b4009804b085a070416280a90a3a2acc37d88d8800f52b4001c01900960044005809500260b14012807b000e1f543e688092286457c0018014800f0cd42168197058a009416984e1000e20044038805228644fc41f882122be4a44ac2824307ba0f5c024803b03921c9419283a31072007e03287ca800f0b1400f80070029007e19a842d032e0b14265802501e60054001915f0f7e20f41ee855b0aba236a00ac9db18c100460178011006200e2008c04b003200948af87bf10061f3c017800b012a0b1403d8039066a0a4403080c100f9002e0058013005e06c491b8019001a026442785a100224e9403d80390096145c049829100120614523400b804a) (q (ReplayFast.packedGroup 2 0xa004c00700f50016008800300124fe40058013246e001ca8b8025003600e40298005009d0046001800927f2004c003807b0106018c01c400980064fdc00380130016051c04e851700120072005c013000e4bb400193f7007201eca06807c800f012c001802909964fdca568095114248040bb9317048e) (ReplayFast.packedGroup 1 0x1001a005a000c001001e000c052801300120014003802509c2008400580110a8a03440e0815b0fd21f0c8fe803880230014049400ba7ee)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37395 : (runProg 6 (evenMask 217) (s37395,get4 s37395 0) p37395).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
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
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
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
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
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
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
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
  have Z830 := (m.sepC 16 (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z852 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z884 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z888 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z890 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z938 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1079 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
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
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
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
  have Z1366 := (m.upC 26 0 [27, 58] (by decide))
  have Z1371 := (m.upC 26 0 [30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [18, 10] (by decide))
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
  have Z1392 := (m.upC 26 1 [10, 58] (by decide))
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
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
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
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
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
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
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
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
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
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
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
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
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
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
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
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3954 := (m.poolC true [50] [4, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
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
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4669 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 50] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 41, 50] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 50, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 50, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [24, 58] 0 1 (by decide))
  have Z5894 := (m.poolC false [15] [24, 58] 0 1 (by decide))
  have Z5961 := (m.poolC false [3, 9] [24] 0 0 (by decide))
  have Z5965 := (m.poolC false [3, 12] [24] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [58] 0 1 (by decide))
  have Z5969 := (m.poolC false [3, 15] [24] 0 0 (by decide))
  have Z5973 := (m.poolC false [3, 17] [24] 0 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [58] 0 1 (by decide))
  have Z5981 := (m.poolC false [3, 23] [24] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5985 := (m.poolC false [3, 29] [24] 0 0 (by decide))
  have Z5993 := (m.poolC false [3, 34] [24] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5997 := (m.poolC false [3, 39] [24] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6001 := (m.poolC false [3, 43] [24] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [24] 1 0 (by decide))
  have Z6009 := (m.poolC false [3, 46] [24] 0 0 (by decide))
  have Z6013 := (m.poolC false [3, 51] [24] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6021 := (m.poolC false [3, 54] [24] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [58] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6053 := (m.poolC false [5, 23] [24] 0 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [58] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6073 := (m.poolC false [5, 43] [24] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 43] [58] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [58] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6101 := (m.poolC false [6, 9] [24] 0 0 (by decide))
  have Z6105 := (m.poolC false [6, 12] [24] 0 0 (by decide))
  have Z6108 := (m.poolC false [6, 12] [58] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [58] 0 1 (by decide))
  have Z6113 := (m.poolC false [6, 17] [24] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [58] 0 1 (by decide))
  have Z6125 := (m.poolC false [6, 29] [24] 0 0 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 29] [58] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [58] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6141 := (m.poolC false [6, 43] [24] 0 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [24] 1 0 (by decide))
  have Z6143 := (m.poolC false [6, 43] [58] 0 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [58] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 51] [58] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 54] [58] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [58] 0 1 (by decide))
  have Z6175 := (m.poolC false [9, 15] [58] 0 0 (by decide))
  have Z6185 := (m.poolC false [9, 23] [24] 0 0 (by decide))
  have Z6187 := (m.poolC false [9, 23] [58] 0 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [58] 0 1 (by decide))
  have Z6189 := (m.poolC false [9, 29] [24] 0 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [58] 0 1 (by decide))
  have Z6201 := (m.poolC false [9, 39] [24] 0 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6205 := (m.poolC false [9, 43] [24] 0 0 (by decide))
  have Z6207 := (m.poolC false [9, 43] [58] 0 0 (by decide))
  have Z6217 := (m.poolC false [9, 51] [24] 0 0 (by decide))
  have Z6228 := (m.poolC false [9, 54] [58] 0 1 (by decide))
  have Z6229 := (m.poolC false [9, 63] [24] 0 0 (by decide))
  have Z6233 := (m.poolC false [12, 15] [24] 0 0 (by decide))
  have Z6237 := (m.poolC false [12, 17] [24] 0 0 (by decide))
  have Z6239 := (m.poolC false [12, 17] [58] 0 0 (by decide))
  have Z6240 := (m.poolC false [12, 17] [58] 0 1 (by decide))
  have Z6245 := (m.poolC false [12, 23] [24] 0 0 (by decide))
  have Z6247 := (m.poolC false [12, 23] [58] 0 0 (by decide))
  have Z6248 := (m.poolC false [12, 23] [58] 0 1 (by decide))
  have Z6249 := (m.poolC false [12, 29] [24] 0 0 (by decide))
  have Z6261 := (m.poolC false [12, 39] [24] 0 0 (by decide))
  have Z6263 := (m.poolC false [12, 39] [58] 0 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6265 := (m.poolC false [12, 43] [24] 0 0 (by decide))
  have Z6276 := (m.poolC false [12, 46] [58] 0 1 (by decide))
  have Z6277 := (m.poolC false [12, 51] [24] 0 0 (by decide))
  have Z6285 := (m.poolC false [12, 54] [24] 0 0 (by decide))
  have Z6289 := (m.poolC false [12, 63] [24] 0 0 (by decide))
  have Z6293 := (m.poolC false [15, 17] [24] 0 0 (by decide))
  have Z6295 := (m.poolC false [15, 17] [58] 0 0 (by decide))
  have Z6301 := (m.poolC false [15, 23] [24] 0 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6305 := (m.poolC false [15, 29] [24] 0 0 (by decide))
  have Z6308 := (m.poolC false [15, 29] [58] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [24] 0 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [58] 0 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6317 := (m.poolC false [15, 39] [24] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6319 := (m.poolC false [15, 39] [58] 0 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6321 := (m.poolC false [15, 43] [24] 0 0 (by decide))
  have Z6333 := (m.poolC false [15, 51] [24] 0 0 (by decide))
  have Z6335 := (m.poolC false [15, 51] [58] 0 0 (by decide))
  have Z6336 := (m.poolC false [15, 51] [58] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 54] [24] 0 0 (by decide))
  have Z6343 := (m.poolC false [15, 54] [58] 0 0 (by decide))
  have Z6345 := (m.poolC false [15, 63] [24] 0 0 (by decide))
  have Z6355 := (m.poolC false [17, 23] [58] 0 0 (by decide))
  have Z6359 := (m.poolC false [17, 29] [58] 0 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 39] [24] 0 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [58] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6373 := (m.poolC false [17, 43] [24] 0 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [58] 0 1 (by decide))
  have Z6383 := (m.poolC false [17, 46] [58] 0 0 (by decide))
  have Z6384 := (m.poolC false [17, 46] [58] 0 1 (by decide))
  have Z6385 := (m.poolC false [17, 51] [24] 0 0 (by decide))
  have Z6388 := (m.poolC false [17, 51] [58] 0 1 (by decide))
  have Z6393 := (m.poolC false [17, 54] [24] 0 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6399 := (m.poolC false [17, 63] [58] 0 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [58] 0 1 (by decide))
  have Z6449 := (m.poolC false [23, 29] [24] 0 0 (by decide))
  have Z6457 := (m.poolC false [23, 34] [24] 0 0 (by decide))
  have Z6459 := (m.poolC false [23, 34] [58] 0 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6461 := (m.poolC false [23, 39] [24] 0 0 (by decide))
  have Z6463 := (m.poolC false [23, 39] [58] 0 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6465 := (m.poolC false [23, 43] [24] 0 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [24] 1 0 (by decide))
  have Z6467 := (m.poolC false [23, 43] [58] 0 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [58] 0 1 (by decide))
  have Z6475 := (m.poolC false [23, 46] [58] 0 0 (by decide))
  have Z6477 := (m.poolC false [23, 51] [24] 0 0 (by decide))
  have Z6479 := (m.poolC false [23, 51] [58] 0 0 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6501 := (m.poolC false [29, 39] [24] 0 0 (by decide))
  have Z6505 := (m.poolC false [29, 43] [24] 0 0 (by decide))
  have Z6507 := (m.poolC false [29, 43] [58] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 51] [58] 0 1 (by decide))
  have Z6525 := (m.poolC false [29, 54] [24] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [24] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [58] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 43] [58] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [58] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6593 := (m.poolC false [34, 54] [24] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6601 := (m.poolC false [39, 43] [24] 0 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [24] 1 0 (by decide))
  have Z6603 := (m.poolC false [39, 43] [58] 0 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [58] 0 1 (by decide))
  have Z6609 := (m.poolC false [39, 46] [24] 0 0 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6625 := (m.poolC false [39, 63] [24] 0 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6633 := (m.poolC false [43, 46] [24] 0 0 (by decide))
  have Z6637 := (m.poolC false [43, 51] [24] 0 0 (by decide))
  have Z6639 := (m.poolC false [43, 51] [58] 0 0 (by decide))
  have Z6640 := (m.poolC false [43, 51] [58] 0 1 (by decide))
  have Z6645 := (m.poolC false [43, 54] [24] 0 0 (by decide))
  have Z6647 := (m.poolC false [43, 54] [58] 0 0 (by decide))
  have Z6648 := (m.poolC false [43, 54] [58] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [58] 0 1 (by decide))
  have Z6676 := (m.poolC false [46, 51] [58] 0 1 (by decide))
  have Z6684 := (m.poolC false [46, 54] [58] 0 1 (by decide))
  have Z6688 := (m.poolC false [46, 63] [58] 0 1 (by decide))
  have Z6694 := (m.poolC false [51, 54] [24] 1 0 (by decide))
  have Z6696 := (m.poolC false [51, 54] [58] 0 1 (by decide))
  have Z6697 := (m.poolC false [51, 63] [24] 0 0 (by decide))
  have Z6712 := (m.poolC false [54, 63] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 54, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 43, 54] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  intro h2 h8 h36 h38 h44 h46 h56 h82 h85 h86 h104 h108 h118
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u1 := Z1
  have u65 := Z2
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u110 := (R u46 Z2329 46)
  have u117 := (R u118 (R u101 (R u85 Z2736 85) 101) 118)
  have u54 := (R u118 Z2753 118)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have good : Claims4 f s37395 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3488,Z7442,(R u1 Z9 1)⟩,⟨Z774,(R Z4842 u8 8),Z774,Z774⟩,⟨(R u27 Z1559 27),Z6233,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2621,Z6945,Z2621,Z2621⟩⟩,⟨⟨(R u37 (R u1 Z207 1) 37),Z3719,Z7650,(R u37 (R u1 Z207 1) 37)⟩,⟨(R u91 Z979 91),(R Z5128 u36 36),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1760,Z6475,Z1760,Z1760⟩,⟨(R u56 Z2865 56),Z7067,(R u56 Z2865 56),(R u56 Z2865 56)⟩⟩,⟨⟨Z507,(R Z3988 u8 8),(R (R (R Z7799 u44 44) u104 104) u108 108),Z507⟩,⟨(R u56 Z1210 56),(R Z5420 u86 86),(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨(R u121 Z2102 121),Z6726,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R Z3077 u44 44),(R Z7180 u104 104),(R Z3077 u44 44),(R Z3077 u44 44)⟩⟩,⟨⟨Z676,Z4468,Z676,Z676⟩,⟨(R u27 Z1404 27),(R Z5976 u82 82),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2406,Z6820,Z2406,Z2406⟩,⟨Z3293,Z7306,Z3293,Z3293⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3547,(R Z7466 u104 104),(R (R u65 Z34 65) u69 69)⟩,⟨Z805,(R Z4893 u8 8),Z805,Z805⟩,⟨(R u91 Z1596 91),(R Z6293 u82 82),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u56 Z2652 56),(R (R Z6985 u44 44) u108 108),(R u56 Z2652 56),(R u56 Z2652 56)⟩⟩,⟨⟨(R Z324 u8 8),Z3776,Z7683,(R Z324 u8 8)⟩,⟨Z1021,Z5177,Z1021,Z1021⟩,⟨Z1854,Z6552,Z1854,Z1854⟩,⟨(R u57 Z2926 57),(R (R (R Z7088 u44 44) u82 82) u108 108),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z560,(R Z4064 u86 86),Z560,Z560⟩,⟨Z1254,(R Z5478 u86 86),Z1254,Z1254⟩,⟨Z2170,Z6746,Z2170,Z2170⟩,⟨(R u121 Z3150 121),(R Z7204 u82 82),(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨Z698,(R Z4572 u36 36),Z698,Z698⟩,⟨(R Z1472 u21 21),Z6044,(R Z1472 u21 21),(R Z1472 u21 21)⟩,⟨Z2433,Z6847,Z2433,Z2433⟩,⟨Z3337,Z7339,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3603,(R Z7507 u82 82),(R u65 Z115 65)⟩,⟨Z827,Z5076,Z827,Z827⟩,⟨Z1640,Z6335,Z1640,Z1640⟩,⟨Z2693,(R Z7015 u104 104),Z2693,Z2693⟩⟩,⟨⟨Z393,Z3828,Z7737,Z393⟩,⟨(R (R (R u85 (R Z1093 u69 69) 85) u86 86) u117 117),Z5283,(R (R (R u85 (R Z1093 u69 69) 85) u86 86) u117 117),(R (R (R u85 (R Z1093 u69 69) 85) u86 86) u117 117)⟩,⟨(R u101 Z1895 101),(R Z6609 u104 104),(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R u57 Z2947 57),Z7128,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z603,Z4160,Z603,Z603⟩,⟨Z1356,(R Z5670 u36 36),Z1356,Z1356⟩,⟨(R u46 (R u37 Z2281 37) 46),(R Z6765 u82 82),(R u46 (R u37 Z2281 37) 46),(R u46 (R u37 Z2281 37) 46)⟩,⟨Z3234,Z7246,Z3234,Z3234⟩⟩,⟨⟨Z726,Z4704,Z726,Z726⟩,⟨Z1506,Z6112,Z1506,Z1506⟩,⟨(R (R Z2485 u104 104) u110 110),Z6876,(R (R Z2485 u104 104) u110 110),(R (R Z2485 u104 104) u110 110)⟩,⟨Z3385,(R (R (R Z7370 u44 44) u104 104) u108 108),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R (R (R Z167 u2 2) u8 8) u36 36),Z3644,(R (R (R (R Z7539 u44 44) u82 82) u104 104) u108 108),(R (R (R Z167 u2 2) u8 8) u36 36)⟩,⟨(R Z904 u2 2),(R Z5097 u86 86),(R Z904 u2 2),(R Z904 u2 2)⟩,⟨Z1657,(R Z6388 u82 82),Z1657,Z1657⟩,⟨(R u56 Z2810 56),(R (R Z7046 u44 44) u108 108),(R u56 Z2810 56),(R u56 Z2810 56)⟩⟩,⟨⟨Z455,Z3866,Z7768,Z455⟩,⟨(R u85 Z1178 85),Z5361,(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨(R u37 Z1974 37),(R (R Z6652 u44 44) u108 108),(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R u121 Z2980 121),(R (R Z7153 u44 44) u108 108),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z644,(R Z4320 u86 86),Z644,Z644⟩,⟨(R u91 Z1384 91),Z5808,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u46 Z2345 46),(R Z6785 u104 104),(R u46 Z2345 46),(R u46 Z2345 46)⟩,⟨Z3268,(R (R Z7273 u44 44) u108 108),Z3268,Z3268⟩⟩,⟨⟨Z753,(R Z4782 u8 8),Z753,Z753⟩,⟨Z1529,Z6166,Z1529,Z1529⟩,⟨(R u118 Z2568 118),(R (R Z6910 u44 44) u108 108),(R u118 Z2568 118),(R u118 Z2568 118)⟩,⟨Z3439,(R (R Z7403 u82 82) u104 104),Z3439,Z3439⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3495,Z7448,(R u1 Z16 1)⟩,⟨Z780,(R (R Z4859 u8 8) u36 36),Z780,Z780⟩,⟨(R u27 Z1566 27),Z6245,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2630,(R (R (R Z6952 u44 44) u82 82) u108 108),Z2630,Z2630⟩⟩,⟨⟨(R (R (R Z270 u2 2) u8 8) u38 38),Z3742,Z7656,(R (R (R Z270 u2 2) u8 8) u38 38)⟩,⟨Z992,Z5137,Z992,Z992⟩,⟨Z1765,Z6494,Z1765,Z1765⟩,⟨(R u56 Z2869 56),Z7072,(R u56 Z2869 56),(R u56 Z2869 56)⟩⟩,⟨⟨Z511,(R Z4004 u8 8),(R Z7810 u104 104),Z511⟩,⟨(R u56 Z1219 56),(R Z5436 u86 86),(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨(R u46 Z2122 46),Z6731,(R u46 Z2122 46),(R u46 Z2122 46)⟩,⟨(R Z3101 u108 108),(R Z7188 u82 82),(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨(R u46 Z680 46),Z4512,(R u46 Z680 46),(R u46 Z680 46)⟩,⟨(R u91 Z1424 91),Z5993,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2415,Z6825,Z2415,Z2415⟩,⟨Z3303,(R Z7311 u82 82),Z3303,Z3303⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3569,(R (R Z7472 u44 44) u108 108),(R u65 Z66 65)⟩,⟨Z811,Z4910,Z811,Z811⟩,⟨Z1615,Z6305,Z1615,Z1615⟩,⟨(R u56 Z2660 56),(R (R Z6994 u44 44) u108 108),(R u56 Z2660 56),(R u56 Z2660 56)⟩⟩,⟨⟨(R Z348 u69 69),Z3786,Z7695,(R Z348 u69 69)⟩,⟨Z1033,Z5185,Z1033,Z1033⟩,⟨(R Z1867 u104 104),Z6564,(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R u121 Z2932 121),(R Z7094 u82 82),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z576,Z4088,Z576,Z576⟩,⟨(R u57 (R u27 Z1270 27) 57),(R Z5487 u86 86),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R Z2194 u44 44),(R Z6750 u82 82),(R Z2194 u44 44),(R Z2194 u44 44)⟩,⟨(R Z3180 u54 54),(R Z7210 u82 82),(R Z3180 u54 54),(R Z3180 u54 54)⟩⟩,⟨⟨Z703,Z4596,Z703,Z703⟩,⟨(R u85 Z1481 85),Z6062,(R u85 Z1481 85),(R u85 Z1481 85)⟩,⟨(R u46 Z2438 46),Z6852,(R u46 Z2438 46),(R u46 Z2438 46)⟩,⟨Z3352,Z7349,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3614,(R (R (R Z7515 u44 44) u82 82) u108 108),(R u65 Z125 65)⟩,⟨(R u1 Z833 1),Z5081,(R u1 Z833 1),(R u1 Z833 1)⟩,⟨Z1645,Z6345,Z1645,Z1645⟩,⟨(R Z2699 u120 120),(R (R Z7021 u44 44) u108 108),(R Z2699 u120 120),(R Z2699 u120 120)⟩⟩,⟨⟨(R Z403 u104 104),Z3835,(R Z7743 u104 104),(R Z403 u104 104)⟩,⟨Z1109,(R Z5314 u86 86),Z1109,Z1109⟩,⟨(R u101 Z1938 101),(R Z6622 u104 104),(R u101 Z1938 101),(R u101 Z1938 101)⟩,⟨(R u57 Z2952 57),Z7133,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R Z614 u108 108),Z4180,(R Z614 u108 108),(R Z614 u108 108)⟩,⟨(R u27 Z1366 27),Z5705,(R u27 Z1366 27),(R u27 Z1366 27)⟩,⟨(R u37 Z2291 37),Z6770,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨Z3246,Z7255,Z3246,Z3246⟩⟩,⟨⟨Z732,(R Z4751 u8 8),Z732,Z732⟩,⟨Z1511,Z6125,Z1511,Z1511⟩,⟨(R u57 Z2497 57),Z6883,(R u57 Z2497 57),(R u57 Z2497 57)⟩,⟨Z3403,(R Z7376 u104 104),Z3403,Z3403⟩⟩⟩,⟨⟨⟨Z183,Z3663,(R (R Z7545 u82 82) u104 104),Z183⟩,⟨(R Z909 u2 2),Z5102,(R Z909 u2 2),(R Z909 u2 2)⟩,⟨(R u37 (R u1 Z1677 1) 37),(R Z6400 u82 82),(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨Z2817,Z7052,Z2817,Z2817⟩⟩,⟨⟨Z472,Z3875,(R Z7774 u104 104),Z472⟩,⟨Z1183,(R Z5375 u36 36),Z1183,Z1183⟩,⟨(R u101 Z1998 101),Z6694,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨(R u57 (R u27 Z3012 27) 57),Z7163,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z656,(R Z4336 u86 86),Z656,Z656⟩,⟨(R u91 Z1389 91),Z5816,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u46 (R Z2353 u38 38) 46),Z6791,(R u46 (R Z2353 u38 38) 46),(R u46 (R Z2353 u38 38) 46)⟩,⟨(R u56 Z3272 56),Z7283,(R u56 Z3272 56),(R u56 Z3272 56)⟩⟩,⟨⟨Z758,(R Z4786 u8 8),Z758,Z758⟩,⟨Z1536,Z6187,Z1536,Z1536⟩,⟨(R u118 Z2579 118),(R (R Z6925 u44 44) u108 108),(R u118 Z2579 118),(R u118 Z2579 118)⟩,⟨Z3446,(R Z7409 u82 82),Z3446,Z3446⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3512,(R Z7453 u104 104),(R u65 Z22 65)⟩,⟨Z787,(R Z4874 u8 8),Z787,Z787⟩,⟨Z1577,(R Z6261 u104 104),Z1577,Z1577⟩,⟨Z2642,Z6973,Z2642,Z2642⟩⟩,⟨⟨(R Z295 u69 69),Z3747,(R Z7663 u104 104),(R Z295 u69 69)⟩,⟨Z1001,(R Z5154 u36 36),Z1001,Z1001⟩,⟨Z1791,(R (R Z6507 u44 44) u108 108),Z1791,Z1791⟩,⟨(R u56 Z2879 56),Z7078,(R u56 Z2879 56),(R u56 Z2879 56)⟩⟩,⟨⟨(R u27 Z524 27),(R Z4020 u8 8),(R (R Z7825 u44 44) u108 108),(R u27 Z524 27)⟩,⟨Z1235,(R Z5445 u86 86),Z1235,Z1235⟩,⟨Z2152,Z6736,Z2152,Z2152⟩,⟨(R u57 Z3110 57),Z7193,(R u57 Z3110 57),(R u57 Z3110 57)⟩⟩,⟨⟨(R u46 Z684 46),Z4528,(R u46 Z684 46),(R u46 Z684 46)⟩,⟨(R u91 Z1428 91),(R Z6000 u104 104),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2421,Z6835,Z2421,Z2421⟩,⟨(R Z3314 u120 120),(R Z7316 u82 82),(R Z3314 u120 120),(R Z3314 u120 120)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3577,Z7482,(R u1 Z89 1)⟩,⟨Z818,Z5005,Z818,Z818⟩,⟨Z1622,Z6312,Z1622,Z1622⟩,⟨Z2676,(R (R Z7002 u44 44) u108 108),Z2676,Z2676⟩⟩,⟨⟨Z380,Z3792,(R (R Z7713 u44 44) u108 108),Z380⟩,⟨(R Z1037 u82 82),(R Z5208 u86 86),(R Z1037 u82 82),(R Z1037 u82 82)⟩,⟨(R u37 Z1880 37),(R (R Z6576 u44 44) u108 108),(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R u121 Z2937 121),(R (R Z7111 u44 44) u108 108),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z586,Z4128,Z586,Z586⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5530,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2214,Z6755,Z2214,Z2214⟩,⟨(R u118 Z3195 118),Z7229,(R u118 Z3195 118),(R u118 Z3195 118)⟩⟩,⟨⟨Z711,Z4648,Z711,Z711⟩,⟨(R u85 Z1493 85),(R (R Z6073 u44 44) u108 108),(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨Z2445,(R Z6859 u104 104),Z2445,Z2445⟩,⟨Z3372,Z7358,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3620,(R Z7526 u82 82),(R u65 Z130 65)⟩,⟨Z884,Z5086,Z884,Z884⟩,⟨Z1649,(R (R Z6369 u82 82) u104 104),Z1649,Z1649⟩,⟨(R (R u118 (R Z2800 u117 117) 118) u120 120),Z7037,(R (R u118 (R Z2800 u117 117) 118) u120 120),(R (R u118 (R Z2800 u117 117) 118) u120 120)⟩⟩,⟨⟨(R u1 Z411 1),Z3854,(R (R Z7749 u44 44) u108 108),(R u1 Z411 1)⟩,⟨Z1154,(R Z5320 u86 86),Z1154,Z1154⟩,⟨(R u37 Z1960 37),(R Z6628 u104 104),(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨(R u57 Z2956 57),(R (R Z7138 u44 44) u108 108),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z618,Z4224,Z618,Z618⟩,⟨(R u27 Z1376 27),Z5735,(R u27 Z1376 27),(R u27 Z1376 27)⟩,⟨(R u101 Z2320 101),Z6775,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨Z3258,Z7260,Z3258,Z3258⟩⟩,⟨⟨Z739,(R (R Z4758 u8 8) u36 36),Z739,Z739⟩,⟨Z1515,(R Z6138 u104 104),Z1515,Z1515⟩,⟨(R u121 Z2529 121),Z6896,(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3415,(R (R Z7382 u44 44) u108 108),Z3415,Z3415⟩⟩⟩,⟨⟨⟨Z187,Z3691,(R (R (R Z7551 u44 44) u82 82) u108 108),Z187⟩,⟨(R u27 Z945 27),Z5113,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u101 (R u65 Z1704 65) 101),Z6460,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2850,Z7057,Z2850,Z2850⟩⟩,⟨⟨(R Z481 u2 2),Z3880,(R (R Z7780 u44 44) u108 108),(R Z481 u2 2)⟩,⟨(R u85 Z1190 85),Z5389,(R u85 Z1190 85),(R u85 Z1190 85)⟩,⟨(R (R (R Z2033 u8 8) u36 36) u38 38),Z6713,(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R (R Z2033 u8 8) u36 36) u38 38)⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7169,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R Z668 u69 69),(R Z4384 u36 36),(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u27 Z1395 27),Z5866,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2383,(R Z6796 u82 82),Z2383,Z2383⟩,⟨Z3277,Z7292,Z3277,Z3277⟩⟩,⟨⟨Z764,(R Z4797 u8 8),Z764,Z764⟩,⟨Z1545,Z6196,Z1545,Z1545⟩,⟨Z2597,Z6935,Z2597,Z2597⟩,⟨Z3465,(R Z7426 u104 104),Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3539,Z7460,(R u65 Z27 65)⟩,⟨(R Z799 u8 8),(R Z4884 u8 8),(R Z799 u8 8),(R Z799 u8 8)⟩,⟨(R u91 Z1586 91),Z6276,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2647,Z6978,Z2647,Z2647⟩⟩,⟨⟨Z300,Z3754,(R (R Z7671 u44 44) u108 108),Z300⟩,⟨Z1008,Z5171,Z1008,Z1008⟩,⟨Z1815,(R Z6538 u104 104),Z1815,Z1815⟩,⟨(R u56 (R Z2885 u54 54) 56),(R Z7084 u82 82),(R u56 (R Z2885 u54 54) 56),(R u56 (R Z2885 u54 54) 56)⟩⟩,⟨⟨(R u91 Z550 91),(R Z4040 u8 8),(R (R Z7832 u44 44) u108 108),(R u91 Z550 91)⟩,⟨(R (R Z1250 u86 86) u120 120),(R Z5462 u86 86),(R (R Z1250 u86 86) u120 120),(R (R Z1250 u86 86) u120 120)⟩,⟨(R (R Z2166 u108 108) u110 110),(R Z6740 u104 104),(R (R Z2166 u108 108) u110 110),(R (R Z2166 u108 108) u110 110)⟩,⟨(R u121 Z3137 121),Z7198,(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z688,(R Z4556 u36 36),Z688,Z688⟩,⟨Z1447,Z6013,Z1447,Z1447⟩,⟨Z2429,(R (R Z6841 u44 44) u108 108),Z2429,Z2429⟩,⟨Z3319,Z7334,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3593,(R Z7502 u82 82),(R u1 Z99 1)⟩,⟨Z823,Z5072,Z823,Z823⟩,⟨Z1632,(R Z6319 u104 104),Z1632,Z1632⟩,⟨Z2683,(R (R (R Z7009 u44 44) u104 104) u108 108),Z2683,Z2683⟩⟩,⟨⟨Z385,Z3805,Z7728,Z385⟩,⟨(R u85 Z1079 85),(R Z5221 u86 86),(R u85 Z1079 85),(R u85 Z1079 85)⟩,⟨(R u101 Z1889 101),(R (R (R Z6601 u44 44) u104 104) u108 108),(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨(R u121 Z2941 121),Z7118,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z592,Z4144,Z592,Z592⟩,⟨Z1330,Z5584,Z1330,Z1330⟩,⟨(R Z2221 u108 108),Z6760,(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨(R Z3207 u110 110),Z7234,(R Z3207 u110 110),(R Z3207 u110 110)⟩⟩,⟨⟨(R Z721 u110 110),Z4672,(R Z721 u110 110),(R Z721 u110 110)⟩,⟨Z1502,Z6101,Z1502,Z1502⟩,⟨Z2455,(R (R Z6865 u44 44) u108 108),Z2455,Z2455⟩,⟨Z3378,(R (R Z7363 u44 44) u108 108),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R (R Z162 u2 2) u8 8),Z3637,(R (R (R Z7532 u44 44) u82 82) u108 108),(R (R Z162 u2 2) u8 8)⟩,⟨Z894,(R Z5091 u86 86),Z894,Z894⟩,⟨Z1653,(R (R (R Z6376 u44 44) u82 82) u108 108),Z1653,Z1653⟩,⟨(R u118 (R (R Z2804 u86 86) u117 117) 118),Z7042,(R u118 (R (R Z2804 u86 86) u117 117) 118),(R u118 (R (R Z2804 u86 86) u117 117) 118)⟩⟩,⟨⟨Z429,Z3861,Z7759,Z429⟩,⟨Z1173,(R Z5342 u36 36),Z1173,Z1173⟩,⟨(R u37 Z1970 37),(R (R Z6640 u44 44) u108 108),(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R u121 Z2976 121),(R Z7147 u104 104),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z639,Z4292,Z639,Z639⟩,⟨(R u91 Z1380 91),(R Z5754 u36 36),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u46 Z2333 46),Z6781,(R u46 Z2333 46),(R u46 Z2333 46)⟩,⟨Z3263,(R Z7267 u104 104),Z3263,Z3263⟩⟩,⟨⟨Z747,(R Z4766 u8 8),Z747,Z747⟩,⟨Z1524,(R (R Z6143 u44 44) u108 108),Z1524,Z1524⟩,⟨Z2557,Z6901,Z2557,Z2557⟩,⟨Z3432,Z7397,Z3432,Z3432⟩⟩⟩,⟨⟨⟨Z191,Z3697,(R Z7644 u104 104),Z191⟩,⟨(R u91 Z970 91),Z5124,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R (R (R Z1735 u2 2) u36 36) u38 38),(R (R Z6465 u44 44) u108 108),(R (R (R Z1735 u2 2) u36 36) u38 38),(R (R (R Z1735 u2 2) u36 36) u38 38)⟩,⟨(R (R Z2855 u117 117) u120 120),(R (R Z7061 u44 44) u108 108),(R (R Z2855 u117 117) u120 120),(R (R Z2855 u117 117) u120 120)⟩⟩,⟨⟨Z499,Z3886,Z7790,Z499⟩,⟨Z1201,Z5402,Z1201,Z1201⟩,⟨Z2086,Z6720,Z2086,Z2086⟩,⟨(R Z3073 u44 44),Z7176,(R Z3073 u44 44),(R Z3073 u44 44)⟩⟩,⟨⟨Z672,Z4428,Z672,Z672⟩,⟨(R u27 Z1400 27),Z5965,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2395,(R Z6801 u82 82),Z2395,Z2395⟩,⟨(R u56 Z3281 56),(R Z7299 u104 104),(R u56 Z3281 56),(R u56 Z3281 56)⟩⟩,⟨⟨Z770,(R (R Z4808 u8 8) u86 86),Z770,Z770⟩,⟨(R Z1550 u86 86),(R (R Z6207 u44 44) u108 108),(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨Z2613,(R (R Z6939 u44 44) u108 108),Z2613,Z2613⟩,⟨Z3471,Z7432,Z3471,Z3471⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3489,Z7444,(R u1 Z10 1)⟩,⟨Z775,(R Z4846 u8 8),Z775,Z775⟩,⟨(R u27 Z1560 27),(R Z6237 u82 82),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2623,(R Z6947 u82 82),Z2623,Z2623⟩⟩,⟨⟨(R u37 (R u1 Z212 1) 37),Z3721,(R Z7652 u104 104),(R u37 (R u1 Z212 1) 37)⟩,⟨(R u91 Z980 91),Z5129,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1761,Z6477,Z1761,Z1761⟩,⟨(R u56 Z2866 56),(R Z7068 u82 82),(R u56 Z2866 56),(R u56 Z2866 56)⟩⟩,⟨⟨Z508,(R (R Z3992 u8 8) u86 86),(R (R (R Z7801 u44 44) u104 104) u108 108),Z508⟩,⟨Z1212,(R Z5431 u86 86),Z1212,Z1212⟩,⟨(R u121 Z2106 121),Z6727,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨Z3096,(R (R Z7181 u44 44) u108 108),Z3096,Z3096⟩⟩,⟨⟨Z677,Z4472,Z677,Z677⟩,⟨(R u91 Z1421 91),Z5981,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2411,(R Z6821 u104 104),Z2411,Z2411⟩,⟨Z3294,(R Z7308 u82 82),Z3294,Z3294⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3550,(R Z7467 u104 104),(R u65 Z62 65)⟩,⟨Z807,(R Z4896 u8 8),Z807,Z807⟩,⟨(R u91 Z1597 91),(R Z6295 u82 82),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u56 Z2654 56),Z6990,(R u56 Z2654 56),(R u56 Z2654 56)⟩⟩,⟨⟨Z334,Z3778,Z7688,Z334⟩,⟨Z1022,Z5178,Z1022,Z1022⟩,⟨Z1860,Z6554,Z1860,Z1860⟩,⟨(R u57 Z2929 57),(R Z7090 u82 82),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z565,Z4072,Z565,Z565⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z5479 u86 86),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2181,Z6747,Z2181,Z2181⟩,⟨Z3158,(R Z7205 u82 82),Z3158,Z3158⟩⟩,⟨⟨Z699,(R Z4580 u36 36),Z699,Z699⟩,⟨(R Z1473 u21 21),Z6053,(R Z1473 u21 21),(R Z1473 u21 21)⟩,⟨Z2434,(R Z6848 u104 104),Z2434,Z2434⟩,⟨Z3339,Z7341,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3604,(R Z7510 u82 82),(R u65 Z116 65)⟩,⟨Z828,Z5077,Z828,Z828⟩,⟨Z1641,Z6336,Z1641,Z1641⟩,⟨(R Z2695 u120 120),(R (R Z7017 u44 44) u108 108),(R Z2695 u120 120),(R Z2695 u120 120)⟩⟩,⟨⟨Z396,Z3829,Z7739,Z396⟩,⟨(R (R u85 (R Z1094 u69 69) 85) u117 117),Z5297,(R (R u85 (R Z1094 u69 69) 85) u117 117),(R (R u85 (R Z1094 u69 69) 85) u117 117)⟩,⟨(R u101 Z1898 101),(R Z6610 u104 104),(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R u57 Z2948 57),(R Z7129 u104 104),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z605,Z4164,Z605,Z605⟩,⟨(R Z1357 u82 82),Z5677,(R Z1357 u82 82),(R Z1357 u82 82)⟩,⟨(R u46 (R u37 Z2284 37) 46),Z6767,(R u46 (R u37 Z2284 37) 46),(R u46 (R u37 Z2284 37) 46)⟩,⟨Z3236,(R Z7249 u104 104),Z3236,Z3236⟩⟩,⟨⟨Z728,Z4708,Z728,Z728⟩,⟨Z1507,(R Z6113 u82 82),Z1507,Z1507⟩,⟨(R (R Z2486 u104 104) u108 108),Z6877,(R (R Z2486 u104 104) u108 108),(R (R Z2486 u104 104) u108 108)⟩,⟨Z3386,(R Z7372 u104 104),Z3386,Z3386⟩⟩⟩,⟨⟨⟨Z174,Z3645,(R (R Z7541 u82 82) u104 104),Z174⟩,⟨(R Z906 u2 2),(R Z5099 u86 86),(R Z906 u2 2),(R Z906 u2 2)⟩,⟨Z1658,(R Z6393 u82 82),Z1658,Z1658⟩,⟨(R u56 Z2811 56),Z7048,(R u56 Z2811 56),(R u56 Z2811 56)⟩⟩,⟨⟨Z459,Z3868,(R (R (R Z7769 u44 44) u104 104) u108 108),Z459⟩,⟨Z1180,Z5366,Z1180,Z1180⟩,⟨(R u101 Z1995 101),Z6676,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨(R u121 Z2981 121),(R (R Z7154 u44 44) u108 108),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z647,(R Z4324 u86 86),Z647,Z647⟩,⟨(R u91 Z1385 91),Z5809,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u46 Z2348 46),(R (R Z6786 u44 44) u108 108),(R u46 Z2348 46),(R u46 Z2348 46)⟩,⟨(R u56 Z3269 56),(R (R Z7274 u44 44) u108 108),(R u56 Z3269 56),(R u56 Z3269 56)⟩⟩,⟨⟨Z754,(R Z4783 u8 8),Z754,Z754⟩,⟨Z1530,Z6168,Z1530,Z1530⟩,⟨Z2570,Z6917,Z2570,Z2570⟩,⟨Z3441,(R (R (R Z7404 u44 44) u82 82) u108 108),Z3441,Z3441⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3496,Z7449,(R (R u1 Z18 1) u2 2)⟩,⟨Z781,(R (R Z4861 u8 8) u36 36),Z781,Z781⟩,⟨(R u27 Z1570 27),Z6247,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2632,(R Z6955 u82 82),Z2632,Z2632⟩⟩,⟨⟨(R (R Z272 u2 2) u38 38),Z3743,Z7658,(R (R Z272 u2 2) u38 38)⟩,⟨Z995,Z5141,Z995,Z995⟩,⟨(R Z1786 u36 36),Z6496,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u56 Z2876 56),(R Z7074 u104 104),(R u56 Z2876 56),(R u56 Z2876 56)⟩⟩,⟨⟨(R u27 Z515 27),(R Z4008 u8 8),(R Z7814 u104 104),(R u27 Z515 27)⟩,⟨(R Z1222 u8 8),(R Z5438 u86 86),(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R u46 Z2124 46),Z6732,(R u46 Z2124 46),(R u46 Z2124 46)⟩,⟨(R Z3102 u108 108),Z7190,(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨(R u46 Z681 46),(R Z4516 u36 36),(R u46 Z681 46),(R u46 Z681 46)⟩,⟨(R u91 Z1425 91),Z5996,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2416,Z6827,Z2416,Z2416⟩,⟨Z3306,(R (R Z7312 u82 82) u104 104),Z3306,Z3306⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3572,(R (R Z7473 u44 44) u108 108),(R u65 Z68 65)⟩,⟨Z812,Z4914,Z812,Z812⟩,⟨Z1617,Z6308,Z1617,Z1617⟩,⟨Z2662,Z6997,Z2662,Z2662⟩⟩,⟨⟨(R Z349 u69 69),Z3787,(R (R Z7698 u44 44) u108 108),(R Z349 u69 69)⟩,⟨Z1034,Z5190,Z1034,Z1034⟩,⟨(R (R Z1869 u104 104) u108 108),Z6568,(R (R Z1869 u104 104) u108 108),(R (R Z1869 u104 104) u108 108)⟩,⟨(R u121 Z2933 121),Z7108,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z577,Z4096,Z577,Z577⟩,⟨(R u121 (R u91 Z1284 91) 121),(R Z5491 u86 86),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2207,Z6752,Z2207,Z2207⟩,⟨(R u118 Z3186 118),(R Z7213 u82 82),(R u118 Z3186 118),(R u118 Z3186 118)⟩⟩,⟨⟨Z705,Z4604,Z705,Z705⟩,⟨(R u85 Z1482 85),Z6064,(R u85 Z1482 85),(R u85 Z1482 85)⟩,⟨(R u46 Z2439 46),Z6855,(R u46 Z2439 46),(R u46 Z2439 46)⟩,⟨Z3353,Z7353,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3615,(R Z7522 u82 82),(R u65 Z126 65)⟩,⟨(R Z852 u21 21),Z5082,(R Z852 u21 21),(R Z852 u21 21)⟩,⟨Z1646,(R Z6355 u82 82),Z1646,Z1646⟩,⟨(R u37 Z2712 37),Z7030,(R u37 Z2712 37),(R u37 Z2712 37)⟩⟩,⟨⟨(R Z404 u104 104),Z3837,(R Z7744 u104 104),(R Z404 u104 104)⟩,⟨Z1112,(R Z5316 u86 86),Z1112,Z1112⟩,⟨(R u118 (R u101 Z1941 101) 118),(R Z6624 u104 104),(R u118 (R u101 Z1941 101) 118),(R u118 (R u101 Z1941 101) 118)⟩,⟨(R u57 Z2953 57),Z7135,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R Z615 u108 108),Z4188,(R Z615 u108 108),(R Z615 u108 108)⟩,⟨(R u27 Z1371 27),Z5707,(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨(R u101 Z2313 101),(R Z6771 u104 104),(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨Z3247,Z7256,Z3247,Z3247⟩⟩,⟨⟨Z733,(R Z4752 u8 8),Z733,Z733⟩,⟨Z1512,Z6126,Z1512,Z1512⟩,⟨(R u57 Z2499 57),Z6886,(R u57 Z2499 57),(R u57 Z2499 57)⟩,⟨Z3405,(R (R Z7378 u44 44) u108 108),Z3405,Z3405⟩⟩⟩,⟨⟨⟨Z184,Z3670,(R (R (R Z7547 u44 44) u82 82) u108 108),Z184⟩,⟨Z936,Z5104,Z936,Z936⟩,⟨(R u101 (R u65 Z1692 65) 101),Z6449,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨Z2819,Z7053,Z2819,Z2819⟩⟩,⟨⟨Z475,Z3876,(R Z7775 u104 104),Z475⟩,⟨Z1184,(R Z5380 u36 36),Z1184,Z1184⟩,⟨(R u101 Z1999 101),Z6696,(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨(R u57 (R u27 Z3014 27) 57),Z7165,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z660,(R Z4340 u86 86),Z660,Z660⟩,⟨(R u91 Z1390 91),Z5846,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u46 (R Z2354 u38 38) 46),Z6792,(R u46 (R Z2354 u38 38) 46),(R u46 (R Z2354 u38 38) 46)⟩,⟨(R u56 Z3273 56),Z7285,(R u56 Z3273 56),(R u56 Z3273 56)⟩⟩,⟨⟨Z759,(R Z4788 u8 8),Z759,Z759⟩,⟨Z1538,Z6188,Z1538,Z1538⟩,⟨(R u118 Z2584 118),Z6927,(R u118 Z2584 118),(R u118 Z2584 118)⟩,⟨Z3449,(R Z7410 u82 82),Z3449,Z3449⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3528,(R (R Z7454 u44 44) u108 108),(R u65 Z23 65)⟩,⟨Z790,(R Z4875 u8 8),Z790,Z790⟩,⟨(R u91 Z1580 91),(R Z6263 u104 104),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2644,(R Z6974 u104 104),Z2644,Z2644⟩⟩,⟨⟨(R (R Z296 u69 69) u86 86),Z3749,(R Z7665 u104 104),(R (R Z296 u69 69) u86 86)⟩,⟨Z1002,Z5162,Z1002,Z1002⟩,⟨Z1812,Z6520,Z1812,Z1812⟩,⟨(R u56 (R Z2880 u54 54) 56),Z7080,(R u56 (R Z2880 u54 54) 56),(R u56 (R Z2880 u54 54) 56)⟩⟩,⟨⟨(R u27 Z531 27),(R Z4024 u8 8),(R (R Z7826 u44 44) u108 108),(R u27 Z531 27)⟩,⟨Z1244,(R Z5452 u86 86),Z1244,Z1244⟩,⟨Z2163,Z6737,Z2163,Z2163⟩,⟨(R u57 Z3112 57),(R Z7194 u104 104),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z685,Z4536,Z685,Z685⟩,⟨(R u91 Z1429 91),(R (R Z6001 u44 44) u108 108),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2424,Z6837,Z2424,Z2424⟩,⟨(R Z3315 u120 120),(R Z7318 u82 82),(R Z3315 u120 120),(R Z3315 u120 120)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3579,Z7484,(R u1 Z90 1)⟩,⟨Z820,(R Z5012 u36 36),Z820,Z820⟩,⟨Z1626,Z6316,Z1626,Z1626⟩,⟨Z2677,Z7004,Z2677,Z2677⟩⟩,⟨⟨Z381,Z3794,(R (R Z7714 u44 44) u108 108),Z381⟩,⟨(R Z1038 u82 82),(R Z5211 u86 86),(R Z1038 u82 82),(R Z1038 u82 82)⟩,⟨(R u37 Z1881 37),Z6588,(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨(R u121 Z2938 121),Z7113,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R Z588 u44 44),(R Z4132 u86 86),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1307,Z5556,Z1307,Z1307⟩,⟨(R Z2217 u108 108),(R Z6756 u104 104),(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨Z3197,(R Z7230 u104 104),Z3197,Z3197⟩⟩,⟨⟨Z714,Z4656,Z714,Z714⟩,⟨Z1496,(R (R Z6075 u44 44) u108 108),Z1496,Z1496⟩,⟨(R u46 Z2449 46),(R Z6861 u104 104),(R u46 Z2449 46),(R u46 Z2449 46)⟩,⟨Z3373,Z7360,Z3373,Z3373⟩⟩⟩,⟨⟨⟨Z139,Z3632,(R Z7529 u82 82),Z139⟩,⟨Z887,Z5087,Z887,Z887⟩,⟨Z1650,(R (R Z6371 u82 82) u104 104),Z1650,Z1650⟩,⟨(R (R u118 (R (R Z2801 u86 86) u117 117) 118) u120 120),Z7038,(R (R u118 (R (R Z2801 u86 86) u117 117) 118) u120 120),(R (R u118 (R (R Z2801 u86 86) u117 117) 118) u120 120)⟩⟩,⟨⟨(R u1 Z415 1),Z3858,(R (R Z7750 u44 44) u108 108),(R u1 Z415 1)⟩,⟨Z1158,Z5331,Z1158,Z1158⟩,⟨(R u37 Z1961 37),(R (R Z6633 u44 44) u108 108),(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨(R u121 Z2973 121),Z7140,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z619,Z4228,Z619,Z619⟩,⟨(R u27 Z1377 27),Z5736,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u101 Z2322 101),Z6777,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨Z3259,Z7261,Z3259,Z3259⟩⟩,⟨⟨Z742,(R Z4759 u8 8),Z742,Z742⟩,⟨Z1517,(R Z6140 u104 104),Z1517,Z1517⟩,⟨(R Z2537 u117 117),Z6897,(R Z2537 u117 117),(R Z2537 u117 117)⟩,⟨Z3417,Z7388,Z3417,Z3417⟩⟩⟩,⟨⟨⟨Z188,Z3692,(R Z7566 u82 82),Z188⟩,⟨(R u27 Z954 27),Z5115,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1712,(R Z6461 u104 104),Z1712,Z1712⟩,⟨Z2852,Z7058,Z2852,Z2852⟩⟩,⟨⟨(R Z484 u2 2),Z3881,(R (R Z7781 u44 44) u108 108),(R Z484 u2 2)⟩,⟨Z1193,Z5397,Z1193,Z1193⟩,⟨(R u57 Z2067 57),Z6714,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7172,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R Z669 u69 69),Z4404,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u27 Z1397 27),Z5874,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2388,(R Z6797 u82 82),Z2388,Z2388⟩,⟨(R u56 Z3278 56),(R Z7293 u82 82),(R u56 Z3278 56),(R u56 Z3278 56)⟩⟩,⟨⟨Z765,(R (R Z4800 u8 8) u86 86),Z765,Z765⟩,⟨(R Z1547 u86 86),(R Z6201 u104 104),(R Z1547 u86 86),(R Z1547 u86 86)⟩,⟨Z2600,Z6936,Z2600,Z2600⟩,⟨Z3467,(R (R Z7427 u44 44) u108 108),Z3467,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3540,(R (R (R Z7461 u44 44) u104 104) u108 108),(R u65 Z31 65)⟩,⟨(R Z801 u8 8),(R Z4886 u8 8),(R Z801 u8 8),(R Z801 u8 8)⟩,⟨(R u91 Z1590 91),Z6277,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u56 Z2648 56),Z6980,(R u56 Z2648 56),(R u56 Z2648 56)⟩⟩,⟨⟨(R Z321 u8 8),Z3756,(R (R Z7672 u44 44) u108 108),(R Z321 u8 8)⟩,⟨Z1009,Z5172,Z1009,Z1009⟩,⟨Z1817,(R Z6540 u104 104),Z1817,Z1817⟩,⟨(R u57 Z2915 57),(R Z7085 u82 82),(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨(R u91 Z554 91),(R Z4044 u8 8),Z7844,(R u91 Z554 91)⟩,⟨(R (R Z1251 u86 86) u120 120),(R (R Z5464 u36 36) u86 86),(R (R Z1251 u86 86) u120 120),(R (R Z1251 u86 86) u120 120)⟩,⟨(R Z2167 u108 108),(R (R Z6741 u44 44) u108 108),(R Z2167 u108 108),(R Z2167 u108 108)⟩,⟨(R u121 Z3138 121),Z7200,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨(R u46 Z689 46),(R Z4560 u36 36),(R u46 Z689 46),(R u46 Z689 46)⟩,⟨Z1450,Z6016,Z1450,Z1450⟩,⟨Z2430,Z6843,Z2430,Z2430⟩,⟨Z3321,(R Z7335 u104 104),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3596,(R Z7503 u82 82),(R u1 Z100 1)⟩,⟨Z824,(R Z5073 u86 86),Z824,Z824⟩,⟨Z1634,(R Z6320 u104 104),Z1634,Z1634⟩,⟨Z2687,(R Z7011 u104 104),Z2687,Z2687⟩⟩,⟨⟨Z387,Z3823,(R Z7733 u104 104),Z387⟩,⟨(R (R u85 (R Z1089 u69 69) 85) u86 86),Z5233,(R (R u85 (R Z1089 u69 69) 85) u86 86),(R (R u85 (R Z1089 u69 69) 85) u86 86)⟩,⟨(R u101 Z1890 101),(R (R (R Z6602 u44 44) u104 104) u108 108),(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨(R u121 Z2942 121),(R (R Z7121 u44 44) u108 108),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z593,Z4148,Z593,Z593⟩,⟨Z1345,Z5587,Z1345,Z1345⟩,⟨Z2222,Z6762,Z2222,Z2222⟩,⟨Z3211,Z7236,Z3211,Z3211⟩⟩,⟨⟨(R Z722 u110 110),Z4676,(R Z722 u110 110),(R Z722 u110 110)⟩,⟨Z1503,Z6105,Z1503,Z1503⟩,⟨Z2471,(R (R Z6867 u44 44) u108 108),Z2471,Z2471⟩,⟨Z3380,Z7365,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R (R (R Z163 u2 2) u8 8) u36 36),Z3639,(R Z7534 u82 82),(R (R (R Z163 u2 2) u8 8) u36 36)⟩,⟨Z896,(R (R Z5092 u36 36) u86 86),Z896,Z896⟩,⟨Z1654,(R Z6383 u82 82),Z1654,Z1654⟩,⟨Z2806,Z7043,Z2806,Z2806⟩⟩,⟨⟨(R u65 Z434 65),Z3862,Z7761,(R u65 Z434 65)⟩,⟨(R u85 Z1175 85),Z5345,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R u37 Z1971 37),(R (R Z6645 u44 44) u108 108),(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R u121 Z2977 121),(R Z7148 u104 104),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z640,Z4296,Z640,Z640⟩,⟨(R u91 Z1381 91),(R Z5758 u36 36),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u46 Z2335 46),Z6782,(R u46 Z2335 46),(R u46 Z2335 46)⟩,⟨Z3264,(R Z7268 u104 104),Z3264,Z3264⟩⟩,⟨⟨Z749,(R Z4776 u8 8),Z749,Z749⟩,⟨Z1525,(R (R Z6144 u44 44) u108 108),Z1525,Z1525⟩,⟨Z2561,Z6902,Z2561,Z2561⟩,⟨Z3433,(R Z7399 u82 82),Z3433,Z3433⟩⟩⟩,⟨⟨⟨Z192,Z3706,(R (R Z7645 u44 44) u108 108),Z192⟩,⟨(R u91 Z971 91),Z5125,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1749,(R (R Z6466 u44 44) u108 108),Z1749,Z1749⟩,⟨(R (R Z2856 u117 117) u120 120),Z7063,(R (R Z2856 u117 117) u120 120),(R (R Z2856 u117 117) u120 120)⟩⟩,⟨⟨Z501,Z3954,Z7792,Z501⟩,⟨Z1202,Z5410,Z1202,Z1202⟩,⟨(R u121 Z2093 121),Z6721,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨Z3074,Z7177,Z3074,Z3074⟩⟩,⟨⟨Z673,(R Z4432 u36 36),Z673,Z673⟩,⟨(R u27 Z1401 27),Z5968,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2401,(R Z6804 u82 82),Z2401,Z2401⟩,⟨(R u56 Z3282 56),(R (R Z7300 u44 44) u108 108),(R u56 Z3282 56),(R u56 Z3282 56)⟩⟩,⟨⟨Z771,(R (R Z4812 u8 8) u86 86),Z771,Z771⟩,⟨(R Z1552 u86 86),Z6217,(R Z1552 u86 86),(R Z1552 u86 86)⟩,⟨Z2615,Z6941,Z2615,Z2615⟩,⟨Z3472,Z7434,Z3472,Z3472⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3491,(R Z7445 u104 104),(R u1 Z11 1)⟩,⟨Z777,(R Z4847 u8 8),Z777,Z777⟩,⟨(R u27 Z1564 27),(R Z6239 u82 82),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2626,(R Z6949 u82 82),Z2626,Z2626⟩⟩,⟨⟨Z247,Z3722,(R (R Z7653 u44 44) u108 108),Z247⟩,⟨Z985,Z5135,Z985,Z985⟩,⟨Z1762,Z6479,Z1762,Z1762⟩,⟨(R u56 Z2867 56),Z7070,(R u56 Z2867 56),(R u56 Z2867 56)⟩⟩,⟨⟨Z509,(R Z3996 u8 8),(R (R (R Z7802 u44 44) u104 104) u108 108),Z509⟩,⟨(R u56 Z1214 56),(R Z5432 u86 86),(R u56 Z1214 56),(R u56 Z1214 56)⟩,⟨Z2112,Z6729,Z2112,Z2112⟩,⟨(R Z3099 u108 108),Z7184,(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨(R u46 Z678 46),(R Z4476 u36 36),(R u46 Z678 46),(R u46 Z678 46)⟩,⟨(R u91 Z1422 91),Z5984,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2412,(R (R Z6822 u44 44) u108 108),Z2412,Z2412⟩,⟨Z3300,(R Z7309 u82 82),Z3300,Z3300⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3564,(R (R Z7469 u44 44) u108 108),(R u65 Z63 65)⟩,⟨Z808,(R Z4902 u8 8),Z808,Z808⟩,⟨(R u91 Z1598 91),Z6301,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2656,Z6992,Z2656,Z2656⟩⟩,⟨⟨Z336,Z3780,(R (R Z7690 u44 44) u108 108),Z336⟩,⟨Z1025,Z5180,Z1025,Z1025⟩,⟨(R (R Z1865 u104 104) u108 108),Z6556,(R (R Z1865 u104 104) u108 108),(R (R Z1865 u104 104) u108 108)⟩,⟨(R u121 Z2930 121),(R Z7091 u82 82),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z567,Z4080,Z567,Z567⟩,⟨(R u57 (R u27 Z1267 27) 57),(R Z5480 u86 86),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2188,Z6748,Z2188,Z2188⟩,⟨(R u46 Z3168 46),(R (R Z7207 u82 82) u104 104),(R u46 Z3168 46),(R u46 Z3168 46)⟩⟩,⟨⟨Z700,(R Z4584 u36 36),Z700,Z700⟩,⟨(R u85 Z1475 85),Z6055,(R u85 Z1475 85),(R u85 Z1475 85)⟩,⟨Z2435,(R (R Z6849 u44 44) u108 108),Z2435,Z2435⟩,⟨Z3341,Z7343,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3608,(R Z7512 u82 82),(R u65 Z117 65)⟩,⟨Z829,(R Z5078 u36 36),Z829,Z829⟩,⟨Z1642,Z6341,Z1642,Z1642⟩,⟨(R Z2696 u120 120),(R (R Z7018 u44 44) u108 108),(R Z2696 u120 120),(R Z2696 u120 120)⟩⟩,⟨⟨(R Z401 u104 104),Z3830,Z7740,(R Z401 u104 104)⟩,⟨Z1106,Z5305,Z1106,Z1106⟩,⟨(R (R u101 (R Z1904 u69 69) 101) u117 117),(R Z6614 u104 104),(R (R u101 (R Z1904 u69 69) 101) u117 117),(R (R u101 (R Z1904 u69 69) 101) u117 117)⟩,⟨(R u57 Z2949 57),(R (R Z7130 u44 44) u108 108),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z608,Z4168,Z608,Z608⟩,⟨(R Z1358 u82 82),Z5678,(R Z1358 u82 82),(R Z1358 u82 82)⟩,⟨(R u46 (R u37 Z2285 37) 46),Z6768,(R u46 (R u37 Z2285 37) 46),(R u46 (R u37 Z2285 37) 46)⟩,⟨Z3240,(R (R Z7250 u44 44) u108 108),Z3240,Z3240⟩⟩,⟨⟨Z729,Z4728,Z729,Z729⟩,⟨Z1508,(R Z6114 u82 82),Z1508,Z1508⟩,⟨(R (R (R Z2487 u104 104) u108 108) u110 110),Z6879,(R (R (R Z2487 u104 104) u108 108) u110 110),(R (R (R Z2487 u104 104) u108 108) u110 110)⟩,⟨Z3390,(R Z7373 u104 104),Z3390,Z3390⟩⟩⟩,⟨⟨⟨Z175,Z3651,(R (R Z7542 u82 82) u104 104),Z175⟩,⟨(R Z907 u2 2),(R Z5100 u86 86),(R Z907 u2 2),(R Z907 u2 2)⟩,⟨(R u37 (R u1 Z1666 1) 37),(R Z6398 u82 82),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R u56 Z2813 56),Z7049,(R u56 Z2813 56),(R u56 Z2813 56)⟩⟩,⟨⟨Z463,Z3873,(R Z7771 u104 104),Z463⟩,⟨Z1181,Z5370,Z1181,Z1181⟩,⟨(R u101 Z1996 101),Z6684,(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨(R u121 Z2982 121),(R (R Z7156 u44 44) u108 108),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z648,(R Z4328 u86 86),Z648,Z648⟩,⟨(R u91 Z1387 91),Z5814,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u46 (R Z2350 u38 38) 46),Z6788,(R u46 (R Z2350 u38 38) 46),(R u46 (R Z2350 u38 38) 46)⟩,⟨Z3270,(R (R Z7276 u44 44) u108 108),Z3270,Z3270⟩⟩,⟨⟨Z755,(R (R Z4784 u8 8) u86 86),Z755,Z755⟩,⟨Z1532,Z6175,Z1532,Z1532⟩,⟨(R u118 Z2573 118),Z6921,(R u118 Z2573 118),(R u118 Z2573 118)⟩,⟨Z3443,(R Z7406 u82 82),Z3443,Z3443⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3508,Z7451,(R u65 Z19 65)⟩,⟨Z783,(R Z4869 u8 8),Z783,Z783⟩,⟨(R u27 Z1571 27),Z6248,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2639,(R Z6958 u82 82),Z2639,Z2639⟩⟩,⟨⟨Z284,Z3745,(R (R (R Z7660 u44 44) u104 104) u108 108),Z284⟩,⟨Z999,(R Z5148 u36 36),Z999,Z999⟩,⟨(R Z1787 u36 36),(R Z6501 u104 104),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u56 Z2877 56),(R (R Z7075 u44 44) u108 108),(R u56 Z2877 56),(R u56 Z2877 56)⟩⟩,⟨⟨(R u27 Z518 27),(R (R Z4012 u8 8) u36 36),(R Z7817 u104 104),(R u27 Z518 27)⟩,⟨Z1232,(R Z5441 u86 86),Z1232,Z1232⟩,⟨(R u46 Z2134 46),Z6733,(R u46 Z2134 46),(R u46 Z2134 46)⟩,⟨Z3105,Z7191,Z3105,Z3105⟩⟩,⟨⟨Z682,Z4520,Z682,Z682⟩,⟨(R u91 Z1426 91),(R Z5997 u104 104),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2418,Z6829,Z2418,Z2418⟩,⟨(R Z3311 u120 120),(R (R (R Z7313 u44 44) u82 82) u108 108),(R Z3311 u120 120),(R Z3311 u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3574,Z7479,(R u65 Z70 65)⟩,⟨Z814,Z4945,Z814,Z814⟩,⟨Z1620,Z6309,Z1620,Z1620⟩,⟨(R u56 Z2665 56),Z6999,(R u56 Z2665 56),(R u56 Z2665 56)⟩⟩,⟨⟨(R Z350 u69 69),Z3789,Z7701,(R Z350 u69 69)⟩,⟨Z1035,Z5191,Z1035,Z1035⟩,⟨(R (R Z1870 u104 104) u108 108),(R Z6570 u104 104),(R (R Z1870 u104 104) u108 108),(R (R Z1870 u104 104) u108 108)⟩,⟨(R u121 Z2935 121),Z7109,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z579,Z4104,Z579,Z579⟩,⟨(R u121 (R u91 Z1293 91) 121),(R Z5493 u86 86),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2209,Z6753,Z2209,Z2209⟩,⟨Z3188,(R Z7214 u82 82),Z3188,Z3188⟩⟩,⟨⟨Z708,Z4624,Z708,Z708⟩,⟨Z1483,(R Z6070 u104 104),Z1483,Z1483⟩,⟨Z2443,(R (R (R Z6856 u44 44) u104 104) u108 108),Z2443,Z2443⟩,⟨Z3355,(R Z7354 u104 104),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3616,(R (R Z7523 u82 82) u104 104),(R u65 Z127 65)⟩,⟨(R u85 (R u65 Z868 65) 85),Z5083,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨Z1647,(R Z6359 u82 82),Z1647,Z1647⟩,⟨(R u37 Z2714 37),Z7033,(R u37 Z2714 37),(R u37 Z2714 37)⟩⟩,⟨⟨(R Z405 u104 104),Z3839,(R Z7746 u104 104),(R Z405 u104 104)⟩,⟨(R (R Z1117 u21 21) u54 54),(R (R Z5317 u36 36) u86 86),(R (R Z1117 u21 21) u54 54),(R (R Z1117 u21 21) u54 54)⟩,⟨Z1958,(R Z6625 u104 104),Z1958,Z1958⟩,⟨(R u57 Z2954 57),Z7136,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R Z616 u108 108),(R Z4196 u86 86),(R Z616 u108 108),(R Z616 u108 108)⟩,⟨(R u27 Z1374 27),(R Z5708 u36 36),(R u27 Z1374 27),(R u27 Z1374 27)⟩,⟨(R u101 Z2316 101),(R (R Z6772 u44 44) u108 108),(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨Z3251,(R Z7257 u104 104),Z3251,Z3251⟩⟩,⟨⟨Z735,(R (R Z4753 u8 8) u86 86),Z735,Z735⟩,⟨Z1513,Z6128,Z1513,Z1513⟩,⟨(R u121 Z2516 121),(R Z6893 u104 104),(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3412,(R (R Z7379 u44 44) u108 108),Z3412,Z3412⟩⟩⟩,⟨⟨⟨Z185,Z3689,(R (R (R Z7548 u44 44) u82 82) u108 108),Z185⟩,⟨(R u27 Z938 27),Z5108,(R u27 Z938 27),(R u27 Z938 27)⟩,⟨(R u101 (R u65 Z1698 65) 101),Z6457,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2821,(R Z7054 u82 82),Z2821,Z2821⟩⟩,⟨⟨Z478,Z3877,(R (R Z7777 u44 44) u108 108),Z478⟩,⟨(R u85 Z1186 85),Z5385,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R u101 Z2000 101),Z6697,(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨(R u57 (R u27 Z3015 27) 57),Z7166,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨(R Z665 u69 69),(R Z4360 u86 86),(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u91 Z1392 91),Z5851,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u46 (R Z2355 u38 38) 46),(R Z6794 u82 82),(R u46 (R Z2355 u38 38) 46),(R u46 (R Z2355 u38 38) 46)⟩,⟨(R u56 Z3275 56),Z7286,(R u56 Z3275 56),(R u56 Z3275 56)⟩⟩,⟨⟨Z760,(R (R Z4789 u8 8) u36 36),Z760,Z760⟩,⟨Z1539,Z6189,Z1539,Z1539⟩,⟨(R Z2591 u82 82),(R Z6932 u82 82),(R Z2591 u82 82),(R Z2591 u82 82)⟩,⟨Z3462,Z7424,Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3530,Z7456,(R u65 Z25 65)⟩,⟨Z796,(R Z4876 u8 8),Z796,Z796⟩,⟨(R u91 Z1584 91),(R Z6264 u104 104),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2645,(R (R Z6975 u44 44) u108 108),Z2645,Z2645⟩⟩,⟨⟨(R (R Z297 u69 69) u86 86),Z3750,(R (R Z7668 u44 44) u108 108),(R (R Z297 u69 69) u86 86)⟩,⟨Z1003,Z5163,Z1003,Z1003⟩,⟨Z1813,Z6525,Z1813,Z1813⟩,⟨(R u56 (R Z2881 u54 54) 56),Z7081,(R u56 (R Z2881 u54 54) 56),(R u56 (R Z2881 u54 54) 56)⟩⟩,⟨⟨(R u91 Z544 91),(R Z4028 u8 8),(R (R Z7828 u44 44) u108 108),(R u91 Z544 91)⟩,⟨(R Z1248 u86 86),(R (R Z5454 u36 36) u86 86),(R Z1248 u86 86),(R Z1248 u86 86)⟩,⟨(R (R Z2164 u108 108) u110 110),Z6738,(R (R Z2164 u108 108) u110 110),(R (R Z2164 u108 108) u110 110)⟩,⟨(R u57 Z3118 57),(R (R Z7195 u44 44) u108 108),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨(R u46 Z686 46),Z4544,(R u46 Z686 46),(R u46 Z686 46)⟩,⟨(R u91 Z1430 91),(R (R Z6002 u44 44) u108 108),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2427,Z6839,Z2427,Z2427⟩,⟨(R Z3316 u120 120),(R Z7319 u82 82),(R Z3316 u120 120),(R Z3316 u120 120)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3589,Z7485,(R u1 Z91 1)⟩,⟨Z821,Z5065,Z821,Z821⟩,⟨Z1628,(R Z6317 u104 104),Z1628,Z1628⟩,⟨Z2681,Z7005,Z2681,Z2681⟩⟩,⟨⟨Z382,Z3799,(R (R Z7716 u44 44) u108 108),Z382⟩,⟨(R Z1039 u82 82),(R Z5214 u86 86),(R Z1039 u82 82),(R Z1039 u82 82)⟩,⟨(R u37 Z1885 37),Z6593,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R u121 Z2939 121),Z7114,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R Z589 u44 44),Z4136,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1324,Z5571,Z1324,Z1324⟩,⟨(R Z2219 u108 108),(R (R Z6757 u44 44) u108 108),(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨(R u118 Z3199 118),(R (R Z7231 u44 44) u108 108),(R u118 Z3199 118),(R u118 Z3199 118)⟩⟩,⟨⟨(R Z719 u110 110),Z4664,(R Z719 u110 110),(R Z719 u110 110)⟩,⟨Z1500,(R (R Z6076 u44 44) u108 108),Z1500,Z1500⟩,⟨(R u46 Z2450 46),(R Z6862 u104 104),(R u46 Z2450 46),(R u46 Z2450 46)⟩,⟨Z3375,Z7361,Z3375,Z3375⟩⟩⟩,⟨⟨⟨Z141,Z3633,(R Z7530 u82 82),Z141⟩,⟨Z888,(R Z5089 u86 86),Z888,Z888⟩,⟨Z1651,(R (R Z6372 u82 82) u104 104),Z1651,Z1651⟩,⟨(R (R u118 (R (R Z2802 u86 86) u117 117) 118) u120 120),(R Z7039 u82 82),(R (R u118 (R (R Z2802 u86 86) u117 117) 118) u120 120),(R (R u118 (R (R Z2802 u86 86) u117 117) 118) u120 120)⟩⟩,⟨⟨(R u1 Z417 1),Z3859,(R (R Z7752 u44 44) u108 108),(R u1 Z417 1)⟩,⟨Z1167,Z5333,Z1167,Z1167⟩,⟨(R u37 Z1962 37),(R (R Z6637 u44 44) u108 108),(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨(R u121 Z2974 121),Z7144,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z621,Z4252,Z621,Z621⟩,⟨(R u91 Z1378 91),Z5737,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R Z2325 u110 110),Z6778,(R Z2325 u110 110),(R Z2325 u110 110)⟩,⟨Z3260,Z7264,Z3260,Z3260⟩⟩,⟨⟨Z744,(R Z4761 u8 8),Z744,Z744⟩,⟨Z1518,(R (R Z6141 u44 44) u108 108),Z1518,Z1518⟩,⟨Z2541,Z6899,Z2541,Z2541⟩,⟨Z3418,Z7390,Z3418,Z3418⟩⟩⟩,⟨⟨⟨Z189,Z3694,(R (R Z7636 u44 44) u108 108),Z189⟩,⟨(R u91 Z964 91),Z5116,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R (R Z1733 u36 36) u38 38),(R Z6463 u104 104),(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨(R (R Z2853 u117 117) u120 120),Z7059,(R (R Z2853 u117 117) u120 120),(R (R Z2853 u117 117) u120 120)⟩⟩,⟨⟨(R Z485 u2 2),Z3882,Z7787,(R Z485 u2 2)⟩,⟨Z1194,Z5400,Z1194,Z1194⟩,⟨(R u57 Z2076 57),Z6715,(R u57 Z2076 57),(R u57 Z2076 57)⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7173,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R Z670 u69 69),Z4420,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u27 Z1398 27),Z5894,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2389,(R (R Z6798 u82 82) u104 104),Z2389,Z2389⟩,⟨(R u56 Z3279 56),Z7296,(R u56 Z3279 56),(R u56 Z3279 56)⟩⟩,⟨⟨Z766,(R (R (R Z4803 u8 8) u36 36) u86 86),Z766,Z766⟩,⟨(R Z1548 u86 86),(R Z6204 u104 104),(R Z1548 u86 86),(R Z1548 u86 86)⟩,⟨Z2604,Z6937,Z2604,Z2604⟩,⟨Z3469,Z7429,Z3469,Z3469⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3542,(R Z7463 u104 104),(R u65 Z32 65)⟩,⟨(R Z803 u8 8),(R Z4887 u8 8),(R Z803 u8 8),(R Z803 u8 8)⟩,⟨(R u91 Z1591 91),Z6285,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2649,Z6982,Z2649,Z2649⟩⟩,⟨⟨(R Z322 u8 8),Z3757,Z7678,(R Z322 u8 8)⟩,⟨Z1011,Z5173,Z1011,Z1011⟩,⟨Z1847,(R (R Z6542 u44 44) u108 108),Z1847,Z1847⟩,⟨(R u57 Z2920 57),(R Z7086 u82 82),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u91 Z555 91),(R Z4048 u8 8),Z7848,(R u91 Z555 91)⟩,⟨(R Z1252 u120 120),(R (R Z5466 u36 36) u86 86),(R Z1252 u120 120),(R Z1252 u120 120)⟩,⟨(R Z2168 u110 110),Z6743,(R Z2168 u110 110),(R Z2168 u110 110)⟩,⟨(R u121 Z3143 121),Z7201,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨(R u46 Z690 46),(R Z4564 u36 36),(R u46 Z690 46),(R u46 Z690 46)⟩,⟨(R Z1469 u21 21),Z6021,(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨Z2431,Z6844,Z2431,Z2431⟩,⟨Z3326,(R (R Z7336 u44 44) u108 108),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3599,(R (R Z7504 u82 82) u104 104),(R u1 Z101 1)⟩,⟨Z825,Z5074,Z825,Z825⟩,⟨Z1635,(R (R Z6321 u44 44) u108 108),Z1635,Z1635⟩,⟨Z2688,(R Z7012 u104 104),Z2688,Z2688⟩⟩,⟨⟨Z390,Z3826,(R (R Z7734 u44 44) u108 108),Z390⟩,⟨(R (R (R u85 (R Z1091 u69 69) 85) u86 86) u117 117),Z5261,(R (R (R u85 (R Z1091 u69 69) 85) u86 86) u117 117),(R (R (R u85 (R Z1091 u69 69) 85) u86 86) u117 117)⟩,⟨(R u101 Z1891 101),(R (R (R Z6603 u44 44) u104 104) u108 108),(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R u121 Z2943 121),Z7124,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z596,(R Z4152 u36 36),Z596,Z596⟩,⟨(R Z1354 u82 82),(R Z5608 u36 36),(R Z1354 u82 82),(R Z1354 u82 82)⟩,⟨Z2276,Z6763,Z2276,Z2276⟩,⟨Z3219,Z7239,Z3219,Z3219⟩⟩,⟨⟨(R Z723 u110 110),Z4684,(R Z723 u110 110),(R Z723 u110 110)⟩,⟨Z1504,Z6108,Z1504,Z1504⟩,⟨(R (R (R Z2482 u104 104) u108 108) u110 110),(R (R Z6868 u44 44) u108 108),(R (R (R Z2482 u104 104) u108 108) u110 110),(R (R (R Z2482 u104 104) u108 108) u110 110)⟩,⟨Z3382,Z7366,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R (R (R Z164 u2 2) u8 8) u36 36),Z3641,(R Z7537 u82 82),(R (R (R Z164 u2 2) u8 8) u36 36)⟩,⟨Z898,(R Z5093 u86 86),Z898,Z898⟩,⟨Z1655,(R Z6384 u82 82),Z1655,Z1655⟩,⟨(R u56 Z2807 56),Z7044,(R u56 Z2807 56),(R u56 Z2807 56)⟩⟩,⟨⟨(R u65 Z437 65),Z3863,Z7764,(R u65 Z437 65)⟩,⟨(R u85 Z1176 85),Z5354,(R u85 Z1176 85),(R u85 Z1176 85)⟩,⟨(R u37 Z1972 37),(R (R Z6647 u44 44) u108 108),(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R u121 Z2978 121),(R Z7150 u104 104),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z642,Z4304,Z642,Z642⟩,⟨(R u91 Z1382 91),(R Z5769 u36 36),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u46 Z2341 46),Z6783,(R u46 Z2341 46),(R u46 Z2341 46)⟩,⟨Z3265,(R Z7270 u104 104),Z3265,Z3265⟩⟩,⟨⟨Z751,(R Z4777 u8 8),Z751,Z751⟩,⟨Z1526,Z6156,Z1526,Z1526⟩,⟨(R Z2562 u54 54),Z6906,(R Z2562 u54 54),(R Z2562 u54 54)⟩,⟨Z3436,(R Z7400 u82 82),Z3436,Z3436⟩⟩⟩,⟨⟨⟨Z193,Z3716,Z7647,Z193⟩,⟨(R u91 Z973 91),Z5126,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1752,(R (R Z6467 u44 44) u108 108),Z1752,Z1752⟩,⟨(R Z2858 u117 117),Z7064,(R Z2858 u117 117),(R Z2858 u117 117)⟩⟩,⟨⟨Z504,(R Z3976 u8 8),Z7793,Z504⟩,⟨(R u56 Z1205 56),Z5415,(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨(R u121 Z2096 121),(R Z6723 u104 104),(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R Z3075 u44 44),Z7178,(R Z3075 u44 44),(R Z3075 u44 44)⟩⟩,⟨⟨Z674,Z4436,Z674,Z674⟩,⟨(R u27 Z1402 27),Z5969,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2403,(R Z6805 u82 82),Z2403,Z2403⟩,⟨(R u56 Z3284 56),Z7303,(R u56 Z3284 56),(R u56 Z3284 56)⟩⟩,⟨⟨Z772,(R Z4819 u8 8),Z772,Z772⟩,⟨(R u27 Z1554 27),Z6228,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2616,Z6942,Z2616,Z2616⟩,⟨Z3475,(R (R Z7437 u44 44) u108 108),Z3475,Z3475⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3493,(R (R Z7446 u44 44) u108 108),(R u1 Z15 1)⟩,⟨Z778,(R Z4852 u8 8),Z778,Z778⟩,⟨(R u27 Z1565 27),(R Z6240 u82 82),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2627,(R (R Z6951 u82 82) u104 104),Z2627,Z2627⟩⟩,⟨⟨(R (R (R Z269 u2 2) u8 8) u38 38),Z3724,Z7655,(R (R (R Z269 u2 2) u8 8) u38 38)⟩,⟨Z989,Z5136,Z989,Z989⟩,⟨Z1763,Z6488,Z1763,Z1763⟩,⟨(R u56 Z2868 56),Z7071,(R u56 Z2868 56),(R u56 Z2868 56)⟩⟩,⟨⟨Z510,(R Z4000 u8 8),(R Z7808 u104 104),Z510⟩,⟨(R u56 Z1216 56),(R Z5434 u86 86),(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨Z2117,Z6730,Z2117,Z2117⟩,⟨Z3100,Z7186,Z3100,Z3100⟩⟩,⟨⟨Z679,Z4496,Z679,Z679⟩,⟨(R u91 Z1423 91),Z5985,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2414,Z6824,Z2414,Z2414⟩,⟨Z3302,(R Z7310 u82 82),Z3302,Z3302⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3568,(R (R Z7470 u44 44) u108 108),(R u65 Z65 65)⟩,⟨Z809,Z4908,Z809,Z809⟩,⟨Z1606,Z6304,Z1606,Z1606⟩,⟨(R u56 Z2658 56),(R Z6993 u104 104),(R u56 Z2658 56),(R u56 Z2658 56)⟩⟩,⟨⟨(R Z347 u69 69),Z3784,Z7693,(R Z347 u69 69)⟩,⟨Z1032,Z5184,Z1032,Z1032⟩,⟨(R (R Z1866 u104 104) u108 108),Z6562,(R (R Z1866 u104 104) u108 108),(R (R Z1866 u104 104) u108 108)⟩,⟨(R u121 Z2931 121),(R Z7093 u82 82),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z570,(R Z4084 u36 36),Z570,Z570⟩,⟨(R u57 (R u27 Z1269 27) 57),(R Z5481 u86 86),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R Z2193 u44 44),Z6749,(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨(R u46 Z3174 46),(R (R (R Z7208 u44 44) u82 82) u108 108),(R u46 Z3174 46),(R u46 Z3174 46)⟩⟩,⟨⟨Z702,(R Z4588 u36 36),Z702,Z702⟩,⟨Z1476,Z6060,Z1476,Z1476⟩,⟨(R u46 Z2437 46),Z6851,(R u46 Z2437 46),(R u46 Z2437 46)⟩,⟨Z3351,(R (R Z7346 u44 44) u108 108),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3613,(R Z7513 u82 82),(R u65 Z118 65)⟩,⟨Z830,Z5079,Z830,Z830⟩,⟨Z1643,Z6343,Z1643,Z1643⟩,⟨(R Z2698 u120 120),(R (R Z7020 u44 44) u108 108),(R Z2698 u120 120),(R Z2698 u120 120)⟩⟩,⟨⟨(R Z402 u104 104),Z3833,(R (R (R Z7741 u44 44) u104 104) u108 108),(R Z402 u104 104)⟩,⟨Z1107,Z5312,Z1107,Z1107⟩,⟨(R u118 (R u101 Z1937 101) 118),(R Z6616 u104 104),(R u118 (R u101 Z1937 101) 118),(R u118 (R u101 Z1937 101) 118)⟩,⟨(R u57 Z2950 57),Z7132,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R Z613 u108 108),Z4172,(R Z613 u108 108),(R Z613 u108 108)⟩,⟨(R u27 Z1363 27),Z5700,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R u37 Z2290 37),Z6769,(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨Z3245,Z7253,Z3245,Z3245⟩⟩,⟨⟨Z731,(R Z4733 u8 8),Z731,Z731⟩,⟨Z1509,(R Z6116 u82 82),Z1509,Z1509⟩,⟨(R u57 Z2490 57),Z6880,(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3401,(R Z7375 u104 104),Z3401,Z3401⟩⟩⟩,⟨⟨⟨Z181,Z3661,(R (R Z7544 u82 82) u104 104),Z181⟩,⟨(R Z908 u2 2),(R Z5101 u86 86),(R Z908 u2 2),(R Z908 u2 2)⟩,⟨(R u37 (R u1 Z1672 1) 37),(R Z6399 u82 82),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R u56 Z2815 56),Z7051,(R u56 Z2815 56),(R u56 Z2815 56)⟩⟩,⟨⟨Z471,Z3874,(R Z7772 u104 104),Z471⟩,⟨Z1182,Z5372,Z1182,Z1182⟩,⟨(R u101 Z1997 101),Z6688,(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨(R u57 (R u27 Z3003 27) 57),(R (R Z7157 u44 44) u108 108),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z654,(R (R Z4332 u36 36) u86 86),Z654,Z654⟩,⟨(R u91 Z1388 91),Z5815,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u46 (R Z2351 u38 38) 46),Z6789,(R u46 (R Z2351 u38 38) 46),(R u46 (R Z2351 u38 38) 46)⟩,⟨Z3271,(R (R Z7277 u44 44) u108 108),Z3271,Z3271⟩⟩,⟨⟨Z757,(R Z4785 u8 8),Z757,Z757⟩,⟨Z1533,Z6185,Z1533,Z1533⟩,⟨(R u118 Z2578 118),(R Z6924 u104 104),(R u118 Z2578 118),(R u118 Z2578 118)⟩,⟨Z3445,(R Z7407 u82 82),Z3445,Z3445⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3509,Z7452,(R u65 Z21 65)⟩,⟨Z784,(R Z4871 u8 8),Z784,Z784⟩,⟨(R u27 Z1572 27),Z6249,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2641,Z6972,Z2641,Z2641⟩⟩,⟨⟨(R (R Z294 u69 69) u86 86),Z3746,(R Z7662 u104 104),(R (R Z294 u69 69) u86 86)⟩,⟨Z1000,(R Z5152 u36 36),Z1000,Z1000⟩,⟨(R Z1788 u36 36),(R (R Z6505 u44 44) u108 108),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u56 Z2878 56),Z7077,(R u56 Z2878 56),(R u56 Z2878 56)⟩⟩,⟨⟨(R u27 Z522 27),(R Z4016 u8 8),(R (R Z7823 u44 44) u108 108),(R u27 Z522 27)⟩,⟨Z1233,(R Z5443 u86 86),Z1233,Z1233⟩,⟨(R u46 Z2135 46),(R Z6734 u82 82),(R u46 Z2135 46),(R u46 Z2135 46)⟩,⟨(R u57 Z3106 57),Z7192,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z683,Z4524,Z683,Z683⟩,⟨(R u91 Z1427 91),(R Z5998 u104 104),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2420,(R (R Z6832 u44 44) u108 108),Z2420,Z2420⟩,⟨(R Z3312 u120 120),(R Z7315 u82 82),(R Z3312 u120 120),(R Z3312 u120 120)⟩⟩⟩,⟨⟨⟨Z88,Z3575,Z7481,Z88⟩,⟨Z817,(R Z4959 u86 86),Z817,Z817⟩,⟨Z1621,Z6311,Z1621,Z1621⟩,⟨(R Z2671 u36 36),(R Z7001 u104 104),(R Z2671 u36 36),(R Z2671 u36 36)⟩⟩,⟨⟨(R Z352 u69 69),Z3791,(R (R (R Z7705 u44 44) u104 104) u108 108),(R Z352 u69 69)⟩,⟨(R Z1036 u82 82),Z5192,(R Z1036 u82 82),(R Z1036 u82 82)⟩,⟨(R u37 Z1879 37),(R (R Z6575 u44 44) u108 108),(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R u121 Z2936 121),(R Z7110 u104 104),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z582,Z4124,Z582,Z582⟩,⟨(R u121 (R u91 Z1295 91) 121),(R Z5508 u86 86),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2211,Z6754,Z2211,Z2211⟩,⟨(R u118 Z3193 118),Z7228,(R u118 Z3193 118),(R u118 Z3193 118)⟩⟩,⟨⟨Z709,Z4632,Z709,Z709⟩,⟨(R u85 Z1487 85),(R Z6072 u104 104),(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨Z2444,(R Z6858 u104 104),Z2444,Z2444⟩,⟨Z3359,(R (R Z7355 u44 44) u108 108),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3619,(R (R (R Z7524 u44 44) u82 82) u108 108),(R u65 Z129 65)⟩,⟨(R u85 (R u65 Z875 65) 85),Z5085,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨Z1648,(R Z6364 u82 82),Z1648,Z1648⟩,⟨(R (R Z2722 u21 21) u54 54),Z7036,(R (R Z2722 u21 21) u54 54),(R (R Z2722 u21 21) u54 54)⟩⟩,⟨⟨Z406,Z3841,(R Z7747 u104 104),Z406⟩,⟨Z1148,(R Z5318 u86 86),Z1148,Z1148⟩,⟨(R u37 Z1959 37),(R Z6626 u104 104),(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨(R u57 Z2955 57),(R Z7137 u104 104),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R Z617 u108 108),(R Z4216 u36 36),(R Z617 u108 108),(R Z617 u108 108)⟩,⟨(R u27 Z1375 27),(R Z5710 u36 36),(R u27 Z1375 27),(R u27 Z1375 27)⟩,⟨(R u101 Z2317 101),Z6774,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨Z3257,(R (R Z7258 u44 44) u108 108),Z3257,Z3257⟩⟩,⟨⟨Z738,(R Z4757 u8 8),Z738,Z738⟩,⟨Z1514,Z6132,Z1514,Z1514⟩,⟨(R u121 Z2523 121),(R (R Z6894 u44 44) u108 108),(R u121 Z2523 121),(R u121 Z2523 121)⟩,⟨Z3413,(R (R Z7381 u44 44) u108 108),Z3413,Z3413⟩⟩⟩,⟨⟨⟨Z186,Z3690,(R (R (R Z7550 u44 44) u82 82) u108 108),Z186⟩,⟨(R u27 Z941 27),Z5112,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u101 (R u65 Z1703 65) 101),Z6459,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2824,Z7056,Z2824,Z2824⟩⟩,⟨⟨(R Z480 u2 2),Z3879,(R (R Z7778 u44 44) u108 108),(R Z480 u2 2)⟩,⟨(R u85 Z1188 85),Z5388,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R u56 Z2019 56),Z6712,(R u56 Z2019 56),(R u56 Z2019 56)⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7168,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R Z666 u69 69),(R Z4368 u86 86),(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u91 Z1393 91),Z5852,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2382,(R Z6795 u82 82),Z2382,Z2382⟩,⟨Z3276,Z7288,Z3276,Z3276⟩⟩,⟨⟨Z761,(R Z4792 u8 8),Z761,Z761⟩,⟨Z1542,Z6194,Z1542,Z1542⟩,⟨Z2594,Z6934,Z2594,Z2594⟩,⟨Z3463,Z7425,Z3463,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3536,Z7457,(R u65 Z26 65)⟩,⟨(R Z798 u8 8),(R Z4882 u8 8),(R Z798 u8 8),(R Z798 u8 8)⟩,⟨(R u91 Z1585 91),(R (R Z6265 u44 44) u108 108),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2646,Z6977,Z2646,Z2646⟩⟩,⟨⟨(R (R Z298 u69 69) u86 86),Z3752,(R (R Z7669 u44 44) u108 108),(R (R Z298 u69 69) u86 86)⟩,⟨Z1005,Z5165,Z1005,Z1005⟩,⟨Z1814,Z6536,Z1814,Z1814⟩,⟨(R u56 (R Z2882 u54 54) 56),(R Z7083 u82 82),(R u56 (R Z2882 u54 54) 56),(R u56 (R Z2882 u54 54) 56)⟩⟩,⟨⟨(R u91 Z548 91),(R Z4032 u8 8),(R (R Z7829 u44 44) u108 108),(R u91 Z548 91)⟩,⟨(R (R Z1249 u86 86) u120 120),(R Z5457 u86 86),(R (R Z1249 u86 86) u120 120),(R (R Z1249 u86 86) u120 120)⟩,⟨(R (R Z2165 u108 108) u110 110),Z6739,(R (R Z2165 u108 108) u110 110),(R (R Z2165 u108 108) u110 110)⟩,⟨(R u121 Z3132 121),Z7197,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨(R u46 Z687 46),Z4552,(R u46 Z687 46),(R u46 Z687 46)⟩,⟨Z1446,Z6009,Z1446,Z1446⟩,⟨Z2428,(R Z6840 u104 104),Z2428,Z2428⟩,⟨Z3317,Z7333,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3591,Z7488,(R u1 Z92 1)⟩,⟨Z822,Z5066,Z822,Z822⟩,⟨Z1630,(R Z6318 u104 104),Z1630,Z1630⟩,⟨Z2682,Z7008,Z2682,Z2682⟩⟩,⟨⟨Z384,Z3800,(R (R Z7717 u44 44) u108 108),Z384⟩,⟨(R Z1041 u82 82),(R Z5215 u86 86),(R Z1041 u82 82),(R Z1041 u82 82)⟩,⟨(R (R u37 Z1888 37) u38 38),Z6596,(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,⟨(R u121 Z2940 121),Z7116,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R Z590 u44 44),Z4140,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1329,Z5579,Z1329,Z1329⟩,⟨(R Z2220 u108 108),Z6759,(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨(R u118 Z3202 118),Z7233,(R u118 Z3202 118),(R u118 Z3202 118)⟩⟩,⟨⟨(R Z720 u110 110),Z4669,(R Z720 u110 110),(R Z720 u110 110)⟩,⟨Z1501,Z6088,Z1501,Z1501⟩,⟨(R u46 Z2451 46),(R (R Z6864 u44 44) u108 108),(R u46 Z2451 46),(R u46 Z2451 46)⟩,⟨Z3376,(R Z7362 u104 104),Z3376,Z3376⟩⟩⟩,⟨⟨⟨Z149,Z3635,(R (R Z7531 u82 82) u104 104),Z149⟩,⟨Z890,(R Z5090 u86 86),Z890,Z890⟩,⟨Z1652,(R (R (R Z6373 u44 44) u82 82) u108 108),Z1652,Z1652⟩,⟨(R (R u118 (R (R Z2803 u86 86) u117 117) 118) u120 120),Z7041,(R (R u118 (R (R Z2803 u86 86) u117 117) 118) u120 120),(R (R u118 (R (R Z2803 u86 86) u117 117) 118) u120 120)⟩⟩,⟨⟨(R u1 Z424 1),Z3860,(R (R Z7753 u44 44) u108 108),(R u1 Z424 1)⟩,⟨(R Z1170 u21 21),Z5338,(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨(R u37 Z1969 37),(R (R Z6639 u44 44) u108 108),(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R u121 Z2975 121),(R (R (R Z7145 u44 44) u104 104) u108 108),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z625,(R Z4276 u36 36),Z625,Z625⟩,⟨(R u91 Z1379 91),Z5751,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u46 Z2330 46),(R Z6779 u82 82),(R u46 Z2330 46),(R u46 Z2330 46)⟩,⟨Z3262,(R (R (R Z7265 u44 44) u104 104) u108 108),Z3262,Z3262⟩⟩,⟨⟨Z746,(R Z4765 u8 8),Z746,Z746⟩,⟨Z1521,(R (R Z6142 u44 44) u108 108),Z1521,Z1521⟩,⟨Z2551,Z6900,Z2551,Z2551⟩,⟨Z3420,Z7393,Z3420,Z3420⟩⟩⟩,⟨⟨⟨Z190,Z3696,Z7643,Z190⟩,⟨(R u91 Z967 91),Z5121,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R (R (R Z1734 u2 2) u36 36) u38 38),(R Z6464 u104 104),(R (R (R Z1734 u2 2) u36 36) u38 38),(R (R (R Z1734 u2 2) u36 36) u38 38)⟩,⟨(R (R Z2854 u117 117) u120 120),(R Z7060 u104 104),(R (R Z2854 u117 117) u120 120),(R (R Z2854 u117 117) u120 120)⟩⟩,⟨⟨Z488,Z3885,Z7789,Z488⟩,⟨Z1199,Z5401,Z1199,Z1199⟩,⟨(R u57 Z2080 57),Z6716,(R u57 Z2080 57),(R u57 Z2080 57)⟩,⟨Z3052,(R Z7174 u82 82),Z3052,Z3052⟩⟩,⟨⟨Z671,Z4424,Z671,Z671⟩,⟨(R u27 Z1399 27),Z5961,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2392,(R (R (R Z6799 u44 44) u82 82) u108 108),Z2392,Z2392⟩,⟨Z3280,Z7297,Z3280,Z3280⟩⟩,⟨⟨Z768,(R (R Z4806 u8 8) u86 86),Z768,Z768⟩,⟨Z1549,(R (R Z6205 u44 44) u108 108),Z1549,Z1549⟩,⟨Z2606,(R Z6938 u104 104),Z2606,Z2606⟩,⟨Z3470,Z7430,Z3470,Z3470⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3546,(R Z7464 u104 104),(R u65 Z33 65)⟩,⟨Z804,(R Z4888 u8 8),Z804,Z804⟩,⟨(R u91 Z1592 91),Z6289,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2651,Z6983,Z2651,Z2651⟩⟩,⟨⟨(R Z323 u8 8),Z3763,Z7680,(R Z323 u8 8)⟩,⟨Z1014,Z5175,Z1014,Z1014⟩,⟨Z1848,(R (R Z6544 u44 44) u108 108),Z1848,Z1848⟩,⟨(R u57 Z2924 57),(R (R Z7087 u82 82) u104 104),(R u57 Z2924 57),(R u57 Z2924 57)⟩⟩,⟨⟨(R u91 Z557 91),Z4052,Z7851,(R u91 Z557 91)⟩,⟨(R (R Z1253 u86 86) u120 120),(R Z5476 u86 86),(R (R Z1253 u86 86) u120 120),(R (R Z1253 u86 86) u120 120)⟩,⟨(R (R Z2169 u108 108) u110 110),Z6744,(R (R Z2169 u108 108) u110 110),(R (R Z2169 u108 108) u110 110)⟩,⟨(R u121 Z3144 121),(R Z7203 u82 82),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨(R u46 Z691 46),(R Z4568 u36 36),(R u46 Z691 46),(R u46 Z691 46)⟩,⟨Z1470,Z6036,Z1470,Z1470⟩,⟨Z2432,Z6846,Z2432,Z2432⟩,⟨Z3327,Z7338,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3602,(R (R (R Z7505 u44 44) u82 82) u108 108),(R u1 Z103 1)⟩,⟨Z826,Z5075,Z826,Z826⟩,⟨Z1636,Z6333,Z1636,Z1636⟩,⟨Z2689,(R Z7014 u104 104),Z2689,Z2689⟩⟩,⟨⟨Z391,Z3827,Z7736,Z391⟩,⟨(R (R (R u85 (R Z1092 u69 69) 85) u86 86) u117 117),(R Z5270 u36 36),(R (R (R u85 (R Z1092 u69 69) 85) u86 86) u117 117),(R (R (R u85 (R Z1092 u69 69) 85) u86 86) u117 117)⟩,⟨(R u101 Z1894 101),(R (R (R Z6604 u44 44) u104 104) u108 108),(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨(R u121 Z2945 121),Z7126,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z602,Z4156,Z602,Z602⟩,⟨(R Z1355 u82 82),(R Z5663 u36 36),(R Z1355 u82 82),(R Z1355 u82 82)⟩,⟨(R u46 (R u37 Z2278 37) 46),Z6764,(R u46 (R u37 Z2278 37) 46),(R u46 (R u37 Z2278 37) 46)⟩,⟨Z3233,(R (R Z7241 u44 44) u108 108),Z3233,Z3233⟩⟩,⟨⟨Z724,Z4700,Z724,Z724⟩,⟨Z1505,Z6110,Z1505,Z1505⟩,⟨(R (R (R Z2483 u104 104) u108 108) u110 110),Z6874,(R (R (R Z2483 u104 104) u108 108) u110 110),(R (R (R Z2483 u104 104) u108 108) u110 110)⟩,⟨Z3384,Z7369,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u36 36),Z3642,(R Z7538 u82 82),(R (R Z165 u2 2) u36 36)⟩,⟨Z901,(R Z5095 u86 86),Z901,Z901⟩,⟨Z1656,(R Z6385 u82 82),Z1656,Z1656⟩,⟨(R u56 Z2808 56),(R Z7045 u104 104),(R u56 Z2808 56),(R u56 Z2808 56)⟩⟩,⟨⟨(R u65 Z441 65),Z3864,Z7765,(R u65 Z441 65)⟩,⟨(R u85 Z1177 85),Z5356,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R u37 Z1973 37),(R (R Z6648 u44 44) u108 108),(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R u121 Z2979 121),(R Z7151 u104 104),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z643,Z4312,Z643,Z643⟩,⟨(R u91 Z1383 91),(R Z5788 u36 36),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u46 Z2342 46),Z6784,(R u46 Z2342 46),(R u46 Z2342 46)⟩,⟨(R u56 Z3266 56),(R Z7271 u104 104),(R u56 Z3266 56),(R u56 Z3266 56)⟩⟩,⟨⟨Z752,(R Z4781 u8 8),Z752,Z752⟩,⟨Z1527,Z6164,Z1527,Z1527⟩,⟨(R Z2563 u54 54),(R Z6909 u104 104),(R Z2563 u54 54),(R Z2563 u54 54)⟩,⟨Z3437,(R Z7401 u82 82),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),Z3718,Z7648,(R u37 (R u1 Z201 1) 37)⟩,⟨(R u91 Z977 91),Z5127,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1759,(R (R Z6468 u44 44) u108 108),Z1759,Z1759⟩,⟨(R u56 Z2864 56),Z7066,(R u56 Z2864 56),(R u56 Z2864 56)⟩⟩,⟨⟨Z506,(R Z3984 u8 8),(R (R (R Z7798 u44 44) u104 104) u108 108),Z506⟩,⟨(R u56 Z1208 56),Z5417,(R u56 Z1208 56),(R u56 Z1208 56)⟩,⟨(R u121 Z2100 121),(R (R Z6724 u44 44) u108 108),(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R Z3076 u44 44),Z7179,(R Z3076 u44 44),(R Z3076 u44 44)⟩⟩,⟨⟨(R u46 Z675 46),Z4452,(R u46 Z675 46),(R u46 Z675 46)⟩,⟨(R u27 Z1403 27),(R Z5973 u82 82),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2404,Z6819,Z2404,Z2404⟩,⟨Z3291,Z7305,Z3291,Z3291⟩⟩,⟨⟨Z773,(R Z4831 u8 8),Z773,Z773⟩,⟨(R u27 Z1558 27),Z6229,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2619,Z6944,Z2619,Z2619⟩,⟨Z3479,Z7440,Z3479,Z3479⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37395 ok37395)
