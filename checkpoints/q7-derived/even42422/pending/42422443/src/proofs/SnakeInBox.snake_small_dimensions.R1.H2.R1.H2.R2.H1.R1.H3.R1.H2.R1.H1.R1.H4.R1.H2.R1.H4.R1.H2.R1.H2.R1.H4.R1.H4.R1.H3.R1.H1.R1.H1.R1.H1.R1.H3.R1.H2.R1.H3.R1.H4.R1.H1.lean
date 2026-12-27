import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H4_R1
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
private def s28536 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 3522857) (lf 155655) (lf 155655)) (node (lf 10920940888539839889416) (lf 1144050654123114616) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 1925259) (lf 103366106054716) (lf 1925259) (lf 1925259)) (node (lf 9150634525732254580904) (lf 990906273405468740) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 14027071625) (lf 1008889888743620632) (lf 14027071625) (lf 14027071625)) (node (lf 1482805) (lf 900822190524940316) (lf 1482805) (lf 1482805)) (node (lf 118211661586583) (lf 8781388844198808289288) (lf 118211661586583) (lf 118211661586583)) (lf 13577312605488510992464)) (node (node (lf 8043618172539944263818) (lf 1135014319756378152) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 35738222026805) (lf 123158725492832) (lf 35738222026805) (lf 35738222026805)) (node (lf 4649011904371877330974) (lf 7674737325460087685134) (lf 4649011904371877330974) (lf 4649011904371877330974)) (lf 1040503)) (node (node (lf 53330676293663) (lf 1135012668542779456) (lf 53330676293663) (lf 53330676293663)) (node (lf 11806492703664571351072) (lf 1117024662405972080) (lf 11806492703664571351072) (lf 11806492703664571351072)) (node (lf 59930430971973) (lf 8117504229121800667168) (lf 59930430971973) (lf 59930430971973)) (lf 70927023726687))) (node (node (node (lf 1597579) (lf 3440961) (lf 1597579) (lf 1597579)) (node (lf 32438747488291) (lf 1144008873553674264) (lf 32438747488291) (lf 32438747488291)) (node (lf 14027448519) (lf 127551335628868) (lf 14027448519) (lf 14027448519)) (node (lf 139104396091627) (lf 1071984262045827140) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 28589181566994) (lf 878300893853155356) (lf 28589181566994) (lf 28589181566994)) (node (lf 1515699) (lf 8265105201110486532124) (lf 1515699) (lf 1515699)) (node (lf 8120967193) (lf 1152996279988027400) (lf 8120967193) (lf 8120967193)) (lf 141303419347153)) (node (node (lf 6241394717) (lf 138551552737404) (lf 6241394717) (lf 6241394717)) (node (lf 106115557187741) (lf 900825490267832366) (lf 106115557187741) (lf 106115557187741)) (node (lf 9371950412022486253726) (lf 8117288053041151606810) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 2056315)) (node (node (lf 15100813469) (lf 139651399639166) (lf 15100813469) (lf 15100813469)) (node (lf 1630403) (lf 8855473108646722584676) (lf 1630403) (lf 1630403)) (node (lf 1099008066820260004) (lf 990882084149559332) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 2105473))) (node (node (node (lf 13355786375) (lf 3359091) (lf 13355786375) (lf 13355786375)) (node (lf 11745419407) (lf 9150548914451132366872) (lf 11745419407) (lf 11745419407)) (node (lf 7516979281) (lf 1112516665268830288) (lf 7516979281) (lf 7516979281)) (node (lf 9298240007367613317292) (lf 9445732879214366670928) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 10671546503) (lf 1080949681804935196) (lf 10671546503) (lf 10671546503)) (node (lf 3825639465) (lf 1144024267119116318) (lf 3825639465) (lf 3825639465)) (node (lf 9224371956933029675162) (lf 720654008523685902) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 2023635)) (node (node (lf 120958896832669) (lf 963877534721294388) (lf 120958896832669) (lf 120958896832669)) (node (lf 139100905906333) (lf 1144024269400817728) (lf 139100905906333) (lf 139100905906333)) (node (lf 53332555735073) (lf 1044919782925172762) (lf 53332555735073) (lf 53332555735073)) (lf 70926889492573)) (node (node (lf 54978266046498) (lf 1135024766928781398) (lf 54978266046498) (lf 54978266046498)) (node (lf 7896134315035445444742) (lf 936823497270362120) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 9076870067985174806694) (lf 108856349327402) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 70926621089889))) (node (node (node (lf 1171595) (lf 3408255) (lf 1171595) (lf 1171595)) (node (lf 1417385) (lf 8486258964412544385052) (lf 1417385) (lf 1417385)) (node (lf 6241820741) (lf 6936669400828223897608) (lf 6241820741) (lf 6241820741)) (lf 9372026984762366017710)) (node (node (lf 101165338640520) (lf 1116999920575774750) (lf 101165338640520) (lf 101165338640520)) (node (lf 1531963) (lf 9150620980841263448104) (lf 1531963) (lf 1531963)) (node (lf 139103322218653) (lf 999877188910399502) (lf 139103322218653) (lf 139103322218653)) (lf 8389566517)) (node (node (lf 105014032031887) (lf 1116999922454822970) (lf 105014032031887) (lf 105014032031887)) (node (lf 12953575611) (lf 1008923977697722454) (lf 12953575611) (lf 12953575611)) (node (lf 1153045214564942032) (lf 87965493968928) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 141304224719069)) (node (node (lf 8412526040113757855876) (lf 1117018061242564708) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 745539) (lf 990890334647713818) (lf 745539) (lf 745539)) (node (lf 132506789404873) (lf 999902477678051388) (lf 132506789404873) (lf 132506789404873)) (lf 141303956250849)))) (node (node (node (node (lf 36286165565446) (lf 3391797) (lf 36286165565446) (lf 36286165565446)) (node (lf 11342766245) (lf 774704908015468568) (lf 11342766245) (lf 11342766245)) (node (lf 15906611405) (lf 108863664209988) (lf 15906611405) (lf 15906611405)) (node (lf 7315742763) (lf 1071971067906097220) (lf 7315742763) (lf 7315742763))) (node (node (lf 1204243) (lf 1035935126880305176) (lf 1204243) (lf 1204243)) (node (lf 93091568025198314593337380) (lf 8265006121918684200988) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1108003719927611542) (lf 7305757404690416893960) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 141303419363565)) (node (node (lf 2214830107) (lf 102266125246522) (lf 2214830107) (lf 2214830107)) (node (lf 68723570860085) (lf 139651399909502) (lf 68723570860085) (lf 68723570860085)) (node (lf 123710025162911) (lf 8117504219226196017166) (lf 123710025162911) (lf 123710025162911)) (lf 2023655)) (node (node (lf 288248520107065368) (lf 116561655914580) (lf 288248520107065368) (lf 288248520107065368)) (node (lf 106115557171361) (lf 1144052857240010876) (lf 106115557171361) (lf 106115557171361)) (node (lf 64328208785445) (lf 9445669802431304302624) (lf 64328208785445) (lf 64328208785445)) (lf 141304358985951))) (node (node (node (lf 7158066364012550996100) (lf 3514795) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 58278008938530) (lf 9298023787849274884120) (lf 58278008938530) (lf 58278008938530)) (node (lf 14966972615) (lf 130849266237491) (lf 14966972615) (lf 14966972615)) (node (lf 132507057823949) (lf 1153052355081388100) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 1237015) (lf 878307490923020316) (lf 1237015) (lf 1237015)) (node (lf 2023609) (lf 9298167905236374257692) (lf 2023609) (lf 2023609)) (node (lf 8255152219) (lf 8560226073697495678984) (lf 8255152219) (lf 8255152219)) (lf 17248952553)) (node (node (lf 499741) (lf 109964250431534) (lf 499741) (lf 499741)) (node (lf 139100906021045) (lf 900822192135553076) (lf 139100906021045) (lf 139100906021045)) (node (lf 70925010329693) (lf 7674584209669826576410) (lf 70925010329693) (lf 70925010329693)) (lf 17114833147)) (node (node (lf 123708011454617) (lf 1026937272601968724) (lf 123708011454617) (lf 123708011454617)) (node (lf 5637709890) (lf 9298276037806919712880) (lf 5637709890) (lf 5637709890)) (node (lf 108203214782563847118798886) (lf 1153011673150816292) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 70927023808625))) (node (node (node (lf 13355901063) (lf 3408249) (lf 13355901063) (lf 13355901063)) (node (lf 16040452239) (lf 9298239960631389061144) (lf 16040452239) (lf 16040452239)) (node (lf 15101206729) (lf 1153042462899437660) (lf 15101206729) (lf 15101206729)) (node (lf 62129856897071) (lf 8781650099156684619868) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 1253401) (lf 1134992877333479452) (lf 1253401) (lf 1253401)) (node (lf 8120705081) (lf 1008916278968844328) (lf 8120705081) (lf 8120705081)) (node (lf 68725987057693) (lf 9445453619753585475598) (lf 68725987057693) (lf 68725987057693)) (lf 2056371)) (node (node (lf 52229017165847) (lf 1080971125033140276) (lf 52229017165847) (lf 52229017165847)) (node (lf 9298023808194401632412) (lf 9298167925027583557696) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 8657838113) (lf 8560181047596826542106) (lf 8657838113) (lf 8657838113)) (lf 114852675792889672658419804)) (node (node (lf 99517413531813) (lf 1035951072684589152) (lf 99517413531813) (lf 99517413531813)) (node (lf 128107132035271) (lf 806234502782550030) (lf 128107132035271) (lf 128107132035271)) (node (lf 57731273498665) (lf 127550328700970) (lf 57731273498665) (lf 57731273498665)) (lf 141304359002361))) (node (node (node (lf 42882966872070) (lf 702645114081869848) (lf 42882966872070) (lf 42882966872070)) (node (lf 1974445) (lf 837764099160358940) (lf 1974445) (lf 1974445)) (node (lf 6241820741) (lf 8191047997842755108872) (lf 6241820741) (lf 6241820741)) (lf 1974385)) (node (node (lf 32437673631771) (lf 878297596123529256) (lf 32437673631771) (lf 32437673631771)) (node (lf 94905178124558541550665770) (lf 109963243782196) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 9298167940976811344028) (lf 7305757407988951777294) (lf 9298167940976811344028) (lf 9298167940976811344028)) (lf 16980582645)) (node (node (lf 122608365592719) (lf 109964250579008) (lf 122608365592719) (lf 122608365592719)) (node (lf 12819325103) (lf 1035951073020133472) (lf 12819325103) (lf 12819325103)) (node (lf 1153045214564843680) (lf 7305757417884556427296) (lf 1153045214564843680) (lf 1153045214564843680)) (lf 141304224522429)) (node (node (lf 15503532199) (lf 1144039659006836836) (lf 15503532199) (lf 15503532199)) (node (lf 1679555) (lf 87968916733984) (lf 1679555) (lf 1679555)) (node (lf 128108608430249) (lf 1153024867290349628) (lf 128108608430249) (lf 128108608430249)) (lf 9482770506747171569856)))) (node (node (node (node (lf 1335429) (lf 3359031) (lf 1335429) (lf 1335429)) (node (lf 12416524453) (lf 8264843990133075312664) (lf 12416524453) (lf 12416524453)) (node (lf 7449747535) (lf 114357195898948) (lf 7449747535) (lf 7449747535)) (node (lf 16846266603) (lf 1062970465587003460) (lf 16846266603) (lf 16846266603))) (node (node (lf 10403111059) (lf 1135014318682636312) (lf 10403111059) (lf 10403111059)) (node (lf 9002857885867424759972) (lf 954873082634993692) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 8120885333) (lf 9445579717244617195528) (lf 8120885333) (lf 8120885333)) (lf 132507192074449)) (node (node (lf 237595) (lf 13423370412) (lf 237595) (lf 237595)) (node (lf 68723839311901) (lf 1080987067414872160) (lf 68723839311901) (lf 68723839311901)) (node (lf 140202699612375) (lf 8191345238716696985614) (lf 140202699612375) (lf 140202699612375)) (lf 141303956283625)) (node (node (lf 10805829789) (lf 125357748936804) (lf 10805829789) (lf 10805829789)) (node (lf 141300197728417) (lf 9150593983432754987092) (lf 141300197728417) (lf 141300197728417)) (node (lf 130307497681061) (lf 8560289137286418513952) (lf 130307497681061) (lf 130307497681061)) (lf 140204578824415))) (node (node (node (lf 1006706695) (lf 3408231) (lf 1006706695) (lf 1006706695)) (node (lf 130304812884133) (lf 1026930676404617240) (lf 130304812884133) (lf 130304812884133)) (node (lf 14966972559) (lf 140749501890628) (lf 14966972559) (lf 14966972559)) (node (lf 139104127590605) (lf 9445669823322025230406) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 5838725143) (lf 954870333855924252) (lf 5838725143) (lf 5838725143)) (node (lf 1564839) (lf 8855473069064303984668) (lf 1564839) (lf 1564839)) (node (lf 14832853203) (lf 8560280116893024223240) (lf 14832853203) (lf 14832853203)) (lf 958563)) (node (node (lf 103914654638235) (lf 1080971124630487086) (lf 103914654638235) (lf 103914654638235)) (node (lf 106115557138589) (lf 8486511179185817124916) (lf 106115557138589) (lf 106115557138589)) (node (lf 6510338081) (lf 846761396904886298) (lf 6510338081) (lf 6510338081)) (lf 17114816747)) (node (node (lf 2885984291) (lf 1117009268907638868) (lf 2885984291) (lf 2885984291)) (node (lf 387352453672615942) (lf 12013461572) (lf 387352453672615942) (lf 387352453672615942)) (node (lf 131407277777063) (lf 8117504231320823922724) (lf 131407277777063) (lf 131407277777063)) (lf 70927023743041))) (node (node (node (lf 21991843241990) (lf 3539321) (lf 21991843241990) (lf 21991843241990)) (node (lf 12953444525) (lf 7895918118056491204636) (lf 12953444525) (lf 12953444525)) (node (lf 5839167571) (lf 1071984266676387944) (lf 5839167571) (lf 5839167571)) (node (lf 132507192058031) (lf 9445777922907221852254) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 2214797321) (lf 864777999202385950) (lf 2214797321) (lf 2214797321)) (node (lf 12416622761) (lf 1117002670025932840) (lf 12416622761) (lf 12416622761)) (node (lf 558497487125119004) (lf 8117306060842591354894) (lf 558497487125119004) (lf 558497487125119004)) (lf 9224480056518695862450)) (node (node (lf 52228882915343) (lf 878307492936286266) (lf 52228882915343) (lf 52228882915343)) (node (lf 4362592315) (lf 9372026958916594040896) (lf 4362592315) (lf 4362592315)) (node (lf 123710025212065) (lf 8781587012478017601562) (lf 123710025212065) (lf 123710025212065)) (lf 114852675792886373586534460)) (node (node (lf 125905424130181) (lf 1117015865977405536) (lf 125905424130181) (lf 125905424130181)) (node (lf 127557309112518) (lf 98415820701710) (lf 127557309112518) (lf 127557309112518)) (node (lf 66528037642341) (lf 1044943972181000234) (lf 66528037642341) (lf 66528037642341)) (lf 141304358969569))) (node (node (node (lf 11745353871) (lf 107213927677976) (lf 11745353871) (lf 11745353871)) (node (lf 1080969475363537064) (lf 1008900885000749084) (lf 1080969475363537064) (lf 1080969475363537064)) (node (lf 16376307922) (lf 7674566185375712411656) (lf 16376307922) (lf 16376307922)) (lf 70926084202601)) (node (node (lf 405355854179819538) (lf 109964250382376) (lf 405355854179819538) (lf 405355854179819538)) (node (lf 138001394393243) (lf 109963646435386) (lf 138001394393243) (lf 138001394393243)) (node (lf 1826911) (lf 891790796243107854) (lf 1826911) (lf 1826911)) (lf 16980549861)) (node (node (lf 8191210140627843104910) (lf 1008913531800387648) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 17114325167) (lf 1144037464077221984) (lf 17114325167) (lf 17114325167)) (node (lf 15504023779) (lf 936836688792551456) (lf 15504023779) (lf 15504023779)) (lf 139104127525053)) (node (node (lf 8486285992611741450374) (lf 1135033563021803622) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1695939) (lf 135800692441124) (lf 1695939) (lf 1695939)) (node (lf 136904835899561) (lf 8560280145480326545468) (lf 136904835899561) (lf 136904835899561)) (lf 3547567)))) (node (node (node (node (lf 1335431) (lf 3391803) (lf 1335431) (lf 1335431)) (node (lf 128105521160357) (lf 8264898033328603856920) (lf 128105521160357) (lf 128105521160357)) (node (lf 5302181903) (lf 122057803939908) (lf 5302181903) (lf 5302181903)) (node (lf 68727060930661) (lf 1062971565098647620) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 3557007385) (lf 878294296783290396) (lf 3557007385) (lf 3557007385)) (node (lf 516153) (lf 1117002669220626460) (lf 516153) (lf 516153)) (node (lf 8120885273) (lf 999873890375729160) (lf 8120885273) (lf 8120885273)) (lf 16175194321)) (node (node (lf 6241361947) (lf 125357413204068) (lf 6241361947) (lf 6241361947)) (node (lf 558479892791328796) (lf 1117024660526923888) (lf 558479892791328796) (lf 558479892791328796)) (node (lf 8265145767599913156766) (lf 9445804900524521013262) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 9445854497302812360888)) (node (node (lf 15100813471) (lf 131954818703472) (lf 15100813471) (lf 15100813471)) (node (lf 9445602264933595545760) (lf 9298240000213807661152) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 134706081079461) (lf 936838887815594020) (lf 134706081079461) (lf 134706081079461)) (lf 9445881521099734106302))) (node (node (node (lf 4764852231) (lf 3441009) (lf 4764852231) (lf 4764852231)) (node (lf 34637770743823) (lf 7896161310237346398232) (lf 34637770743823) (lf 34637770743823)) (node (lf 6443114574) (lf 936857586157355078) (lf 6443114574) (lf 6443114574)) (node (lf 9298240007368016167084) (lf 8191345275000580702288) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 10268893319) (lf 1008913529384468508) (lf 10268893319) (lf 10268893319)) (node (lf 2023575) (lf 9372026939125384740892) (lf 2023575) (lf 2023575)) (node (lf 16846151899) (lf 7674539167076483022862) (lf 16846151899) (lf 16846151899)) (lf 2007267)) (node (node (lf 103364831715482) (lf 878304193998700596) (lf 103364831715482) (lf 103364831715482)) (node (lf 139101174472861) (lf 1144024268998164538) (lf 139101174472861) (lf 139101174472861)) (node (lf 6510321745) (lf 891797393312874522) (lf 6510321745) (lf 6510321745)) (lf 16846119099)) (node (node (lf 15235063971) (lf 1026938375871692886) (lf 15235063971) (lf 15235063971)) (node (lf 118210990497927) (lf 74771354509320) (lf 118210990497927) (lf 118210990497927)) (node (lf 9076870068535266394310) (lf 9445723847825856102436) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 70926889590849))) (node (node (node (lf 11342651529) (lf 3441021) (lf 11342651529) (lf 11342651529)) (node (lf 1581231) (lf 6862945485923151052828) (lf 1581231) (lf 1581231)) (node (lf 14698602707) (lf 6051171642093026263048) (lf 14698602707) (lf 14698602707)) (lf 140203773452495)) (node (node (lf 3825410057) (lf 1008893187278503966) (lf 3825410057) (lf 3825410057)) (node (lf 12416524441) (lf 8486529186987256873000) (lf 12416524441) (lf 12416524441)) (node (lf 139103053766813) (lf 9445471634152094990350) (lf 139103053766813) (lf 139103053766813)) (lf 8121131093)) (node (node (lf 122606352326811) (lf 1008913531397734458) (lf 122606352326811) (lf 122606352326811)) (node (lf 4228341807) (lf 1008922878186094676) (lf 4228341807) (lf 4228341807)) (node (lf 141302345474257) (lf 738678304382681120) (lf 141302345474257) (lf 141302345474257)) (lf 139105067180253)) (node (node (lf 8412526040113757855906) (lf 1144037463741677664) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1044949476249747592) (lf 1071955127135223822) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 132506789404901) (lf 1153049056546455594) (lf 132506789404901) (lf 132506789404901)) (lf 141304224751841))) (node (node (node (lf 1319055) (lf 878307490654584856) (lf 1319055) (lf 1319055)) (node (lf 1482931) (lf 7084360458003596869660) (lf 1482931) (lf 1482931)) (node (lf 6376054855) (lf 7674584199774221926408) (lf 6376054855) (lf 6376054855)) (lf 62129722695761)) (node (node (lf 102815008776339) (lf 1026927928699289640) (lf 102815008776339) (lf 102815008776339)) (node (lf 9224227824150620029082) (lf 1008911881190768704) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 69825364451415) (lf 1044913185855406094) (lf 69825364451415) (lf 69825364451415)) (lf 16443547829)) (node (node (lf 35736342749213) (lf 1080969473014235200) (lf 35736342749213) (lf 35736342749213)) (node (lf 11806492703664705601592) (lf 1144039663100477540) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 1876069) (lf 1062937480237973536) (lf 1876069) (lf 1876069)) (lf 9445872513899808129212)) (node (node (lf 57727112224777) (lf 1135039060579942512) (lf 57727112224777) (lf 57727112224777)) (node (lf 1794243) (lf 108863664209962) (lf 1794243) (lf 1794243)) (node (lf 132506789159081) (lf 1044943972181000260) (lf 132506789159081) (lf 132506789159081)) (lf 3375401))))) (node (node (node (node (node (lf 286727) (lf 3359023) (lf 286727) (lf 286727)) (node (lf 89464347826474012186542088) (lf 1144050657881211000) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 8634058124478226382986) (lf 103362079522876) (lf 8634058124478226382986) (lf 8634058124478226382986)) (node (lf 9150666052578913616040) (lf 999913472794427460) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 1712265) (lf 1008913529116033048) (lf 1712265) (lf 1712265)) (node (lf 3825639461) (lf 8855274910680699322396) (lf 3825639461) (lf 3825639461)) (node (lf 122609976533143) (lf 74771354435592) (lf 122609976533143) (lf 122609976533143)) (lf 13577380161132323242064)) (node (node (lf 8043618171440365453450) (lf 1144021519011135528) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 35738222026781) (lf 126457260376166) (lf 35738222026781) (lf 35738222026781)) (node (lf 123710025195735) (lf 8191246159524894654478) (lf 123710025195735) (lf 123710025195735)) (lf 974951)) (node (node (lf 35736342732825) (lf 1135014321366990912) (lf 35736342732825) (lf 35736342732825)) (node (lf 12953575585) (lf 1135039060915486832) (lf 12953575585) (lf 12953575585)) (node (lf 59930430971941) (lf 8191291205416773091360) (lf 59930430971941) (lf 59930430971941)) (lf 115457138711704186634747966))) (node (node (node (lf 1335443) (lf 3473729) (lf 1335443) (lf 1335443)) (node (lf 31888924565538) (lf 900818891721572376) (lf 31888924565538) (lf 31888924565538)) (node (lf 14966989007) (lf 135805256138820) (lf 14966989007) (lf 14966989007)) (node (lf 139104127639781) (lf 1153049056546455620) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 46181367611410) (lf 837755301926486044) (lf 46181367611410) (lf 46181367611410)) (node (lf 1564857) (lf 9371909845535072895004) (lf 1564857) (lf 1564857)) (node (lf 1794139) (lf 7674737322161552801800) (lf 1794139) (lf 1794139)) (lf 17248952557)) (node (node (lf 4093911069) (lf 139651064365182) (lf 4093911069) (lf 4093911069)) (node (lf 139101174472891) (lf 1008916279371497518) (lf 139101174472891) (lf 139101174472891)) (node (lf 1843297) (lf 8560009910810986151962) (lf 1843297) (lf 1843297)) (lf 8523849851)) (node (node (lf 123708011454621) (lf 139651400097918) (lf 123708011454621) (lf 123708011454621)) (node (lf 1728707) (lf 9150621013826612281444) (lf 1728707) (lf 1728707)) (node (lf 1099008067021611172) (lf 999889283538518052) (lf 1099008067021611172) (lf 1099008067021611172)) (lf 70927023841401))) (node (node (node (lf 10134610055) (lf 3391859) (lf 10134610055) (lf 10134610055)) (node (lf 16040452263) (lf 8486511163792654336024) (lf 16040452263) (lf 16040452263)) (node (lf 14027448521) (lf 1062963873282097232) (lf 14027448521) (lf 14027448521)) (node (lf 1957999) (lf 9445777915210640457808) (lf 1957999) (lf 1957999))) (node (node (lf 14429708439) (lf 1080971123422527516) (lf 14429708439) (lf 14429708439)) (node (lf 8120639541) (lf 8855446048566051340318) (lf 8120639541) (lf 8120639541)) (node (lf 1810525) (lf 720654010268516366) (lf 1810525) (lf 1810525)) (lf 2023603)) (node (node (lf 1302559) (lf 1008913530995081268) (lf 1302559) (lf 1302559)) (node (lf 7084401006900703232156) (lf 8412724209487914467392) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 70925010313249) (lf 1062934181703090202) (lf 70925010313249) (lf 70925010313249)) (lf 70926889492541)) (node (node (lf 54979071352866) (lf 1144031966183538774) (lf 54979071352866) (lf 54979071352866)) (node (lf 8486430125394151096454) (lf 990890333439754248) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1908841) (lf 114354578554922) (lf 1908841) (lf 1908841)) (lf 70926621089857))) (node (node (node (lf 1269899) (lf 3441023) (lf 1269899) (lf 1269899)) (node (lf 16174653609) (lf 8855193845887406506012) (lf 16174653609) (lf 16174653609)) (node (lf 7852499029) (lf 693629113969360904) (lf 7852499029) (lf 7852499029)) (lf 8855513644349823500462)) (node (node (lf 828750302635278472) (lf 1135014319085289502) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 34638710399019) (lf 9150666016837537234984) (lf 34638710399019) (lf 34638710399019)) (node (lf 139103053717661) (lf 1044913185855193102) (lf 139103053717661) (lf 139103053717661)) (lf 7852564565)) (node (node (lf 122606218076303) (lf 1135014320964337722) (lf 122606218076303) (lf 122606218076303)) (node (lf 12953575599) (lf 1117010368754810966) (lf 12953575599) (lf 12953575599)) (node (lf 1013431976714698912) (lf 936836688792338464) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 141304224719037)) (node (node (lf 3154452519) (lf 1117018065000661092) (lf 3154452519) (lf 3154452519)) (node (lf 876635) (lf 1044933530176258074) (lf 876635) (lf 876635)) (node (lf 132506789404841) (lf 1044938474622844988) (lf 132506789404841) (lf 132506789404841)) (lf 141303956119745)))) (node (node (node (node (lf 1106053) (lf 3424565) (lf 1106053) (lf 1106053)) (node (lf 92919941079177) (lf 7084252369413516525592) (lf 92919941079177) (lf 92919941079177)) (node (lf 1695823) (lf 135802974158916) (lf 1695823) (lf 1695823)) (node (lf 7449960491) (lf 1153035862406725700) (lf 7449960491) (lf 7449960491))) (node (node (lf 188435) (lf 1080947482781679640) (lf 188435) (lf 188435)) (node (lf 103916265447589) (lf 8855301932278463594524) (lf 103916265447589) (lf 103916265447589)) (node (lf 1108007568553853078) (lf 7674692286165279014920) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 132507192107217)) (node (node (lf 2214830107) (lf 107214867365946) (lf 2214830107) (lf 2214830107)) (node (lf 68723570860061) (lf 1008922876307046484) (lf 68723570860061) (lf 68723570860061)) (node (lf 140202833862863) (lf 8191291195521168441358) (lf 140202833862863) (lf 140202833862863)) (lf 2023639)) (node (node (lf 432363708182921240) (lf 117661167542358) (lf 432363708182921240) (lf 432363708182921240)) (node (lf 141300197728441) (lf 8265105231896812109908) (lf 141300197728441) (lf 141300197728441)) (node (lf 107598678076773038304280644) (lf 8191345248612301635616) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 141304358887647))) (node (node (node (lf 11074084997) (lf 3424613) (lf 11074084997) (lf 11074084997)) (node (lf 12684992677) (lf 954873082366558232) (lf 12684992677) (lf 12684992677)) (node (lf 16040714439) (lf 130853897093188) (lf 16040714439) (lf 16040714439)) (node (lf 132507057823917) (lf 8117504250012521594950) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 2080579607) (lf 109961632899100) (lf 2080579607) (lf 2080579607)) (node (lf 1564851) (lf 9371954881531346681884) (lf 1564851) (lf 1564851)) (node (lf 6241869851) (lf 8781587002582412951560) (lf 6241869851) (lf 6241869851)) (lf 16175145169)) (node (node (lf 761885) (lf 1026916381881040942) (lf 761885) (lf 761885)) (node (lf 103916399599773) (lf 1008916279774150708) (lf 103916399599773) (lf 103916399599773)) (node (lf 53332690051105) (lf 8781388854094412939290) (lf 53332690051105) (lf 53332690051105)) (lf 16980599019)) (node (node (lf 15101075617) (lf 1026937276360065108) (lf 15101075617) (lf 15101075617)) (node (lf 6711451714) (lf 9372063014101892137072) (lf 6711451714) (lf 6711451714)) (node (lf 131407277777123) (lf 7674737337554715590692) (lf 131407277777123) (lf 131407277777123)) (lf 70927023808609))) (node (node (node (lf 13356032135) (lf 3424633) (lf 13356032135) (lf 13356032135)) (node (lf 131404458745999) (lf 9372026936926361485336) (lf 131404458745999) (lf 131404458745999)) (node (lf 16174948553) (lf 1044957166320730163) (lf 16174948553) (lf 16174948553)) (node (lf 69826572574767) (lf 9445732885811436437596) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 2214797335) (lf 1135014318951071772) (lf 2214797335) (lf 2214797335)) (node (lf 3825541145) (lf 1026930677478359080) (lf 3825541145) (lf 3825541145)) (node (lf 68725718556701) (lf 738668408778031118) (lf 68725718556701) (lf 68725718556701)) (lf 1859795)) (node (node (lf 34636831121423) (lf 1116999922052169780) (lf 34636831121423) (lf 34636831121423)) (node (lf 9298010295745849426076) (lf 9371954901322555981888) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 70925010214945) (lf 8117504225823265783834) (lf 70925010214945) (lf 70925010214945)) (lf 114852675792889672658419772)) (node (node (lf 125905692598437) (lf 1080987065200279648) (lf 125905692598437) (lf 125905692598437)) (node (lf 114912455614601) (lf 98415820488718) (lf 114912455614601) (lf 114912455614601)) (node (lf 66528037642343) (lf 129749620391978) (lf 66528037642343) (lf 66528037642343)) (lf 141304359002353))) (node (node (node (lf 42884040613894) (lf 878287699444989976) (lf 42884040613894) (lf 42884040613894)) (node (lf 1581225) (lf 864785696924631068) (lf 1581225) (lf 1581225)) (node (lf 134155184283858) (lf 720650709988802568) (lf 134155184283858) (lf 134155184283858)) (lf 62129856946281)) (node (node (lf 261225272941174802) (lf 878300894658461736) (lf 261225272941174802) (lf 261225272941174802)) (node (lf 94905178124558541550665754) (lf 1008905284121002036) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 9298167940976811278492) (lf 8117414147233648443406) (lf 9298167940976811278492) (lf 9298167940976811278492)) (lf 16712114405)) (node (node (lf 7010483411371519295630) (lf 954870336271843392) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 12819325087) (lf 1080987069293920352) (lf 12819325087) (lf 12819325087)) (node (lf 1153045214430625952) (lf 8117414157129253093408) (lf 1153045214430625952) (lf 1153045214430625952)) (lf 139104664527069)) (node (node (lf 15503515811) (lf 1144039662764933220) (lf 15503515811) (lf 15503515811)) (node (lf 1794253) (lf 936847139521822752) (lf 1794253) (lf 1794253)) (node (lf 136905372803301) (lf 8117459208518689669180) (lf 136905372803301) (lf 136905372803301)) (lf 9482770506746634698944)))) (node (node (node (node (lf 1597573) (lf 3424567) (lf 1597573) (lf 1597573)) (node (lf 11342749833) (lf 8412417942723020161048) (lf 11342749833) (lf 11342749833)) (node (lf 5436465167) (lf 135803645329476) (lf 5436465167) (lf 5436465167)) (node (lf 16040943843) (lf 1071977664975962180) (lf 16040943843) (lf 16040943843))) (node (node (lf 14161207443) (lf 711654512359882780) (lf 14161207443) (lf 14161207443)) (node (lf 1098981675520925874) (lf 1008916278163537948) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 5839167513) (lf 891787497708224520) (lf 5839167513) (lf 5839167513)) (lf 16175194345)) (node (node (lf 4093878299) (lf 116561320181844) (lf 4093878299) (lf 4093878299)) (node (lf 68723570810909) (lf 1117015864433901664) (lf 68723570810909) (lf 68723570810909)) (node (lf 140202699612319) (lf 8560280120191559106574) (lf 140202699612319) (lf 140202699612319)) (lf 136905641238713)) (node (node (lf 123705863954589) (lf 126457260105830) (lf 123705863954589) (lf 123705863954589)) (node (lf 12953526433) (lf 9150593984532266614870) (lf 12953526433) (lf 12953526433)) (node (lf 134706081112293) (lf 9445732852826087604256) (lf 134706081112293) (lf 134706081112293)) (lf 140204578824383))) (node (node (node (lf 1543577607) (lf 3424615) (lf 1543577607) (lf 1543577607)) (node (lf 129754989961380) (lf 1080973871933161496) (lf 129754989961380) (lf 129754989961380)) (node (lf 16040714383) (lf 140746079264836) (lf 16040714383) (lf 16040714383)) (node (lf 139104127590573) (lf 8560280150977884684358) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 3172975101862547177478) (lf 963856091493089308) (lf 3172975101862547177478) (lf 3172975101862547177478)) (node (lf 1564823) (lf 9150620974244193681436) (lf 1564823) (lf 1564823)) (node (lf 16846135515) (lf 8781641045777941495816) (lf 16846135515) (lf 16846135515)) (lf 1007667)) (node (node (lf 121506840682651) (lf 1116999921649516590) (lf 121506840682651) (lf 121506840682651)) (node (lf 139101174472885) (lf 8855446060660679245876) (lf 139101174472885) (lf 139101174472885)) (node (lf 70925010329681) (lf 7305757414586021543962) (lf 70925010329681) (lf 70925010329681)) (lf 17114816731)) (node (node (lf 2886000675) (lf 1135023667417153620) (lf 2886000675) (lf 2886000675)) (node (lf 459410047710543878) (lf 806229004821676040) (lf 459410047710543878) (lf 459410047710543878)) (node (lf 128108608413863) (lf 8191291207615796346916) (lf 128108608413863) (lf 128108608413863)) (lf 70927023611969))) (node (node (node (lf 1610686470) (lf 3375485) (lf 1610686470) (lf 1610686470)) (node (lf 1433773) (lf 8264852999531353325596) (lf 1433773) (lf 1433773)) (node (lf 14430150867) (lf 1112519965414375528) (lf 14430150867) (lf 14430150867)) (node (lf 140203907735727) (lf 9445804944504986124382) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 270361) (lf 878307491057238046) (lf 270361) (lf 270361)) (node (lf 12416622745) (lf 1144024267790204968) (lf 12416622745) (lf 12416622745)) (node (lf 558499136593887260) (lf 8191093037137563779086) (lf 558499136593887260) (lf 558499136593887260)) (lf 2007157)) (node (node (lf 86441664369572614550798358) (lf 109963646165050) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 4362592303) (lf 9298276011418640646208) (lf 4362592303) (lf 4362592303)) (node (lf 141302345490641) (lf 8191345245313766752282) (lf 141302345490641) (lf 141302345490641)) (lf 141304224768237)) (node (node (lf 125906229502117) (lf 1135030260728823904) (lf 125906229502117) (lf 125906229502117)) (node (lf 114362699792520) (lf 78073312083982) (lf 114362699792520) (lf 114362699792520)) (node (lf 62129454227497) (lf 999913472794427434) (lf 62129454227497) (lf 62129454227497)) (lf 141304358969537))) (node (node (node (lf 7600842271574514024582) (lf 878300893584719896) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 1466419) (lf 1026915283510263836) (lf 1466419) (lf 1466419)) (node (lf 134155184283858) (lf 6936714436824497684488) (lf 134155184283858) (lf 134155184283858)) (lf 62129856913489)) (node (node (lf 87421711769747) (lf 963877533915988008) (lf 87421711769747) (lf 87421711769747)) (node (lf 138001528610971) (lf 1080966176693944378) (lf 138001528610971) (lf 138001528610971)) (node (lf 69825498701911) (lf 936826793187901454) (lf 69825498701911) (lf 69825498701911)) (lf 16980549845)) (node (node (lf 8191210140627843072142) (lf 1026926277485690944) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 17114325151) (lf 1035953272043389028) (lf 17114325151) (lf 17114325151)) (node (lf 15772475619) (lf 990879885126303776) (lf 15772475619) (lf 15772475619)) (lf 9445872513900345131228)) (node (node (lf 1384489) (lf 1144040762276560998) (lf 1384489) (lf 1384489)) (node (lf 1794255) (lf 936847139790258212) (lf 1794255) (lf 1794255)) (node (lf 128108474212521) (lf 936857579513495620) (lf 128108474212521) (lf 128108474212521)) (lf 3383707)))) (node (node (node (node (lf 1597575) (lf 3522875) (lf 1597575) (lf 1597575)) (node (lf 128104447385737) (lf 109962706747416) (lf 128104447385737) (lf 128104447385737)) (node (lf 7449862223) (lf 135804584968260) (lf 7449862223) (lf 7449862223)) (node (lf 61579966890084) (lf 1071978764487606340) (lf 61579966890084) (lf 61579966890084))) (node (node (lf 5704491033) (lf 94568470110236) (lf 5704491033) (lf 5704491033)) (node (lf 466983) (lf 1135017067730141212) (lf 466983) (lf 466983)) (node (lf 8120967253) (lf 1044909887320522760) (lf 8120967253) (lf 8120967253)) (lf 141303419347177)) (node (node (lf 51131384569883) (lf 126456924831846) (lf 51131384569883) (lf 51131384569883)) (node (lf 558481542260097052) (lf 1135039059036438640) (lf 558481542260097052) (lf 558481542260097052)) (node (lf 9371954918371161194654) (lf 6936696432321592819738) (lf 9371954918371161194654) (lf 9371954918371161194654)) (lf 1153058410315284664)) (node (node (lf 123708011454623) (lf 136352864755832) (lf 123708011454623) (lf 123708011454623)) (node (lf 1597507) (lf 9372026976508780085344) (lf 1597507) (lf 1597507)) (node (lf 1099008067021611234) (lf 846766894463025188) (lf 1099008067021611234) (lf 1099008067021611234)) (lf 9445881521099733975230))) (node (node (node (lf 4764917767) (lf 3457393) (lf 4764917767) (lf 4764917767)) (node (lf 61026049810447) (lf 8265096191712208519192) (lf 61026049810447) (lf 61026049810447)) (node (lf 7516856398) (lf 936857582130823238) (lf 7516856398) (lf 7516856398)) (node (lf 8855504637150434525356) (lf 8560280156475442823248) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 14429659287) (lf 1026906486276390940) (lf 14429659287) (lf 14429659287)) (node (lf 9076653869361316282518) (lf 9298275991627431346204) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 14967070875) (lf 8191048001141289992206) (lf 14967070875) (lf 14967070875)) (lf 2007251)) (node (node (lf 120957017759898) (lf 878307492533633076) (lf 120957017759898) (lf 120957017759898)) (node (lf 103915996946589) (lf 1008916280579457088) (lf 103915996946589) (lf 103915996946589)) (node (lf 8657838173) (lf 936833390257668122) (lf 8657838173) (lf 8657838173)) (lf 9372081034554964132026)) (node (node (lf 1351717) (lf 1035945575126450262) (lf 1351717) (lf 1351717)) (node (lf 127008023109831) (lf 98415418048520) (lf 127008023109831) (lf 127008023109831)) (node (lf 9076870068535266394278) (lf 8781650068370359042084) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 70926889525345))) (node (node (node (lf 13490135177) (lf 3539325) (lf 13490135177) (lf 13490135177)) (node (lf 16174817455) (lf 900812294920142876) (lf 16174817455) (lf 16174817455)) (node (lf 14430134419) (lf 6936615357632695353352) (lf 14430134419) (lf 14430134419)) (lf 140203773452463)) (node (node (lf 101715631349897) (lf 1008913529518686238) (lf 101715631349897) (lf 101715631349897)) (node (lf 16711622825) (lf 8855464068462118993960) (lf 16711622825) (lf 16711622825)) (node (lf 139103322218709) (lf 78069889318926) (lf 139103322218709) (lf 139103322218709)) (lf 8121131061)) (node (node (lf 122606352326807) (lf 1026922978950807610) (lf 122606352326807) (lf 122606352326807)) (node (lf 8523341883) (lf 1080980472224153684) (lf 8523341883) (lf 8523341883)) (node (lf 123709890896033) (lf 7305649331493499338784) (lf 123709890896033) (lf 123709890896033)) (lf 139105067180221)) (node (node (lf 8412490009117514285188) (lf 1035953271707844708) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 127557309112456) (lf 1153019920428040206) (lf 127557309112456) (lf 127557309112456)) (node (lf 136904835916005) (lf 891816085010546748) (lf 136904835916005) (lf 136904835916005)) (lf 141304224751809))) (node (node (node (lf 14027071631) (lf 109964250251288) (lf 14027071631) (lf 14027071631)) (node (lf 1532083) (lf 900818891990007836) (lf 1532083) (lf 1532083)) (node (lf 52232641470535) (lf 8117306057544056471560) (lf 52232641470535) (lf 52232641470535)) (lf 70926084186193)) (node (node (lf 120409073901723) (lf 1035935127954047016) (lf 120409073901723) (lf 120409073901723)) (node (lf 1126003273486450842) (lf 1135012670757371968) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 69825364418591) (lf 1062927584633323534) (lf 69825364418591) (lf 69825364418591)) (lf 16443416757)) (node (node (lf 53328528793629) (lf 1080971125838446656) (lf 53328528793629) (lf 53328528793629)) (node (lf 96718788228421268288241696) (lf 1080990367828803686) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 59930430972003) (lf 1071944679626932256) (lf 59930430972003) (lf 59930430972003)) (lf 9335178535360133824700)) (node (node (lf 57728185999369) (lf 1144046259834699888) (lf 57728185999369) (lf 57728185999369)) (node (lf 1925315) (lf 114361222430762) (lf 1925315) (lf 1925315)) (node (lf 136904835670185) (lf 1062958370958917700) (lf 136904835670185) (lf 136904835670185)) (lf 3408169))))) (node (node (node (node (node (lf 286739) (lf 3440943) (lf 286739) (lf 286739)) (node (lf 10920940896786378440712) (lf 1144052856904466556) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 14832771277) (lf 135802303053884) (lf 14832771277) (lf 14832771277)) (node (lf 1925227) (lf 1044949469739221060) (lf 1925227) (lf 1925227))) (node (node (lf 1712289) (lf 1026904287253135384) (lf 1712289) (lf 1712289)) (node (lf 4094074917) (lf 9297996768450533867548) (lf 4094074917) (lf 4094074917)) (node (lf 1108007568553951430) (lf 936823494652805128) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 13577380161132323209296)) (node (node (lf 8043618172539877081226) (lf 107214062059566) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 68723839311931) (lf 131954818515056) (lf 68723839311931) (lf 68723839311931)) (node (lf 140202833862875) (lf 8707754993589701623822) (lf 140202833862875) (lf 140202833862875)) (lf 2040055)) (node (node (lf 53330676293661) (lf 1144019867797536832) (lf 53330676293661) (lf 53330676293661)) (node (lf 17248559295) (lf 1144046260170244208) (lf 17248559295) (lf 17248559295)) (node (lf 57731139018789) (lf 8560226086891635212320) (lf 57731139018789) (lf 57731139018789)) (lf 115457138711704186634616894))) (node (node (node (lf 1597587) (lf 3522881) (lf 1597587) (lf 1597587)) (node (lf 58277203632162) (lf 8855247886883911794712) (lf 58277203632162) (lf 58277203632162)) (node (lf 16040730831) (lf 129754385449028) (lf 16040730831) (lf 16040730831)) (node (lf 139104127639725) (lf 1071986461069115460) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 46182978256914) (lf 878304192388087836) (lf 46182978256914) (lf 46182978256914)) (node (lf 1515687) (lf 8855446047466539712540) (lf 1515687) (lf 1515687)) (node (lf 6376104027) (lf 8117504215927661133832) (lf 6376104027) (lf 6376104027)) (lf 16175177937)) (node (node (lf 6241394717) (lf 878300895061114926) (lf 6241394717) (lf 6241394717)) (node (lf 103916399665325) (lf 1117002670428586030) (lf 103916399665325) (lf 103916399665325)) (node (lf 6510338141) (lf 738675005847797786) (lf 6510338141) (lf 6510338141)) (lf 8389615675)) (node (node (lf 12953329817) (lf 963886881576763476) (lf 12953329817) (lf 12953329817)) (node (lf 1859779) (lf 9150666049822886068324) (lf 1859779) (lf 1859779)) (node (lf 1892455) (lf 1044925280483311652) (lf 1892455) (lf 1892455)) (lf 70927023841393))) (node (node (node (lf 11208351879) (lf 3539315) (lf 11208351879) (lf 11208351879)) (node (lf 12819226767) (lf 8855446045267516456984) (lf 12819226767) (lf 12819226767)) (node (lf 15101206735) (lf 999920075568562268) (lf 15101206735) (lf 15101206735)) (node (lf 69826572574827) (lf 9445804936808404729936) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 14429642887) (lf 1116978478823964700) (lf 14429642887) (lf 14429642887)) (node (lf 4362543145) (lf 8264952085320225423400) (lf 4362543145) (lf 4362543145)) (node (lf 68725987057749) (lf 8560009904213916385294) (lf 68725987057749) (lf 68725987057749)) (lf 2056419)) (node (node (lf 18144022454287) (lf 1026919680415924276) (lf 18144022454287) (lf 18144022454287)) (node (lf 9298023808194401697964) (lf 8855446067257749012544) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 8657838161) (lf 1071941381092048922) (lf 8657838161) (lf 8657838161)) (lf 70926889361469)) (node (node (lf 125905424130211) (lf 1026943869671735392) (lf 125905424130211) (lf 125905424130211)) (node (lf 8486466154191170060422) (lf 1153019920025387016) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 62129454243941) (lf 120952453627946) (lf 62129454243941) (lf 62129454243941)) (lf 70926620958785))) (node (node (node (lf 1171471) (lf 3473791) (lf 1171471) (lf 1171471)) (node (lf 1581229) (lf 9150341751067296202780) (lf 1581229) (lf 1581229)) (node (lf 761941) (lf 7674539163777948139528) (lf 761941) (lf 761941)) (lf 9372026984762365821102)) (node (node (lf 101165808427144) (lf 1144021518340046878) (lf 101165808427144) (lf 101165808427144)) (node (lf 33539064422427) (lf 837768498280611892) (lf 33539064422427) (lf 33539064422427)) (node (lf 9298167940976811344076) (lf 1152999578522697742) (lf 9298167940976811344076) (lf 9298167940976811344076)) (lf 7852564533)) (node (node (lf 122608365592731) (lf 1144021520219095098) (lf 122608365592731) (lf 122608365592731)) (node (lf 12953575583) (lf 1144031966519083094) (lf 12953575583) (lf 12953575583)) (node (lf 1153045214564941984) (lf 1044923081459843104) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 141304224653533)) (node (node (lf 6912548903) (lf 1135032459752079460) (lf 6912548903) (lf 6912548903)) (node (lf 58280156708930) (lf 87965494042656) (lf 58280156708930) (lf 58280156708930)) (node (lf 136904835915977) (lf 1062952873400762428) (lf 136904835915977) (lf 136904835915977)) (lf 9482770506747171700960)))) (node (node (node (node (lf 1138821) (lf 3473717) (lf 1138821) (lf 1138821)) (node (lf 128104447402149) (lf 900805697581842456) (lf 128104447402149) (lf 128104447402149)) (node (lf 5436465223) (lf 114354578554931) (lf 5436465223) (lf 5436465223)) (node (lf 16040960235) (lf 999920069864292420) (lf 16040960235) (lf 16040960235))) (node (node (lf 221203) (lf 1080971123154092056) (lf 221203) (lf 221203)) (node (lf 134702859460773) (lf 9150449837458353291292) (lf 134702859460773) (lf 134702859460773)) (node (lf 9076798001593970114710) (lf 8117414143935113560072) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 16175194349)) (node (node (lf 33537319477275) (lf 107215270019136) (lf 33537319477275) (lf 33537319477275)) (node (lf 35738221977629) (lf 1080980470345105492) (lf 35738221977629) (lf 35738221977629)) (node (lf 123710025097375) (lf 8560226076996030562318) (lf 123710025097375) (lf 123710025097375)) (lf 8658034793)) (node (node (lf 432380750814494748) (lf 123158725681248) (lf 432380750814494748) (lf 432380750814494748)) (node (lf 12953559201) (lf 9150548947436481200212) (lf 12953559201) (lf 12953559201)) (node (lf 107598678058756990325784612) (lf 8560280130087163756576) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (lf 141304358887615))) (node (node (node (lf 11006967941) (lf 3457381) (lf 11006967941) (lf 11006967941)) (node (lf 15906218149) (lf 963880281621315608) (lf 15906218149) (lf 15906218149)) (node (lf 13893165199) (lf 135805658841156) (lf 13893165199) (lf 13893165199)) (node (lf 139104396091597) (lf 8191291226307494019142) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 5838675991) (lf 109964250284060) (lf 5838675991) (lf 5838675991)) (node (lf 1466535) (lf 8855464061865049227292) (lf 1466535) (lf 1466535)) (node (lf 6376087579) (lf 9445669789237164769288) (lf 6376087579) (lf 6376087579)) (lf 17248952529)) (node (node (lf 6241624093) (lf 1026927929101942830) (lf 6241624093) (lf 6241624093)) (node (lf 139100906021037) (lf 1135017069340753972) (lf 139100906021037) (lf 139100906021037)) (node (lf 6510338129) (lf 84666959085594) (lf 6510338129) (lf 6510338129)) (lf 16980599003)) (node (node (lf 8265006124671624773784) (lf 1035944475614822484) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 1630279) (lf 9372081028500401651824) (lf 1630279) (lf 1630279)) (node (lf 128108608643271) (lf 8117459195324550135844) (lf 128108608643271) (lf 128108608643271)) (lf 70927023808577))) (node (node (node (lf 7305658333200028598407) (lf 3449251) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1071961176664227982) (lf 7084261378811794538524) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 16175079633) (lf 1044957171353976926) (lf 16175079633) (lf 16175079633)) (node (lf 69826438291503) (lf 9445777921807710224476) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 1677910025) (lf 1144021518205829148) (lf 1677910025) (lf 1677910025)) (node (lf 8120639529) (lf 1035937876733116456) (lf 8120639529) (lf 8120639529)) (node (lf 432396697558745116) (lf 7305649321597894688782) (lf 432396697558745116) (lf 432396697558745116)) (lf 1859763)) (node (node (lf 52229017165839) (lf 1135014320561684532) (lf 52229017165839) (lf 52229017165839)) (node (lf 9298023808193998979228) (lf 9150666030031676768320) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 123710025212113) (lf 8191291202118238208026) (lf 123710025212113) (lf 123710025212113)) (lf 114852675792889672658288700)) (node (node (lf 99517145063557) (lf 1080987068958376032) (lf 99517145063557) (lf 99517145063557)) (node (lf 128106595147913) (lf 846775145766289422) (lf 128106595147913) (lf 128106595147913)) (node (lf 62129454243881) (lf 130849266237482) (lf 62129454243881) (lf 62129454243881)) (lf 141304359002337))) (node (node (node (lf 42884040736783) (lf 711652313336627224) (lf 42884040736783) (lf 42884040736783)) (node (lf 1974441) (lf 109962706780188) (lf 1974441) (lf 1974441)) (node (lf 14765695186) (lf 6936696422425988169736) (lf 14765695186) (lf 14765695186)) (lf 70926084202605)) (node (node (lf 405340461017030674) (lf 878307491728326696) (lf 405340461017030674) (lf 405340461017030674)) (node (lf 105016045559963) (lf 1135006073687605300) (lf 105016045559963) (lf 105016045559963)) (node (lf 9298154428528259072156) (lf 8560136005003482988558) (lf 9298154428528259072156) (lf 9298154428528259072156)) (lf 16712114389)) (node (node (lf 8191075032088930599054) (lf 963877535526600768) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 17114325179) (lf 1117015866312949856) (lf 17114325179) (lf 17114325179)) (node (lf 6913040483) (lf 8560136014899087638560) (lf 6913040483) (lf 6913040483)) (lf 139104664527037)) (node (node (lf 15503581351) (lf 1080990367493259366) (lf 15503581351) (lf 15503581351)) (node (lf 1925325) (lf 98417297096740) (lf 1925325) (lf 1925325)) (node (lf 132506789388489) (lf 8560181066288524214332) (lf 132506789388489) (lf 132506789388489)) (lf 9482770504547611443392)))) (node (node (node (node (lf 1138823) (lf 3506487) (lf 1138823) (lf 1138823)) (node (lf 15637749925) (lf 8264852997332330070040) (lf 15637749925) (lf 15637749925)) (node (lf 6375989319) (lf 120958292295748) (lf 6375989319) (lf 6375989319)) (node (lf 16846282987) (lf 1153042459476590660) (lf 16846282987) (lf 16846282987))) (node (node (lf 14161240211) (lf 878288799225069596) (lf 14161240211) (lf 14161240211)) (node (lf 1098979476296319140) (lf 1026930676673052700) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 8120967255) (lf 936823494653018120) (lf 8120967255) (lf 8120967255)) (lf 141303419363537)) (node (node (lf 6241361947) (lf 123158389948512) (lf 6241361947) (lf 6241361947)) (node (lf 288263915149099036) (lf 1135030262943416416) (lf 288263915149099036) (lf 288263915149099036)) (node (lf 140202699579551) (lf 9445777878926756741134) (lf 140202699579551) (lf 140202699579551)) (lf 141303956185273)) (node (node (lf 10805829785) (lf 126457260564582) (lf 10805829785) (lf 10805829785)) (node (lf 17248559289) (lf 8855473106447699329120) (lf 17248559289) (lf 17248559289)) (node (lf 130307766132901) (lf 9445777888822361391136) (lf 130307766132901) (lf 130307766132901)) (lf 140203773386943))) (node (node (node (lf 2617319431) (lf 3375473) (lf 2617319431) (lf 2617319431)) (node (lf 1433647) (lf 1117002668952191000) (lf 1433647) (lf 1433647)) (node (lf 1712209) (lf 140754065293380) (lf 1712209) (lf 1712209)) (node (lf 130307497500845) (lf 9445723866517553774662) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 10268893331) (lf 963877533110681628) (lf 10268893331) (lf 10268893331)) (node (lf 2023615) (lf 9150666010240467468316) (lf 2023615) (lf 2023615)) (node (lf 14832853147) (lf 693632412504244238) (lf 14832853147) (lf 14832853147)) (lf 111830139851395718072385586)) (node (node (lf 121508719730843) (lf 1135014320159031342) (lf 121508719730843) (lf 121508719730843)) (node (lf 106115557073053) (lf 1080973874214862906) (lf 106115557073053) (lf 106115557073053)) (node (lf 53332689952801) (lf 8117414153830718210074) (lf 53332689952801) (lf 53332689952801)) (lf 17114816699)) (node (node (lf 6644129827) (lf 1144030866671910996) (lf 6644129827) (lf 6644129827)) (node (lf 3763523143490421145606) (lf 98415417835528) (lf 3763523143490421145606) (lf 3763523143490421145606)) (node (lf 131407143526599) (lf 8191345250811324891172) (lf 131407143526599) (lf 131407143526599)) (lf 70926889590897))) (node (node (node (lf 2684428294) (lf 3391869) (lf 2684428294) (lf 2684428294)) (node (lf 12953444521) (lf 9150296715071022415900) (lf 12953444521) (lf 12953444521)) (node (lf 14698586323) (lf 1153049059969204328) (lf 14698586323) (lf 14698586323)) (lf 131407411994799)) (node (node (lf 204809) (lf 954870333990141982) (lf 204809) (lf 204809)) (node (lf 16711622837) (lf 8265096200508301541416) (lf 16711622837) (lf 16711622837)) (node (lf 139103322218715) (lf 8707601871202370748430) (lf 139103322218715) (lf 139103322218715)) (lf 8389599349)) (node (node (lf 88521357615255) (lf 109964250529850) (lf 88521357615255) (lf 88521357615255)) (node (lf 4362592287) (lf 9372062987713613070400) (lf 4362592287) (lf 4362592287)) (node (lf 123710025113761) (lf 8560289133987883630618) (lf 123710025113761) (lf 123710025113761)) (lf 141304224768221)) (node (node (lf 125906229436549) (lf 1135030264486920288) (lf 125906229436549) (lf 125906229436549)) (node (lf 1044949476249747592) (lf 135799216046094) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 66527500738601) (lf 1044949469739221034) (lf 66527500738601) (lf 66527500738601)) (lf 141304358772929))) (node (node (node (lf 10805698697) (lf 878304192119652376) (lf 10805698697) (lf 10805698697)) (node (lf 434227) (lf 1135001674567352348) (lf 434227) (lf 434227)) (node (lf 16376365269) (lf 738665110243147784) (lf 16376365269) (lf 16376365269)) (lf 70926084202577)) (node (node (lf 102815008792731) (lf 1008913530189774888) (lf 102815008792731) (lf 102815008792731)) (node (lf 855787295844221082) (lf 1135009372222488634) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 53332690001951) (lf 990869989521653774) (lf 53332690001951) (lf 53332690001951)) (lf 16980549813)) (node (node (lf 1318945) (lf 1026927930309902400) (lf 1318945) (lf 1318945)) (node (lf 1581121) (lf 1080989268317175908) (lf 1581121) (lf 1581121)) (node (lf 15504007331) (lf 999887084515262496) (lf 15504007331) (lf 15504007331)) (lf 9445872513900345131196)) (node (node (lf 22542605918217) (lf 1117024658312331376) (lf 22542605918217) (lf 22542605918217)) (node (lf 1925327) (lf 12013043754) (lf 1925327) (lf 1925327)) (node (lf 136905372803273) (lf 990900775847247940) (lf 136905372803273) (lf 136905372803273)) (lf 3359007)))) (node (node (node (node (lf 1204363) (lf 3375425) (lf 1204363) (lf 1204363)) (node (lf 15637881001) (lf 954857689203769368) (lf 15637881001) (lf 15637881001)) (node (lf 6375989263) (lf 127550328700979) (lf 6375989263) (lf 6375989263)) (node (lf 68177238007914) (lf 1153043558988234820) (lf 68177238007914) (lf 68177238007914))) (node (node (lf 5704687641) (lf 107213927710748) (lf 5704687641) (lf 5704687641)) (node (lf 516135) (lf 1144024266984898588) (lf 516135) (lf 516135)) (node (lf 6510256153) (lf 1062924286098440200) (lf 6510256153) (lf 6510256153)) (lf 132507057856721)) (node (node (lf 270365) (lf 131954482970736) (lf 270365) (lf 270365)) (node (lf 106115557187765) (lf 1144046258291196016) (lf 106115557187765) (lf 106115557187765)) (node (lf 9371954918371161129118) (lf 720660607338283034) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 1121531563521933496)) (node (node (lf 10805813401) (lf 136352865214584) (lf 10805813401) (lf 10805813401)) (node (lf 565315) (lf 9298276029010826690656) (lf 565315) (lf 565315)) (node (lf 1062977070778040484) (lf 891802890871013412) (lf 1062977070778040484) (lf 1062977070778040484)) (lf 9445881518900173848766))) (node (node (node (lf 10134560903) (lf 3482023) (lf 10134560903) (lf 10134560903)) (node (lf 61026049777679) (lf 9150539907251877609496) (lf 61026049777679) (lf 61026049777679)) (node (lf 61579094270030) (lf 1062958375723958342) (lf 61579094270030) (lf 61579094270030)) (node (lf 9298240007368015970476) (lf 9445723872015111913552) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 10671546515) (lf 1026927927893983260) (lf 10671546515) (lf 10671546515)) (node (lf 1515577) (lf 9372062967922403770396) (lf 1515577) (lf 1515577)) (node (lf 14698569883) (lf 8559982882616152113166) (lf 14698569883) (lf 14698569883)) (lf 2007219)) (node (node (lf 990895282853224602) (lf 109964250480692) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 139100905971885) (lf 1080973874617516096) (lf 139100905971885) (lf 139100905971885)) (node (lf 6510321697) (lf 990876586591420442) (lf 6510321697) (lf 6510321697)) (lf 2072701)) (node (node (lf 55528894308389) (lf 1080981571400237142) (lf 55528894308389) (lf 55528894308389)) (node (lf 127008023044231) (lf 74774777200648) (lf 127008023044231) (lf 127008023044231)) (node (lf 9076843046387410583718) (lf 103358656905258) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 70926889525313))) (node (node (node (lf 13490266249) (lf 3359103) (lf 13490266249) (lf 13490266249)) (node (lf 1974447) (lf 8264898035527627112476) (lf 1974447) (lf 1974447)) (node (lf 8043744303020015894674) (lf 639585918440816648) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 140203773255855)) (node (node (lf 87971199107208) (lf 1026907585788018718) (lf 87971199107208) (lf 87971199107208)) (node (lf 16711622809) (lf 9150611973642008690728) (lf 16711622809) (lf 16711622809)) (node (lf 123709890928797) (lf 891790796242894862) (lf 123709890928797) (lf 123709890928797)) (lf 8389566565)) (node (node (lf 122608365609119) (lf 1035935129162006586) (lf 122608365609119) (lf 122608365609119)) (node (lf 4228243487) (lf 1117009269243183188) (lf 4228243487) (lf 4228243487)) (node (lf 141302345474209) (lf 7674584212968361459744) (lf 141302345474209) (lf 141302345474209)) (lf 139105067049149)) (node (node (lf 8412526037914533249156) (lf 1080989264223535204) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 745551) (lf 98416626008090) (lf 745551) (lf 745551)) (node (lf 128108608659657) (lf 936852081955340348) (lf 128108608659657) (lf 128108608659657)) (lf 141304224686273))) (node (node (node (lf 1712271) (lf 954870333587488792) (lf 1712271) (lf 1712271)) (node (lf 1466531) (lf 9297969746852769595420) (lf 1466531) (lf 1466531)) (node (lf 52232641372183) (lf 8191093033839028895752) (lf 52232641372183) (lf 52232641372183)) (lf 70926084153425)) (node (node (lf 6862900449933387776138) (lf 1080971124227833896) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 1126004372998078618) (lf 116561655726164) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 4649011904371877396558) (lf 1071934784022282254) (lf 4649011904371877396558) (lf 4649011904371877396558)) (lf 9298276040562678857908)) (node (node (lf 35736342749209) (lf 1116998270033264704) (lf 35736342749209) (lf 35736342749209)) (node (lf 11806492703664705601568) (lf 1117019164847833190) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 55531981545509) (lf 1153009474127560736) (lf 55531981545509) (lf 55531981545509)) (lf 9445872510601273245884)) (node (node (lf 10920724715757726105608) (lf 1135043454868357240) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 1925339) (lf 127555362160682) (lf 1925339) (lf 1925339)) (node (lf 9150666052579048063176) (lf 1071965570347876420) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3424553))))) (node (node (node (node (node (lf 548883) (lf 3375413) (lf 548883) (lf 548883)) (node (lf 10920940896786378424328) (lf 5829873772398985314328) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 15906513101) (lf 1044938479656304700) (lf 15906513101) (lf 15906513101)) (node (lf 7449976939) (lf 1062963868517138500) (lf 7449976939) (lf 7449976939))) (node (node (lf 114359947870344) (lf 1026927927625547800) (lf 114359947870344) (lf 114359947870344)) (node (lf 7852171301) (lf 900825489059872796) (lf 7852171301) (lf 7852171301)) (node (lf 1108007568553951382) (lf 846751501300236296) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 132507192107241)) (node (node (lf 1286173) (lf 107214464712756) (lf 1286173) (lf 1286173)) (node (lf 33539064504349) (lf 136352865026168) (lf 33539064504349) (lf 33539064504349)) (node (lf 140202833862871) (lf 9445624756539425865742) (lf 140202833862871) (lf 140202833862871)) (lf 2089207)) (node (node (lf 53330676293657) (lf 1144021520621748288) (lf 53330676293657) (lf 53330676293657)) (node (lf 12953559225) (lf 1144050658216755320) (lf 12953559225) (lf 12953559225)) (node (lf 59930162274341) (lf 8781587015776552484896) (lf 59930162274341) (lf 59930162274341)) (lf 141304358985967))) (node (node (node (lf 1597603) (lf 3547567) (lf 1597603) (lf 1597603)) (node (lf 58278008963115) (lf 8265006119719660945432) (lf 58278008963115) (lf 58278008963115)) (node (lf 14027448463) (lf 135805524607044) (lf 14027448463) (lf 14027448463)) (node (lf 139104396091621) (lf 1153051255569743940) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 46182978256920) (lf 864776899690758172) (lf 46182978256920) (lf 46182978256920)) (node (lf 1515671) (lf 9150593952646429409308) (lf 1515671) (lf 1515671)) (node (lf 6241869907) (lf 8191291192222633558024) (lf 6241869907) (lf 6241869907)) (lf 141303419314385)) (node (node (lf 51131384602653) (lf 878307492130979886) (lf 51131384602653) (lf 51131384602653)) (node (lf 103916399665309) (lf 1144024268192858158) (lf 103916399665309) (lf 103916399665309)) (node (lf 53332690051153) (lf 7305649328194964455450) (lf 53332690051153) (lf 53332690051153)) (lf 8523833403)) (node (node (lf 15100813465) (lf 1008922877850550356) (lf 15100813465) (lf 15100813465)) (node (lf 54981219098690) (lf 9150666050922397696102) (lf 54981219098690) (lf 54981219098690)) (node (lf 61029942616135) (lf 1062939679261229092) (lf 61029942616135) (lf 61029942616135)) (lf 70927023841345))) (node (node (node (lf 13355835527) (lf 3375481) (lf 13355835527) (lf 13355835527)) (node (lf 16040583343) (lf 9150593950447406153752) (lf 16040583343) (lf 16040583343)) (node (lf 132506252353737) (lf 1044956071842349148) (lf 132506252353737) (lf 132506252353737)) (node (lf 69826572574823) (lf 8560289170271767347292) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 7895918115861830975622) (lf 1116999920441557020) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 4362543129) (lf 954873083440300072) (lf 4362543129) (lf 4362543129)) (node (lf 53332555767837) (lf 8707583856803861233678) (lf 53332555767837) (lf 53332555767837)) (lf 2056403)) (node (node (lf 52229017165851) (lf 1035935128759353396) (lf 52229017165851) (lf 52229017165851)) (node (lf 9298023808194401697948) (lf 9150593972437638709312) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 6510223393) (lf 7674737332057157451802) (lf 6510223393) (lf 6510223393)) (lf 68726792364093)) (node (node (lf 125906229436579) (lf 1026943873429831776) (lf 125906229436579) (lf 125906229436579)) (node (lf 8486466157489704943750) (lf 1152996279988445192) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 66527500755045) (lf 122052099473450) (lf 66527500755045) (lf 66527500755045)) (lf 70926084087873))) (node (node (node (lf 25290780827654) (lf 3539327) (lf 25290780827654) (lf 25290780827654)) (node (lf 16174817453) (lf 810742501396086812) (lf 16174817453) (lf 16174817453)) (node (lf 696389) (lf 8117261021547782684680) (lf 696389) (lf 696389)) (lf 9372026984762097385646)) (node (node (lf 1269787) (lf 107213927809064) (lf 1269787) (lf 1269787)) (node (lf 67623924883483) (lf 864790096044884020) (lf 67623924883483) (lf 67623924883483)) (node (lf 8265136760400524181660) (lf 846754799835119630) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 7852433461)) (node (node (lf 122606218043535) (lf 109964048818240) (lf 122606218043535) (lf 122606218043535)) (node (lf 17114341567) (lf 1026943873765376096) (lf 17114341567) (lf 17114341567)) (node (lf 9445746397716005126304) (lf 846764695439769632) (lf 9445746397716005126304) (lf 9445746397716005126304)) (lf 141304224653501)) (node (node (lf 6912598055) (lf 1135032463510175844) (lf 6912598055) (lf 6912598055)) (node (lf 1695949) (lf 98417028661280) (lf 1695949) (lf 1695949)) (node (lf 136904835915945) (lf 1071960072789721148) (lf 136904835915945) (lf 136904835915945)) (lf 9482770506747171700928)))) (node (node (node (node (lf 1204357) (lf 3522869) (lf 1204357) (lf 1204357)) (node (lf 15637749927) (lf 7822122132363240767512) (lf 15637749927) (lf 15637749927)) (node (lf 6376005711) (lf 114361222430788) (lf 6376005711) (lf 6376005711)) (node (lf 15906726115) (lf 1044956066809086020) (lf 15906726115) (lf 15906726115))) (node (node (lf 5570256915) (lf 1116999920173121560) (lf 5570256915) (lf 5570256915)) (node (lf 846777897163571364) (lf 9298023790048298139676) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 6510272597) (lf 8191201120230085984264) (lf 6510272597) (lf 6510272597)) (lf 141303419363561)) (node (node (lf 51129505521691) (lf 13423181963) (lf 51129505521691) (lf 51129505521691)) (node (lf 68723839311925) (lf 1135023665873649748) (lf 68723839311925) (lf 68723839311925)) (node (lf 140202833862815) (lf 9445669792535699652622) (lf 140202833862815) (lf 140202833862815)) (lf 113643749955258445950943288)) (node (node (lf 432380750814478360) (lf 125357748478052) (lf 432380750814478360) (lf 432380750814478360)) (node (lf 17248559293) (lf 8486511196778003169364) (lf 17248559293) (lf 17248559293)) (node (lf 130307766132963) (lf 9445723845626832846880) (lf 130307766132963) (lf 130307766132963)) (lf 141304358756543))) (node (node (node (lf 1105927) (lf 3359079) (lf 1105927) (lf 1105927)) (node (lf 15906349229) (lf 1008916277895102488) (lf 15906349229) (lf 15906349229)) (node (lf 16040845519) (lf 140746078847027) (lf 16040845519) (lf 16040845519)) (node (lf 139104396091565) (lf 8560226107782356140102) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 2080563219) (lf 954848892238331932) (lf 2080563219) (lf 2080563219)) (node (lf 1466519) (lf 9150611967044938924060) (lf 1466519) (lf 1466519)) (node (lf 14967087323) (lf 8191345235418162102280) (lf 14967087323) (lf 14967087323)) (lf 1007733)) (node (node (lf 6241624093) (lf 1035935128356700206) (lf 6241624093) (lf 6241624093)) (node (lf 106115557138605) (lf 1144024268595511348) (lf 106115557138605) (lf 106115557138605)) (node (lf 8657838175) (lf 936833390257455130) (lf 8657838175) (lf 8657838175)) (lf 16980598971)) (node (node (lf 1335331) (lf 1080980471888609364) (lf 1335331) (lf 1335331)) (node (lf 459414446226858050) (lf 9372081032898448162936) (lf 459414446226858050) (lf 459414446226858050)) (node (lf 131407277777095) (lf 8191246171619522560036) (lf 131407277777095) (lf 131407277777095)) (lf 70927023743073))) (node (node (node (lf 1122313) (lf 3473785) (lf 1122313) (lf 1122313)) (node (lf 11745468585) (lf 7822131141761518780444) (lf 11745468585) (lf 11745468585)) (node (lf 8855446076609906966728) (lf 1044957167327445086) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 140203907735783) (lf 9445804943405474496604) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 1677910025) (lf 878300893987373086) (lf 1677910025) (lf 1677910025)) (node (lf 12953526453) (lf 1080973873006903336) (lf 12953526453) (lf 12953526453)) (node (lf 558499136593936412) (lf 7674584203072756809742) (lf 558499136593936412) (lf 558499136593936412)) (lf 1728691)) (node (node (lf 17044242358287) (lf 1144021519816441908) (lf 17044242358287) (lf 17044242358287)) (node (lf 1564735) (lf 9298239982621621616704) (lf 1564735) (lf 1564735)) (node (lf 141302345490653) (lf 8560226083593100328986) (lf 141302345490653) (lf 141302345490653)) (lf 114852675792889672121417788)) (node (node (lf 125906229469349) (lf 1117015862219309152) (lf 125906229469349) (lf 125906229469349)) (node (lf 128107132035209) (lf 78069889392654) (lf 128107132035209) (lf 128107132035209)) (node (lf 66527500754985) (lf 936857579513495594) (lf 66527500754985) (lf 66527500754985)) (lf 141304359002305))) (node (node (node (lf 10671480967) (lf 878288798956634136) (lf 10671480967) (lf 10671480967)) (node (lf 1974465) (lf 954857689472204828) (lf 1974465) (lf 1974465)) (node (lf 134155184283858) (lf 720650711733633032) (lf 134155184283858) (lf 134155184283858)) (lf 62129856946257)) (node (node (lf 405355854314045467) (lf 109962438205480) (lf 405355854314045467) (lf 405355854314045467)) (node (lf 138001528627387) (lf 864793394579767354) (lf 138001528627387) (lf 138001528627387)) (node (lf 9298167940976408625308) (lf 9445579720543152078862) (lf 9298167940976408625308) (lf 9298167940976408625308)) (lf 16712114357)) (node (node (lf 8191210140627843104918) (lf 1008911878976176192) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 12819226783) (lf 1135030264822464608) (lf 12819226783) (lf 12819226783)) (node (lf 6778806307) (lf 891800691847757856) (lf 6778806307) (lf 6778806307)) (lf 139104664395965)) (node (node (lf 15503515783) (lf 1117019164512288870) (lf 15503515783) (lf 15503515783)) (node (lf 1679499) (lf 90167939989540) (lf 1679499) (lf 1679499)) (node (lf 136904835899593) (lf 8781541995173441486908) (lf 136904835899593) (lf 136904835899593)) (lf 9482761497348356702400)))) (node (node (node (node (lf 1204359) (lf 3359035) (lf 1204359) (lf 1204359)) (node (lf 101716168319113) (lf 9297870665461944008728) (lf 101716168319113) (lf 101716168319113)) (node (lf 7449731143) (lf 135804450734148) (lf 7449731143) (lf 7449731143)) (node (lf 1941613) (lf 1044957166320730180) (lf 1941613) (lf 1941613))) (node (node (lf 945853788618670227) (lf 756690508633669660) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 1098981675319574692) (lf 1080973872201596956) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 6510272537) (lf 990866690986770440) (lf 6510272537) (lf 6510272537)) (lf 17248952559)) (node (node (lf 4093878299) (lf 125355869429860) (lf 4093878299) (lf 4093878299)) (node (lf 558481542260146204) (lf 1144037462198173792) (lf 558481542260146204) (lf 558481542260146204)) (node (lf 9371954918371161194702) (lf 9445795893325266255886) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 1153058410315284712)) (node (node (lf 12953329823) (lf 131954818244720) (lf 12953329823) (lf 12953329823)) (node (lf 17248559265) (lf 9150666047623862812768) (lf 17248559265) (lf 17248559265)) (node (lf 134705812644005) (lf 90164517224484) (lf 134705812644005) (lf 134705812644005)) (lf 9445881521099734106334))) (node (node (node (lf 4764803079) (lf 3408241) (lf 4764803079) (lf 4764803079)) (node (lf 25841409253391) (lf 1144024266716463128) (lf 25841409253391) (lf 25841409253391)) (node (lf 61579094270030) (lf 936857579513495603) (lf 61579094270030) (lf 61579094270030)) (node (lf 9298240007368016167116) (lf 8560289158177139441734) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 10671562903) (lf 1008892087766876188) (lf 10671562903) (lf 10671562903)) (node (lf 1368215) (lf 9298239962830412316700) (lf 1368215) (lf 1368215)) (node (lf 14967070931) (lf 7305604285601620901902) (lf 14967070931) (lf 14967070931)) (lf 2056437)) (node (node (lf 121508719763613) (lf 1144021519413788718) (lf 121508719763613) (lf 121508719763613)) (node (lf 139101174472877) (lf 1135017069743407162) (lf 139101174472877) (lf 139101174472877)) (node (lf 70925010329633) (lf 8560136011600552755226) (lf 70925010329633) (lf 70925010329633)) (lf 16846250171)) (node (node (lf 11208532131) (lf 1008923977362178134) (lf 11208532131) (lf 11208532131)) (node (lf 127008023060679) (lf 846775145363636232) (lf 127008023060679) (lf 127008023060679)) (node (lf 131407143297191) (lf 8781641061171104284708) (lf 131407143297191) (lf 131407143297191)) (lf 70926889590881))) (node (node (node (lf 2684551177) (lf 3416479) (lf 2684551177) (lf 2684551177)) (node (lf 1433769) (lf 9371657643955939688476) (lf 1433769) (lf 1433769)) (node (lf 14295916691) (lf 1153057309863182440) (lf 14295916691) (lf 14295916691)) (lf 140203773485231)) (node (node (lf 2214797321) (lf 963877533244899358) (lf 2214797321) (lf 2214797321)) (node (lf 16711688377) (lf 8855446054063609479208) (lf 16711688377) (lf 16711688377)) (node (lf 139103053766869) (lf 8781388847497343172622) (lf 139103053766869) (lf 139103053766869)) (lf 8121131109)) (node (node (lf 105014166282395) (lf 954870335869190202) (lf 105014166282395) (lf 105014166282395)) (node (lf 8523358271) (lf 9372081002112122585152) (lf 8523358271) (lf 8523358271)) (node (lf 141302345490593) (lf 9445777885523826507802) (lf 141302345490593) (lf 141302345490593)) (lf 141304224768189)) (node (node (lf 6641602578041397330052) (lf 1144037459983581280) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 127556839325832) (lf 936847138313863182) (lf 127556839325832) (lf 127556839325832)) (node (lf 66528037642281) (lf 1153035862406725674) (lf 66528037642281) (lf 66528037642281)) (lf 141304224751857))) (node (node (node (lf 1171593) (lf 864774700667502616) (lf 1171593) (lf 1171593)) (node (lf 483379) (lf 6862999529118679597084) (lf 483379) (lf 483379)) (node (lf 1761367) (lf 7305649318299359805448) (lf 1761367) (lf 1761367)) (lf 70926084186217)) (node (node (lf 102814874558611) (lf 1026913083346157608) (lf 102814874558611) (lf 102814874558611)) (node (lf 1126004373065261234) (lf 109964049088576) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 69825498701855) (lf 999877188910612494) (lf 69825498701855) (lf 69825498701855)) (lf 16443547861)) (node (node (lf 18144022470681) (lf 1035935129564659776) (lf 18144022470681) (lf 18144022470681)) (node (lf 70922862567457) (lf 1117018065336205412) (lf 70922862567457) (lf 70922862567457)) (node (lf 8634112179769926238370) (lf 1044923081460056096) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 9445872513900345000124)) (node (node (lf 31338833158153) (lf 1117024662070427760) (lf 31338833158153) (lf 31338833158153)) (node (lf 1695883) (lf 16576446506) (lf 1695883) (lf 1695883)) (node (lf 136905372803241) (lf 999907975236206660) (lf 136905372803241) (lf 136905372803241)) (lf 3490079)))) (node (node (node (node (lf 1335435) (lf 3408193) (lf 1335435) (lf 1335435)) (node (lf 15637749897) (lf 1026915283241828376) (lf 15637749897) (lf 15637749897)) (node (lf 7449731087) (lf 127555362160708) (lf 7449731087) (lf 7449731087)) (node (lf 68177036656740) (lf 1062977062656868420) (lf 68177036656740) (lf 68177036656740))) (node (node (lf 5704687645) (lf 810733704162213916) (lf 5704687645) (lf 5704687645)) (node (lf 93696104730989123072213014) (lf 8265096193911231774748) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 8120868889) (lf 1071931485487398920) (lf 8120868889) (lf 8120868889)) (lf 16175177961)) (node (node (lf 4093911069) (lf 136352529481848) (lf 4093911069) (lf 4093911069)) (node (lf 106115557187757) (lf 1144050656337707128) (lf 106115557187757) (lf 106115557187757)) (node (lf 9371954918370892693662) (lf 7674566195271317061658) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 1153058410315186360)) (node (node (lf 12953329821) (lf 138551888470140) (lf 12953329821) (lf 12953329821)) (node (lf 581699) (lf 9372063005305799114848) (lf 581699) (lf 581699)) (node (lf 1099005867797004452) (lf 936838887815807012) (lf 1099005867797004452) (lf 1099005867797004452)) (lf 9408965512754617893054))) (node (node (node (lf 11208302727) (lf 3539313) (lf 11208302727) (lf 11208302727)) (node (lf 11142328850567594819598) (lf 8265105198911463276568) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 61579094270030) (lf 1044949474772582480) (lf 61579094270030) (lf 61579094270030)) (node (lf 9298226494919463764140) (lf 8560289163674697580624) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 14429642899) (lf 1035935127148740636) (lf 14429642899) (lf 14429642899)) (node (lf 4362543157) (lf 8265006123018195828766) (lf 4362543157) (lf 4362543157)) (node (lf 16846119067) (lf 6051252710184853962766) (lf 16846119067) (lf 16846119067)) (lf 2056439)) (node (node (lf 120958896808090) (lf 954870335466537012) (lf 120958896808090) (lf 120958896808090)) (node (lf 139100905971869) (lf 1117002671636545600) (lf 139100905971869) (lf 139100905971869)) (node (lf 70925010313297) (lf 999883785980379162) (lf 70925010313297) (lf 70925010313297)) (lf 70926889607277)) (node (node (lf 28589986979874) (lf 1117010368419266646) (lf 28589986979874) (lf 28589986979874)) (node (lf 8486466157489772093634) (lf 135798813392904) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 9076870068535266164902) (lf 1153024867290284074) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 70926889394241))) (node (node (node (lf 7379454317793297612932) (lf 3383707) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 12953428137) (lf 8412471988117571960860) (lf 12953428137) (lf 12953428137)) (node (lf 1744981) (lf 6051225685288554807304) (lf 1744981) (lf 1744981)) (lf 9372026984762366017742)) (node (node (lf 101165808427158) (lf 1080971123556745246) (lf 101165808427158) (lf 101165808427158)) (node (lf 9150449853405299277976) (lf 8855473075661373751336) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 139103322218701) (lf 936826793187688462) (lf 139103322218701) (lf 139103322218701)) (lf 8389566549)) (node (node (lf 87421577519247) (lf 1080971125435793466) (lf 87421577519247) (lf 87421577519247)) (node (lf 8523341871) (lf 1144030867007455316) (lf 8523341871) (lf 8523341871)) (node (lf 141302345375905) (lf 8117306070738196004896) (lf 141302345375905) (lf 141302345375905)) (lf 141304224719085)) (node (node (lf 8412526040113556504708) (lf 1080989267981631588) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 876623) (lf 135800021352474) (lf 876623) (lf 876623)) (node (lf 128108608659625) (lf 990895278289092668) (lf 128108608659625) (lf 128108608659625)) (lf 141304224555201))) (node (node (node (lf 1319049) (lf 963877532842246168) (lf 1319049) (lf 1319049)) (node (lf 1466515) (lf 7084387479601361141788) (lf 1466515) (lf 1466515)) (node (lf 122609976631495) (lf 8707601867903835865096) (lf 122609976631495) (lf 122609976631495)) (lf 13577380161132323242088)) (node (node (lf 8043492070650799079562) (lf 1116999921246863400) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1548349) (lf 117661167353942) (lf 1548349) (lf 1548349)) (node (lf 3542202753600629358622) (lf 1152999578522910734) (lf 3542202753600629358622) (lf 3542202753600629358622)) (lf 991351)) (node (node (lf 53328528793625) (lf 1116999922857476160) (lf 53328528793625) (lf 53328528793625)) (node (lf 11806492703664705568800) (lf 1144040762612105318) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 64328745951333) (lf 7674737335355692335136) (lf 64328745951333) (lf 64328745951333)) (lf 2089087)) (node (node (lf 10920940896786378440740) (lf 1135043458626453624) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 1794187) (lf 103358656905267) (lf 1794187) (lf 1794187)) (node (lf 9150666052579048063144) (lf 1153030364848504900) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3457321))))))
set_option maxRecDepth 524288 in
private def p28536 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x17022dcc7090b7139763848e5c8b771c242dd45bf8e1216fa1e2c3a107890f061d083c08aef0e942bb4e5b8e16396a242c70b09091236385848c890f1c2c243448b8e16122a361c6c31e0d272e3eb89ca9d3b17c474e4ea58856100a259c4b31ead39de0188f588483090475240ad8c12186a01fc039073e014c02a806900d60ec4056835d03c60b2a01ec03d007e0aea165c05500a60b2c73b4f5b885e12bc2a885189d5f3abc0ff4c8b8a8a322a7acc0d500a5078601b8f4483b3086415d401183c200440ec415f82be0aea7abc4b10da13d5609181171a3d3d4e38887ee9a37346c08581251a69346e6b581191a353d461d184029e9f377c3a08de89ccf09ec7334f4d92e2261c3d5897e9e9712bc2734f498e661e6a7a3c78d0496199217cc27b06d60be27a2c0d700a53d0e091812f022e34827a0c543099d20ce42688329e7f114c368484390861ad2414c01903b51fde41487f69e7b15e430d4f3b88ca133279cc53d09993cde06b80569e6b042c0a38e758a6239d2799c01b08053cc623083a89dcb1c2c7724f2f81a6028a17bc27b05ed1a9e353844e9e5b0b7415d4e79895e39e2771c70b1dc53cae30a86130da13ca604680a09e4f009420147638aae1d8a792c7950a393c8e3c5866489b313642014f218e5e0bda78fc3a50da13c7629880d7031d3c6e29484ce89131c2c2444f198a8e110278bc4af0a393c4e257878b1e253c562578f138a9e1472788c54b08813c3e2a284409e1b0f7c30e4f0b8e161c1c2904f098e161c1c28b4f07855a1b342dd4f0587da0f9c2d786930cc53c0e076800100a91c4e38986d09dcf042c7734f0185ca35823b1c78b0a391d5e3ab87630da13bfe34b86649dfb28dc2508b869df70fa41f78ef984fe09f40144ef78a72151c6c54ef58fde194c3f44ef38a8a3852778c43907ba1332297c52f1de214b429c8e4a9de314bc71e85251c8114be29785450a7638e228fc1e51ca9146e28f83f30a353b0605f848693fb1c1c1b68ec08f371c1c3cd49cf8e461c043d2864b0f0525f613c82d3052505c64be817113fa273a73cc55109d5291e01880528e371c1438d4a018e0a291a4b7c03100a923463d888d091b31c1473c48d18f86280243bc2dd1cf121b6436896f11b22202436c8d110da21da468c18711a13bbe2fb8eea85d709dc1754eed854e0a8c0b5485d90be2172761cec306f125f60b8897c9dd71c1416d87189dd312b40a880ec9dcf02340764a478bf6291a772c0c31dc7114c24443a9873a0ea2405c84d1015205e42f881690db060443648d982fa061c46c45e38bc63b660f485bc9da7163c3684ebf8e0a0b6c75f4eb58e0a17c438c49f58e0a3afa4e5c70505b61ba42fb8718930b0dc43314979930a272c4fa87c512f1261675a89850f8225ba4c2c7c30f8a272a23ac98508e939de0ff829f1cee1fe24c2ced31309203e1b68ed88fe31fc44074ee18e0e1ca43cb4edf84f20ccc16786f505253b762eb89969db73b3c10247ff907a1ffa759c50f1d653b66031827b0e6a0bf24ebc62f0ef126164c287c513ad3b5e410884b909a212a76ac6f10eed23460bf88d0852f09e414b4ed38f561eb44b74ed18e521dd2767c7ff107a213a4e9c279059e0a4a4c0c809109105c60b889d30f7225ba0b8c7b70f8a26020b6c16d056605c2766c6c50ee53b2e37a8776904b1fc44124ec98ae2166a763c7050dd63b14152871890831c1437782d50e311fce3f988410d693b162b885bc9d87207c404c85710113b0639a879a90231fcc408829e8ffb21343fe482f90be20ba75fc6e90e3120ee41e883a9d7b1b2415d4ebb8df20a5275cc70706e21e6c3ce86c904860aea75bc7290ee608bc3bb4eb592fa1f1c4e74eb3818e0aea734c27b1cd13ac613d87070e6a1b42148c27905210a5613c829485d309dc1744e698e6a39a24fec7bf13f93abe417885f0ff13ab6304861c9d571ca43cc42d985b23a9a754c0b501c13a9e05d80e09d4b06dc0f84ea388a611c23bec4b501fd0a3e13c828e8ef31df435b87789d4309ec39782fa9d3f1c2c05d8453090d3a7638286eb14790bd613d82f497571bcc3bd4ba986a628fe1bf829f1cee20722d1c705147d167638481eb0aea16ea072c59d0d72168a06ec0e5054e03725cdcb4b17361f0c5cf4b4d969a2ea43d38baa9d371bdc2cd4e998faa0d9c3cd4e97872a0e1415d471f85ae1c7a402c23f053e2014426881287870e841e14e958e0a291e16d871e88eb28044e787b312f911b623686bb08e9290635b86c708d528f616d871c947728ec51e8a41091e291a749c2dd0e3d28fe16e871c947728e451f8491147528e624a849b14713a460f685710b753a3e37587169d1b160430d4e8b859e0e621d5c39d0b0e0eaa744c1f900a93a1e30684029d0b0e741d54e83896e1b42740c76b0da139fe345860d0c7539f625d84029cf700dc02a4e798dd21c6a73bc85f102139d6068818a9ce700e40354b038b4e2c0a737c3730e5239ba738c4c50dbe1d32737c7070a1e1f343cd4e6d885e199a735c70903d20aea734c36d05f9399e1b6873505f1399621980729cc707140e880289cc30d540c0837e974f1c1c32d8ae383da1702570cae3174e174c5704ae38b8a17245714e5f8b8a2e0272ec1e90b75396e0f485e9076e16f272cc21d041e0aea72bc2bf06020de272ac56d0b51) (ReplayFast.packedGroup 6 0x422e25d81008e571cac3968402a11306540388172a10f0d7c3c15085801600640ef5083879a010479050818e521f343b9507f8e4e0baa83ec7230f051f2e3e583710ca63aaa83dc33f12f941e637a897ca0ef104c21d50758c1a18f2839c7290f351a7634e9071880e113a78dc4a51e3541be257906d885e100a835c68d0866198a834c41120cf19cc21d4e6d8f1639b2832c3730f3d418e14481ff0ffe2032830c3fd0c7537be09984b509cd322611a8e7298b7377462d8def1912412e20690498a8e10e2815c70f1dae0de27f0c54f1ad137be6ee8c5b03c2047406985471e8a062c21c802f0062050c205841119d237bc12480729f2f0b84754c4b5020535a62178f9699231c142ff4c6d8c8218ec3958fe098b737748258d691912316c6364c8f9dbe0042645c1b10011316e6ee807918b600e421c8523191614e42968c91191a323c1cb84af0146318409981591cf206b43be81011d520a8c41e40a3822202341d8902b092e028a6b4cf591ad2035402980312091417e3b2855d09d60ff431b47f78fee054a82ec143104d416e21c803700a6125c1d850598a8210e282bc5830c3541560fc81c0a0a71d942725051907a0412825c4132095413e1d985cd0b8a0702826c40d1caa00dc1d985cd1cf5412e2068d69209301e467450478a9e13aa822c4bb02e5410e3068664a07b1be481e50418006015280bc235202d40fe01c841900d140f60e98290a07718241124fed82063fb407f50398e82150c269503785861c3a819d033014540d627584e70de61cac36850338002014a818c73506da1e62817c8190e9540b601b8160a057123c1d8502980623fda813c051050207cc0eb4f3988c23ce2812c0c30915408e20d83e4a0430da417b501f8926062a0b3c16702d20aea80ec45b0911406e25784e4a03307e402b5017828601ca80ac47f08b9404e335861aa023071c0144f6d828e12b47734eaf828e12b407640458c160892021c043008a0aea0b0c4171ed9057e0b0815e8a3f0794757851ea01f12ac0a28ee6a01b00640ee500b90221fe410250098c1208a2803c4651e5d4016240845c9fd30e847f45003828601a2800c065010d3ffe2338f2e9ffb00ac109805e9ff7012c15d4ff7883a3fda7fcc08d01453fde0a680689feb0dac17b4ff3807210640a280689fe302240824fef8c1a39f60318e7c9fdb0dac41e4feb81ae291a790c42b1e413fa63068ea49f9b1bbc7e64fe588f23f927f3c55d09d53f9620b85a7075d3f8e3088fe18c1e1b427efc6fb0521134631e84030e7a128c2684fdd8df20a5a774c08d02223ba27edc1d703b616641494fd9876608d42d286629faf11e41d84f818c1606c47c04e818812100c27586111d013f5625986d10c22100a7e9c5791d093f4676286629f9f07e473d4f658c1a10ac3438f649f7f10747df4fcd85aa1c6a7e5c1f912dd3f2601181da9f8f0b541494fc5897a1b427e1c4090c6e3d463b5875909663d443684fc186d220f27d1c60d045a3e8a7dfc15100d13d6601b8f589f7b1d7c3684fbb88123ee63b286369bbb3c946ee4fb78b4a0eca7dac7290f3d3ece1b687350f3d3b4e2c98ed29f6315c42dd4faf9cbe0f7c1124fad8f921dda7d5c41f0476397a7d4c3e707ea18ea7d3c453090d3e963068fa38d1a18ea7d0c60d0d0e18ea7cfc6fb12f93e7624180c69f1312947c44f9b8b0a3a127ccc69f0b2a18ea7c1c457012d1a3e34787630f163e0a7cbc78b0a2d0be639c82f89f2b08d411240c1817a03040144f9388be0ea27c8c15702060bdc41e86c70d6e11c42764f8f8dee11ca7c6c1b104493e2e2d783be9f1314942664e7d885e39f27c3c04100513e161fe87629f070ff432f4f81847608927bfc5a51efb11dc1da4f7b836e00a27bcc4ab01dd3dde25d87629eeb11a41ce4f738f161faa7b8c4ab01da001c1f24f6f811a03c27b6c5a707653dae23c8f129ed3056c15d4f6788563d962d786629ec700c40344f6188560f027afc42d008e01ca7aec05b07813d5e39a836d05ed3d1e0a88ee9000201a2792c46707513c862d783c29e2700e41d84e5f806201aa72bc06b0006089272ac40d087528e62198f468ec710bc3b1485f885e3c9228fc7030a3d215e37d847090ab128451c45a98e0639521d3c7030b510e761ce83a68e1f1bfc38747858e021e123c1c7010f050ed61cf83b4875f0e7c1d743b3873e0eca426c5c71cbd0a2613a828887630e7c1d8484586a2395a41ec27b1e41209e2178f129037209c40d4801904e2002409c84d102520ae426882a905b20f4416484390ae210a40cc85710a9205642b88189007217c40147f590be1fd235ac8450d690a7e40a829e9027204c14f4f0780c601840b64e73883239ca43bc70510ed273e1af89ce9db31c2476c45e38e12178a760c45b1d813aae3838eaa9d6b0b6c75a4ec78bb63b1a762c7091d893a663838e988efb018c3be4e938e0a3a4a747c7051d1d1c7e382871e947b1c1451e4e918e123a42080c063020103f603180fc8207018c081410580c604121e3c3a1078d0efe1d083be9ccb0184732407380c201ca3cbc7070f2d0bf613d82fc85f709ec17d479f8e0e1e7a3ccc7070f3103fe03180fe88bb0e8c22e471d8e0a1c7238cc7050e311c5e38287168f3b1c1c3ce409784fe025a149c279052516f638485bc95c71c2457145c18e12)) (q (ReplayFast.packedGroup 6 0x98412988f712560b140f1822120fe27843e889c51ce226a437691690b8644dc4a283470dc21d2c3a690870cf2130c09d808500fe2f0451e51698ffa07fc10290870dc2070a843c0630e9a130c26488bb0276067406a8884a0ff1b542eb870ea0f31e843e489e105922ea419e894510b6175c13088f6975308cc0dd826104a623dc49585d7102b078c0ff472785fe0c1418089e5128a1f343e49079138a2ea44f0437f86a21e8443042c78cd20d443d089e90e4e219c41282c706fe22ec181886086ff0d443d0837f138a20544f2830510c309841bc82c511ed20561a084e122d90dfe1ba837b0a461fac1a0823322da452427190791352127444242c78f4227a43938867104a218440a866906ea0b1c45d81a1138a1fac1a0837e858f05d41a88303058d0dee3d0840107de018c35189dd0c6e18ec3b38ea10eca256c8b489e122ba1f243ec897313d227141a8916d02ea0dfc45d83030e4e21844338815104a0b1e83f837b01d20b1c46e819511091c9e843825312550dfe0ba80631d42256c3938351033a064444288dd058e13dc3c28867104a0dfa8b4c06308020fbc35186370ece3a844ad876522d625cc8b6916f117606840ce9168a2df45b4031830322de04ac69a516f81d223740cc819522d145b6031813d11760c0c68d516b88020fbc35182650c7545a64e28ba98942221251ec27705c225cc0ba871d226e28f42d182bd068e23dc4428191175202ac46e516780c60bd417d82a30d6e1c728b2c5f71d29458e36d8288a2c30b3c8afc6f5052145763ed82d711b1456e18089450dea0c0414b8944a2b3221424f89a8a26b256c17f894500c627941a386e10e4a44d28abc21303b545563748716a10f192c3d88727210d454e39282eaa2a30dc43ce436986d219928a7c01f001a45367e68e9503b9452e3748eb6a293007c00681df04c207728a3c063065a3a828a2c22704460f8c00280f0a2871da42755141810a0f6a89fc6fb1d4542e634690b8a27b0b4437c81cf052944ee3779136a25344a4076513986ca0e62783c1751e0e21b25d5c4e314822eaa89bc2d50e3944d609d84c30e9944ce16a86ef052144c620c8fd8a25f045c1728318a25b10041f7822d0c7944ae3cd865ea2530f7403451278df6274a892c6a30ece18f2891c85d0ff144863b8863ca23f0e841d190cca23b00ac145821703ad446e3b786d0a23312dc28b5117808e00a285fc41d217d3cae3688f2b074a41ba88ac5410879444e3aa86d0a2230b4c147510d81a6062a880d1011c0e19a4886907719f5443e1fd8028a21b4404703866900f235e421d84111c4a110434b854b1c4d442e29c846516b14406226825d08961a64356808500fa35e467d910b1c4a4404591510b8a92389a414c00b1051442600c859d0785058601c8160a20f10841e58041078544162b885b8a2070d4c40251018476372a1f0c3e1000e43fe172811b01e143f60a2818ca1f702440aa80fea1f3082c0db81d6a1ef16642c886d0a1eb08ec85950f38822103c70d506187d64182878c3db08420f5a877c4110cde10f2793c063097e0bc47934f1388323c4a876c3c9089e141c7c550eb882210ea874c60d081241bc7a484029fb300e47ec806aa1cf076c00881b9051a1b42872c2e501e20014804509d8a8a10e2789c0391e2601a423b909ca1c700dc1d950e18b2a18e286fc5d91d21437625d847f012a117286dc4070aa61a8422750d9870e09c286bc7670c71414e257854f20a53fee0248ffaa1ab016c0ce80dca1a70694868c05b01b93a961d08ea4a19f011c21683c09f1710ac7c550cd81761222222c3c1088a10a42b44f279e4e040a806c00b2019432e0a18e64a193104c8244ff582063fd407f50c78a6a10e2862c4191e25430e01b8008a183104c21c50bf82a23d8a85ec7710ede166a85dc4db0de61dca5c9c50f06e61e72572c48710a90c1e572830714ce0c04535430795ca0c0c1838ae6959b2e4c56885cb159942e61169074a16f103c57ac52d08712bbe13c8af5216e2bb41858a6695cb29a4572830d15dd42de57a8309060e29d257ac27b04f22bd4572831314d142c613d827921613d4e3b08f52817302e457d8aed06022bd205cc0b915de0c2457340b9860a0c3c57240b5817202d401450b5882601aa859c4131cbd42c609b83910ed20d1a7a3c41d1e8d42be3449074a15b163c2594b63817e00a251ac5b5078d1c0637d82948d671d8437b84e886bf2174380835f210e1acc4084a2d945a2d8c517849514692d8e24c849716d928b65b08a2d09422d8a5d4c1e317512cde1898307166d40de701815119e510fe207843e90b71b6c81b47f18fe2216a558c5cf156142ae40b88529727175c2e68b7c97230ff41f98b8d8e121c1c32f4b8b80920f0a51dc3f907fe0abc0268ef890ab28ec42a8b8b092e124c5c84b8b971a12745c94855893e215424c8b8aa15316ac2594acb959642a45ba85d5170142a62e985d716ed2b2e5678ad10ba22b2a853c4250d2a113a852c41300d9428e2329098a143181c20883e49dff1e2c77f509f8cf63c3a84ec1430a31426e08c84ab01d9426609584cca12f02340848ffe89df00e41d944e989d20fac277509582661df27c4c4651f113e467c880fea12714e421c509183ae076c2f588408c8317ec51e46398c720fb4320508f83da16ea846c2b70b79) (ReplayFast.packedGroup 6 0x4cc8d751df86c20c8c41e4aad8baa2ab28eec10b1d5d476e37885a0a3b3196c28b51d797223c2a8c2c41b2309217e2a884af10bd4756329865b0bfd474e38587070a3547463b487ee9e53043406882851e51473e2ee83c6a39b16ac32f51cb8c0e105c1f251c988f2262a8d8c0d323613cae3aa87611e55471e39b82faa38b16dc1e3517b821a0b948bd51c3a02a1b428e0c1b90aed432e01790caa08f12bc82351bf8f221cea8dec65b078d46ee19d81dca3731e2c2a787eca36f0c3c16151b59d9e1c3a101cecf040511f613c827d03b90a3e0e482d106760a3a065c27904fa1af4366859b03b902ce10b820b057500ee045803b019611f4059519d8c123e3278cc6791e314396255811b21c9133601181d682d305a4125c24b1ebd0836216919c821f12ac08784cc83b308340ec51b3812204128d8c11f031d46be25a8100a35b050c7af418d82460632835c60d20d546ae1bb818c9a43044408e812b1a4140460ea90109f93003c7e451a984f209f40ef51a7824604bc6c051a58956046426751a382c6399400b8104a3430e341a6519f87d60ff431e519d8e121c2c02383c69ad704ac0948d6aa337114c2355137882244da8ccc2e520253926208840f1c91465e1c6839712e5465611791938ee218e26c9c5270a7e364a8c8c12b1b19463e38483c6a31b08bc82d4045836201127eac4091fa9462e204863707fa139283cc3e720f146263518431049218347915187881e461625683e4a04712943059022a30703447a280010141460634f90e0a2ff08448b4517d895612946a6517b895a051c077517984fe09ec0814e4b8a6a152c72551778862058c1298072a2eb1bdc2384fc5897e3f128b9c3eb22e30ff431f443f8a6a10fa8b7c6f5052545b61ed83c2a2d7004c01381d6a2d30a2c00843f587ce0fd431f51678df20a428b1c34522c304c417e515b8d6e1b142cf5159878e0f5a8abc70b01860aea8a7c34501ea0d328a4c76720e532463848c90a28f19d472a506b8b5e41aa89bc675087544d62048771026e39e2893c11101d5448e378859ea24315e439e8638a1db1084876505f82223dba7ebc40920bd1a3e217868e904708b47eb42c38586208a87fc4ab21fd43e6747914ea0ff1ed483f4f6b88323daa51dc2ad147541ae124906aa1130dbc8444f9d80923e727ccc22d1f31438e1619162a1b700ac87c44ef883213ba863c42321b528d62158a349eef05647bb50998662449a843c33322c121de3ec88768e030b4c380507b8dea41ea771c0bb1dc53b063858ec09d6b1bac75a507987ea18f282dc409224141561498010a0570e8420150138c1608a27ebc409043e1a7c015859500223e8c0ed81b7037218e43b2901300323f5a809c3cd0b823f342ff4fd79fae017a7fcc4b5026613aa7ebc8770c052f1e3b88bc689ff129427f4f7d828604127bdc6f90b3526164c2865e9e8700ac8ab4f1f8ae2177c72e4ef18a4610e2738c679087537a6350863c9b7f03440504d1b8ab2113a677c03700a5323620690e2978f12d409a84ec85db04c4176815701f92f060ac84bb026203fa5d5c52b094a42625d4c5a51efa146251ec2dd0e35288e209909293d3104482449e58a8e44324f0c421078127762148402939f135420149c5881e149c21c49a9881e431a4c7c02f1e89260625284ce92e73c946f448538362161482a474d8fe6214c3a6495b880625161d18f1e9257027c511491781a204247fc48f78dda1c5a46ec4110cde10ea45dc40d20b5204e01b881285f314e409584651de103ee07d82f8910b104c82c48678c0e404a431c6791ca921861968fc08ccf10a421785b88cc3199c1fa86609047458c4c0885a903f0e840258f7a902710547eb465d825604a464646578cae197420147278e4a1d321bdcf431a350ba636b85d5058f0b343874221922e08841328973058e27948a3895b05d20bfc180830322b6251445d822d1f9a1bd483d8bab22b22782174c26512e6094c495835304c223dc162826913ba08841bd82e913c2175c3e183790e4e208430b87fd17510ba61bd82c713ca09944b9826111ee0b1413489dd04a624ac110801f001a1ba47e6871703ba170c11986170e4e1ec417489e88e4f0d4c03083791b7e33bc411823b06ff20ec33f437b858e2794132897304a624ac1a9826913ba098447b8221067a0d044a288bb06f6278443b809911090dee16285d70db61f0c81542e9844210041fb86e911b21c5c1518eab0cc617944c742c784ca25cc129892b06a6098447b81e3058a09a44ee822108020fbc39e87bd0c6e0b1c1bc8821103a207c425885d103241fc4e789e113d23f3440789452292256c13a86e104661c941a39135034201fc0ce8191138a221446e80ab1026421c5e342c7880209a41f7873d0c6e09944b9826111ee0b144ee82531256088417f8305061e256c4a2880f1f9a27a44f089cf22462ea2110c7a106f608844ad880f13d2245c8a389e504c20994129826911ee25cc49589dd0fce0b140f18357139e218c43387fd104a218417f823322ce06ec2e181fe844308844b98265122d088648b822104d22772110c37b058e1c9c1bf88210ffa088411981bb2292098412988f712560b140f18ba903fe27842e1913a84430dec163872706fe207440b83511042212c3fe907913ca1c94174881f10320dd417087a100c6))) (q (q (ReplayFast.packedGroup 6 0xe341158342a55f09ec13f92aea56b20d484e867ea1ff023487f52b382b20412958c5d320ed4abe09880fc944f09ec13c8771026e0d2a505c079235905ee3cf87e482ef05ec0bf8177151105ee513817b141546b68d68be721924aaa956cfb70cc14aae7928bd0a553050c4f252a58476182c72b527b845a49ea94ec435010d49ee109927aa35b46b45f3cf2517cd46b603b91ad1e4a2eec0f08c08a5330be460a51ad80ee3c945dd8547023a034421c84111856062c12491aca52b10247f44f87849210cc306868d0cc52a3e13e827f07423e1a53fca8f061229fa40bc725103a205c17580e702754a3e25a9178a50308bc10a859523020cfc0084c6d881231b43b58638a48708ac3b89180a457164c7ea5185854a0ac41cc50638e3a215280cc0d72031001e08580069d5f1aa4241847f0b5a16cc8314747808e10b41068209042248aa003d185000e3aba093c1270e8d48ae0b3928ea423094c7af51e385ca370a8e8c7ef0fd61c543c782baa0c73a5c2a78f530da21e249214e419cea380a518c4652065287e7d384ec941315cc2dd45818df21b421d5ce3d0a56390202bc8dd245a015c95083ab1e4a4a021d5c05700ee0eac64a8ca90b024a621d5c0571e4a38143359211045604748f185792529015e91692a100ee015c5048c95075631e2504c07700ae011c504811d1e4a380406880dd08da11943228a1d141e380c8bb813a9413011c216860700ee418c7928d9f01a2047406e8a091a7602347b680a11c063cdc0de861b0c3e19a4336873d1c160e3c2a791d10fd628c42f785e5143e0f1c12985151ebd28c61e185db146128260238135141245dc1298e031ebe460e0a18e74a0c737747928d9f050a48aa02bc077253a4a9417f81bb0b86034408e8f452306015c81980350dce0b0483152a78a7a134a952c077254a4a72908cf252422370a952d2a51e4a370a952d22d254248466ee9211244a03447a28235000600047af900901424a8e0a1830103114a867928df2a15b164c8564c61a12e318294fcedf04e14a767928c94a53319ac94c529b82c601ca94cc0ad19094a5e03b8f5919294a560568dc2a5271a8c94951d1871e4742916cf252459462e2bc918aa5271d9431c40458c92011268fcd1f1ac54a460468c8a9a3f347c645528f84ae01ca20dc53508354a36760877ca45b4a3445d922c8883152c33a8440a51b105c03b8c952517412463752898a56051c2804d1f811a347a8eed1dd1ae149b63a1926ca50f08d40228c82a50b0b340ff412d825a1d1e3a384d2a4971bd414b522da45a3c9403e8d70a45b01dc792807d23bb078464a51879fc6492a7c4d22d1acd032e920822d019519160958f88883712b40a3841b23ba001c8c385010c8a10fa941c907037a2462940ce051b3e219e2c18866823f047c14280a09edf06c48094113895a044c1728f6ea4ff0a140e1527da12e34a2891c3a507d20fec31e91230c7549ee01592409a6b044469a495b869a453c09d46258eb21dac312895a886f19f421b527988f20eba93bc4611755446e25784090a9e446a893c08d224d49d65ad8a33093e2e02939c10501fe04c417b511b8eca3e4a75ec509090d1d763ae911a9c9715047254acf8a8638e235fc6bf1d7929ae53582f5060d29ae533810314d620f41878a7481df2b345c08b7b0b9e2b3a075c0eb01de0014938c3e3045149be54b85d314b549b61bb8316a08b4114081520d80223f24906526b8422082415d49e180820f2c4f0526981aa119c515526784e243c61529266a05743c481583d6a4cf0a8c12652658062397c03481e306ba2042931c1ab04e14986671925f85ca412492ec3dd07be03c40028228a33306c48cc525b85c2404a8cad19505ee20f43088636a4b308d48a25257845e435a92ac3fd09d947ee30591faa3df104c86091ef00d1494e5b587bd167549463a284d29e9715347a5524f879a0f02926c235033e09c28f7c52323dd492e3b884090c7d492634f8fa8a3271a7c8c9524785ba037a922c3670cc9490e3aa87ea9fb310642178fd8a47f090c91f524184f209f40eb523f848e0aea91ecf311b6148ee739864909dd48e6353871b0c0548de46c871b0dda13b28f1c0d123c548d60b38241808e08242db8240a467104c5238f6302fe43028f1c05723c6460a918c22b026a3f243be522f824639d2916c57922fd48a608b9228a45704748c1522985ca402400280eaa44f0e3c1385225a076000c7a24d4b825e045c6a5517f845645fa21bc533086d488e2d78f8b1716197c4c284870d8e1e6a910c84103b9487e1158270a43b1be44be521b80820f1290cc0170781485e7fd8483078d485633c9076a42704a46f8521182523772907c7070cc148361948102a41709e413d8342a4133f340ee52078cf641da902c7430c39480e8398664a4030edc42a51ff8e0a1c1c3f6423d883e00c4034806b047a014a71fcd4f1dd238fa8fec6070cde18728fdc41f23f308ec72b51f79f8a04128fac83d1eae1faa8f9c2a50499165e2cb86f5002147c6123878d0cc147be0a181ac847b02ac1ae823d059545161728117228947b615280e09f273e4c27251eb9466113451746a7880a1564353501b880a153480d501f891e407a8f4c10b0315479e11a903a930314ac4c051e585ca45128d1c4bb2345478e0f98281002147862068438a35f) (ReplayFast.packedGroup 6 0x2a743d48d5695633b3c9424a6195662ac453085cb14c52ac62eb8ab09567299455a85cd156503f61b280fd02d521364268b7d0ba22dea551c57915b22a8a56ecb7716e6172c5ba40fda08a03f256cc5d50ba223f2551c8ff13ee174c4f14a5795b22b845d28add174529465288a57154213ec5554a5789ee13d45514a5194a629442798a5694df29c453a84c514dd46060b18f5e8147028c21c4ee58072106477251278e2e3a3c37486368e9f07243a75117898611b2873c6d70ba21c3a398c7310f2d41c634590709bd3101c6f44e8780c210cc74350df85ae48da858c4e106721de2817d02f1091161e2c385831c1d40966cd8d2505ca365a780c50920491b1636586c5098135567808d1c974311842694add8b9a2b7256fc3a121612b6e0a681451aa92b6656c8ba115b6171c56f4ba18baa173c5d04ad98bae172c2e88ad8a163108420146858c8e1a126eccec100520ef4062848a8d0b1e0c342883b90762192419c6490d0a20e4419884b074e1ac43874d5792e6355c1728dd8a15706f45e650958cca197c0f685bc9bc312946f04fb581a204745184afb9e260ff48984aed829a2f8a573c54d141b108c227492b8de63a8a392c725013624aa392ca0d013a29ea189c72515f60c4c573472586220c3457642eb8e4a1d2c85582ea969717540de8b4a8e9f0b448af46af8e9e1abc3a84a3f8e060b140f28a3e87030dc47da437d8f923b8214cc38105320df25d6c427089d2d465138b4d969e2d345d68b50969f1dfc5a74bdb88122f6a844c1752459364e11791928077052401d45418a82364a0dcc591037141fe351925690bf057442f5053885e475a81ac22d23014076166907e9fcf02dc8444fa7817e40725f5d1ad17d5310e03a8c42807f106401f4f8388fa439a7b8c3fd20693d9e9298b6e9e77193c28b4f338a723cea6f2cf251bc93bfe7ab851a9dcb3edc32f4ecd88262bd26f0c39f239536962178efe991b163c91541b9837231562da857698a33c946f04c4d8cbe26147a44c4988c2049495346518ca2437a583c3bf17163e9a57fcafd160e124457f4c458256133a603d1bb03b52ff632983710f312fe63788ecd0b412ebe5d68b4d16a72eb45d74b4f96a62d345d68b4e96a71ea43d887a516a52ebe3de8bae975b1f0c3d68bac969f1ea43d18b4e975b1ee45d64be38a62443232ac65503da28225f0c11d03152f6e3b28fe697b301e49164bcd9e4a36925e5c42f0cc5277625d8063074227725e4d23b20ed2f160ac90949787155c7b94bb78ece42ba5dac511237928be06b80dd145d2ece20490528aeb07ac2ba85bc9763175c42d4b9f85ae1bac3f1871a96971ee48db4aef880e112c31e46cf8d9e1af42354ab995722ad43d58aa4944f289c5778b470f622e7a577c7af0f8e2d52513c7c30f821ea45a545778c1e15da347c2b723d903ce05e80f31f0518762578d691dca209a285c11d232114162858505080512b62048765215d025e22d80bf012d0b2e376871a84e746b4607423384e601d411988dd17b109ce792823320ee01d43378c2a846708cc79282cb04e641dc03a867b186109ce03a827317b62f2433d84ad179a1d0c30e8074895b01d430b91ad0d921af413d8279071a4adc11581370ee60d12165cf2517a246b479282cb17ba4a3c9598c15138a3062165c075235a3c941658bf50826430429184ad00d248a40008031213601fc5e190b1176d12b636782af0286054460c878b0d1e146c2d78488859701d47929215183d08ce03a91ad059612b4334867b0cde4aac209823318aa31445fe8609036246741148235144e311c94790b1180e2f8a513d1ad138a3134959842f0f162f8c33281191ee20ff40a1876284673c941198c2a814b029424e80a0846701d40dd8617235a1b2435e8a27072e0e348cb82330eea067c5774a2780ea43042098a27046a46b430b81bb00fe2ec4523803100d2050c4b781f3019247bc1388233026e4abc1a08bb30a7231225d9d0c10a461fac3c5853917c23ba46224bb180ea46b45d88609036208a45e2853917864a3c8588bb305ca2eda5d8c07f1769289e739919d1cbe2fe48418bb4895b3c9483b8bd08597053c03a42738c122f2a0a7c67920ae0f7c21d40cd808e10b41e140759e4a4ae40668bbb00ea2f4483b86692182104c0a78bed0d9a1af45fa8f81185618341398c092106307c2cf867d24b230c47dd8c1484e700e489883b1207e10bc27a8c18819b4ae4792807517a241dc33490c10826053c5f68bb104e625bc52381f903ee033460f9265106a2fd47c08c2b0cfe18347b3853318123f6460c4075829e2fb403a8bbb005a445c6048e55191a16947c38bf5008a30aa0a7c14f24f62eea0a7d2c3185618345fa81bb176246b4139929908124a3c5ee8111144e3004172914524ba417c893823506ba10ec1f184a3095a050c1148c191e66000c0d9882717a230c40a7867d05953cce03084331e663992961c41104f24afc8338c1e9ecf183434f906b1ece2f4411a90b2a4b346b44e28c1925662f745fa90771f0243043348c2b0a7e18342178c3124ae1e2c60092590cc94ace25d827b04fe4aca960c42f1e454afe11682150b2a004295ec47109c9289e1188a26a22f018413e827f0742445a947c133251d4aee306840920dd01d603a91ac980f0b9460352b99e4a309295bc27b04f2)) (q (ReplayFast.packedGroup 6 0xa641bc8845164e2b040ba834f167202dc07a807102d5099e186830f153a2e2424d8b5f092a138c379826686a70cf43a7432d894228da133c46f08a62d9212dc35306f107fe0ff8b41165e06f45c385d50dae0b3412d82ff04cd096e0ff8b41165e06f45c385d50dae0b3412d826785120b0c40687c30ffe2e1440a825d164d096e5a58b89037a1754166830d06022a7459c8b0910c22c9c40a880110a20ba43d087c50f862dc45c284e113ad07fe59781bd170e17542bc82cd03e6096c59381e303fe1fec400880910a2438c17f826700222f34137860284cf2e1c17487a1037a17542bc81f304ce2e14301901d0f822f345c48b71045a1de485884db153a027c5af425b965e15e40f9825b04a2004212dc1bd170e17542bc81f3179a096c3014153902a2ce44308b2681632a741ba852302ea2b040d683551dc62d9427a80b1092a2e1c8f787a1053220743fa815301d22ce41968b089dc71bcc7718e9f08a610a478b846ea62312bc2754a51833e065c528530f9ff60f1a021c04300e54c3604f809b10e54c2e44c88a1037a22f2984c447260f17b41e853058cbe07b43324b8396d62b242e68b68966b2cf45c1830516694c0e2ba85bd074a00a2980c35303c60b1480552ff8c1a1a1c32f52518a8649427ffc11d1ffe00047fb52fd8d4218ea97dce110b0e368297cc69b0ea618da97bc063020a03fc2018f570656448a533c30914cd4bd6306840908662e344a284b31d0d12c62588e86a30f08c48c352ef882610f25cccb9717321ee45a252e3a5c604449778f2518c5450e2ae91429faf2f6c34d8fd6a5e706ac27552ef82224bba5e1c39117853f5e8568fd6a5e31a1c83a4c6782564b8c0888c6725df047403f8d1ca5db038451652eb8e161c241df52e98ee24b92973c11d0222021468e52e58d1a41d2971c0d5023a044468e8a471e4a4b8a8e0c5b523814b8e03c8cb4a5c30a9c1518172a5bf188c3188402896312c41ff83f3191941060fc904103814b76257854f0c3a139296dc4bd21ed4b36966863ca5b31bcc23552d7947a017a96ac7530ebe2512969c5a712ed4b465008968a59f3c9466152cd8eb61db44a252cb8ee24b267e98636a58f078c94252c586ca05ca961c22d0d4609c28fcc60d080e1a2c89346078c0e104c8fc52b980820f3402f52b7866a0e62504c81f14114ace23f83c6a55f108c25b8402a557116487b4a2b809e119c06a80dd08e228aa73fc4071cfd012e02585b707854a9e34586648fef02d406f429f8a6610e206cc60d0d1a4632067c419148e395c06780d9047208dc14f903f1ed61fda68ecf251a394a661ed90cea51f1d6c3684f238c1a158c2b589cf885e1a2479144df89be273a932c3710e5241cc755877725761dd292cc7c920e5495e16b8718a4ab0b5c3f182caa4a70d9c7a44361873244e41b08100a4571b841878288a3df1bb451e4fc7867e3b2a5b1c1a102811bbe3778fc6852b1bbc16a8294818b03145b151d7816a2df22d1ce930b461ba43f5516d8e623b8431e4e8d88420f2c22742339e4a01e4042823298870e5c5e14c3f8c6e08b42cf4c3d89ba11aa5fdc4db08d52fae13287ee97af3c940418077046708cc6074baf894a149c2674b578b96264a366c1b11f5d09f626c86cd055a09f4157827f0b7a0134887866296072d3c5d78b569417101457344d9941647bc5eb807717d601d426c8bfb1886377434f822f0d8630fc74683d5160630f2746cbeb17f6310c5eb807714161a7c3618621808e10b48b644d985fe2fac5eb806123de1b2435e827b04f209a4137807d00f20c1c05c8c43245a188431686a3187a1ddc1d0842d09b130f65f5807518721a9461e4beb97f62f5c8f7807900ae2faa5fdc07d17af2f5c0418e8c97af08cc5eb8e8d23de19a45fd91d71f022fca8ebc60b24f6084c6218f3d23ad3a368f782331d1a2f5c8fd8bfa9d1b1a947468f2522013a363558e8d1e4a307a746d1ef0c0e19a490d8e8d17a23eac5fa521b9e4a2eea8f7ca0b1e4a30aa27fc52b09fd47b64008851058d475e015847c94171a6450582332395282e34c8a0b23973c94607448d8a2a0dcc061879b0d8e12328e2c35d015620428ddc53f0a8635c2550ca9f154212445534a5b9532296c2eb8a96a36f04746bc4abb874a0fec2cf85a10d3646b255bc3a307d213ac2394aa9956e2a9c5548aa4956f2adc55d87bb15692ade3e08ab6a35b0fa431e85a0a32f0d9c3cd4b0f8e663a0a105c02b04152c2e095811d1ae529be21483d4898f29bc58584c716292c2e26584c91615131e2638b0ea21f10048875171823a35da691c3ef07fe13b2105c20b1a450fd61fa919322e21472456c12b014d20ee45588ad00511b6654f86d9154d19fe30c883b0cfd2b762eb82c6909b213456e4ef78a5a3bda8c9c3e707d614728c8c97318a214cc6ee48b7916e2312822c04b0856471255bc7b7156d2aa63da8aa8916f22bc24d88b69bcb3c946bb8e051352385a6b6c0771acb3c9467c4d358246045c68e4d23836e076a5d2c3e907f2139a5d1c129025634d258dc3ed24a92bce58d830b15e52df616981a501bd2dee90d83c1085616725bbcb771a6e048c6914b77822e042c6b64b758e0a1c1c3f24b738b2a180a3a2c7451e9e37923a2c7450e863842554cabb0f822aa2570cd231aca35b456cc2e514d12ace54b8a811532) (ReplayFast.packedGroup 6 0x108421291048777189c0e8837d07020a7c07787090a1a00ac00685910b2a188c31886f10d8612cc1dd8ea510110eee3fa85bc853f109c1be87650056004c00685950c4618c43138579053e12bc573906f080610a432c8e851c4638848a38df8853f1e7c384850d06fa004c00685910c4618c43788627053e100c22786c309650a7e14f879f070214341be802b0b2a0eec21588099f621fd63478a2c853f1e7c3b2807b0b22165431186270b7a4414982840b084a3c9414f479f8b2a1e7c0158f251c2e326c4098df8853f385c702829f1c451e7e213837d0056002c2ca81bb0af20f0c2158e8519f2307464d8c21047a388232ccd0d1cee32a22adc6590f3e2c5c3d48b128a1b1d942ca86230c62189c89386270b2a16440e8876506fa004c006862309be14343fa855b09b613543ac80ef0e12003c2c885950ff6117436190f68ff70eec846848a8feb199c74780ee8a1b1384009800d0c46137c1be87650ee201ec00785950c4e1fd428685511d1e1df43fd47f589b61384213837d0eca1dc403d81d50b2a18cc37886270fea3a8440483071016495c3fd480b90120c1c0d48725a5c61c94548480998a234dc7748cec8feb003c3fa455b89c2004c006862309be0df43b2877100f6074400785950c4e10842ad8425220a3a3c07787f50ff73a845bb8ab28feb138426a87711fd9109e1be8013001a188c31886270fea2eb421384de8feb1d942ca8e8f06fa074431387f5086610c4216910501de1fea3fac7650b2a3a3c1be875903a2004c00685910c4618c4378862708061b0c97a84b30e1203bc3fa46c38c2e1b0a3fdc5950af21fec7428e228ff7102c7428e17053e38123facc4118ae44dc629437d8de218cc31886230b2a003401581d506fa002c2c8902b07e61b5c259870922b11e7e3d787c1163d196658c8b1d0f562c42237c427085a0f521c0c7650b2a188c3188627224d0df63b2877106fa0aac150827b04663c941cc813908dd0df625a902a80f707540158013001a165431186310c660df403d82ab07021e643b284b50cb23aaa3ccc02b0e7a3c945dd8c1502560c340f08c0913ba260460c438184f60e043b387650f9e04fc792846f860e30021c0c61700ea0aac394802b0026003439e879b1d564aec32c84a31e4a30c46078c1525ce0d0e7a0830c80f70df4394870703aa00ac0e88013001a16442ca86230c6218cc37886270af243dc1c0846f0cb2128c36b84bd08aa01ec7a49253096627f4151877713ea0d0c09d81a10e4f067442a407b8e7a1d9c3b287cf027e2e8c733830718a23a146988ddf1dd22ebc267852b19ce377403d8d668cb3100c752842507a911be3948707001e1fd477090650f3e3ecc3b387650f9e47dc237813f17460c1c5308e851bc50e063838b0f255e29bc201437d83a218cc31386590e4e1f3c1be838104e10df639387cd0c62185c85386c30c621964394870703aa07442c885950c4618cc378862706f91c9e32c87290e0e07540e885910b2a188c31886330de2189c3cd82ab06fb0df487b46598e52004c00685910c4618c437886170a0a196421787950f1641c439386c380ea472a32cc6230c6207442c885950c661bc431386c30fea03bc32c8eab06ce1e623fac7c913ea0a8c75546c38e0e004c00686c30cce2c3c20146598f1e1f3c3b287670c4618c4009800d0a0a1ca42ca86270af219648fa81d5001e18cc183813f028212ec0ac92728cb3378c7ba8df086fb1ca4383800f037619641be8ee120ca1e7c7d987a10ece1d943e791f708de04fc5d180ef0ff51966009800d03761fd43d087670eca1e343e787c91012196441e8403097a04fc5d18a99060e29ec52d82c2901306ec07782710cae12f409f8e6717461fee54c8307058629ea3fac7290e4e465c3ccc37104e11dee15885bd13091d3e006800b08560f0422c8fe88e4f41cc009800d0e0e1e64587906c8e03311c7988c1e8daf1c2c39692aa8d5f487c961877a8ca31c342a48b6c8b7f2b44563849b159115ce2de85bf0ae61e5421786648993167c116859a88df0ac43c685ba88a701040f785bc867b3bb489c432d8e521ba43e48774832b1eec0ca43258592439c12dced704b50c361198be685d324d43dc893285b304746b5428fa36a081a133c07d17b107fe35787f10511065626286ae830b1ef41bc415381863af207ac34109c22d8a058cb8716820b2407a8b2f0162213c3ff819505a62c240c282ff207a2de40a98b8906220c1454e8b3912fa0a3c88886b715a606ec2ea881520422c9a0a9c2d305fe40f45bc82c920f60d4c8af8a9d15a606ec18185d502a5061658480f5165e06545c38b7103fe0cf47cf818483ff2c245c380f5165e02c4424881916822dc43e28b890fd21b544b9832506762ce454e84c90e4d065677e8b7081632dc41968b4116e21f1424d8b5f0df6268c4d082d30e023e7c17f81ff15a60ba45bc81c703aa12543fb8b65032a06742298e9f0162464c73c846e83ff12540ff8b6481eb2e1c5b880f5030b126c5af40f5970e2dc45a087c501ea12545b284a1146e099c0c28ad303ff016416c4185970e216c2e186db05020b240ff8bb10b9e2de45c28b7f0dee15c43288b2704b6208440582890376167a07acb8716822dc413387c510a2209407a8a9d030a0a6207ac851104a2e1c2508a3704ce1f14164825b1cc2)))) (q (q (q (ReplayFast.packedGroup 6 0x3c946ff47938dea0772380c9df11f2175c4f146c388ca21f2357c90d0602241a0bfc17f02fa25c2347c96f09de1724742403f9e4a0e846ff80851c160fec1f8807f00f2328467f803f1b521a3c71186af1c4e2374714869322611abe1d08dff07f60fc434f9131179238a2347c3a11f9e37fa01fc0851c1601fc65083a11bfe00fc8268e22807f06ec1d08dff00fe328403c8cff186630bc2e1803e8ccf0fec1f4822f25990a3e166828e8cbb2634247849d0cb3262c88f887a892b125c24a888e8c47269c4d884a187460e84250849510fa43344d245bf8de2166a2ddc4790a4a26da2d1c5a3137e124c44745a38922127c43f45558b860f5a295c8a912a20c2c4c1427f800a000c13f450d8082493a285ca7f06020c3c54240e1855e0a8407044d180c612d494a446f93aa250c1848958822b12ac08a8f3288bb11b422e44438262056484544278c1a1094953437d847a3fd21a1c407045a1a9431e417182e225c4201429f8f26410a13fc145225108f613f809521ed05560aa91b280f71654015837d00f601f41ed407b8a1611bc213823d0ea61d9c1be829f03aa00ac0e88013001a188c31886330de2189c28682d90282021c22184d108be01ec3579021060e359c7f58ce680f70df401580870892110c14f823d0ece050416c834300f607442c885950c46189c3ed825914c2410c2af85bb076e1a3c42a450d86fa00ac2ca91408a1711bc213823d0ece0a7c015873d17762efc32e850d0aaa32644c0808518dd11be7988427847a1d9c1be829f0056004c00685950c4618c43198fd3182a305c6ef8129084e11bc20185bf1d42371409f8ad91a79109e14f823d1fa61d4c0158c9703a21bc43138cf50062109c1cb80850d5e380411a90b4884f0a7c67a802b192e3fac6b94343853e16542bc879f047a1d9c1be85950e7a15e40958343084e3cc46f18e170cb2129470284430892133c2958d77183e003431180130c62100c11e87530ece0a7c03d81d50c6643dc25e84591d4204fc5288306884f3a146114343853e16542bc850d0e023dd46118554847b0d0c14f85950af208f4095879e847b0df42ca8343053e109c380802b0026003431186310e7a15e47428e0f1846388c11e846f08061cac78d90f7096e385a213c343005616542bc8e85193508f62ca8c1f184230740dd873d19f208f47108f1b084e385a1a1c5791d0a168c286866706860df414f8013001a188c318873d0886100c3cc84a3182e142c3614799853e004c00686230c62100c3fd87990b7d1fee14f8c670c62004c00686230806128c28685a30cce0d0c39e86c31c1a34f4774807d19e91b0e26785290a8602146ba4343853e0744009800d0c4618c4313873d0846100c25184bb1fa6319c361855506863052361c7090e0a474c530819102751556009800d0c4618c42aa46678a1a004c00686230c62199c95784230e563f4c6188c3521ed199e14f85791d0a38743228e148b7f1cb496d4437881e10da2d1c37d005616541ed844906f9157e40585b88a1b0df4015859507b5142e0958c1686fb0a7c0e88013001a002c2c885950c4618c4313837d0a1614342af85a305420ab44fa80ef0cce3b1420185030781168e31381d1053e0df4285850d0abe165431186310b7e204a2afc7670aae1f642d1450d8c4e074428586d706fa0a7c007850d0ece1d4c3ec85a30abe1b0c87b87fb0342296a3fdc107174612f47f645a382820b6452d450d8b460df4291829f0e7a3f4c40e850d18321fec60a450d8c4e0744285807b0b22165431186310a1a202c2dc8812903b38043fd8e029027449c077480b884a1fd69828ec50cbd168e1be829f0fea189c31981d106fa142c30b80750fbe1f6407782710b22165484781ed0b463b123fac4350ac1142e3fa837d053e004c00685950c4618c439e880b0a16204a2aad2af08461cac87b450b8a46142c702812b1741142e29184230aaa100c28584a3099d204e405837d053e00ac009800d0b2a188c31886f11c76383c65892af0aaa28aa405c37d053e00ac2ca873d0af220243a7880b188e391c28688131c651436006800b0c4618c456f84210a19202e2918f751c2e1fee2528c4486fb0a7c01585950c62189c2bc837d0ff6202c3a78809175a1e7c7ba8e1719f200c47fb80851aed202e50688099c763dd470247fb86fa1fd614f85950af20be43cfce851c1d19667ba86591c2d1d3e6588f7519351b5e384870501dd168e00686230c62189c7528b910b45109e03d86230c4e16fc213465982562eba2d1c00d0c4618c43a78ea50e5a43da213c42f0cbd0e063ed925686fb0a7c03d802b0b2a188c31886330de2189c236837d0e0a1c74893915d0b460a9c150875321ee0e042138afd0cb21194700465988c249a4652442780260034007844f255e0fcc210848b08b90e063138633005601ec14f837d22ba16542d18f25070211b48854381992e035450d437d853e11b40e885950c62189c30b80ef084e0e0403a837d08ce11942df90b71c1916fe3848013001a16442ca86230c62199c201872b096e43da286c6d707810eee25c90f6870311b41dd838086fb0df456343bb8b7e119c1be438188da38042df846506fb2d6c2eb8b5c853f189c0e8837d07020a7c07787090b221bc431885950a1a109c36184b3001a188c00984030cce1fec1dd4427889e) (ReplayFast.packedGroup 6 0x25dc60d838d06460ce4785922d01f9033e05780ce8b270e842c985a71be641dc67845939c1241dc67e4315862a27c2067c22f019e0e8435283d11221150e48f891b0b9e239a18dce0520ee35b218bc8ed0f7223fa18ac9ef0f7225da12fc3d5033725a44ce87b9133d033e11780130742448c33380cb17ae2eec60481f31cf502be01f83fb07d23e6434f80af231a08bc31d863d0af21cf40678667061a2fb460a854317ea06c4092889d0382133c19c81f307c63e5413840cf845e1c143838860815f1a7c01f83fb07f20fc406780af05520ad4382870718262e34616867513f627dc3c087ab0f5a306c4e6897b1e16066c1cc42378bb6094c3314193850a00fc515893a831b00fc4ef818d12f6064c4fb87ad13f61ca47ab8ecb14de25220c9d1330dd225244a2872f14dd063612f908711fa06f44a440af819e255434f83fb07d200fc1d183f1031a3774057863b0c7a3b4c394891d062e19d42ed865f1bcd02be6ee83a11bb610341fd83e91f32366c4aa83f9074a008400d83f1004a36f40d880af0e7a3d4429d8ddf0a7e3c6c26791a518a20f8c698822922ee0b8467381050072400a057cdbd07420fec1f48f991b361a7c2e186370af2316c0d883a11bb6300c5ff839b009e01dc6738039038200240e18e73207e02bc16082370472402a0c6c0cf12aa1a7c1fd83e91f3200fc0c68d9f032618f431b803f04ca20ec89985ef127a267c187896883270fec1f48f990742367420683a500420fc47a88da10a7e10e20c6c03f019e064c1f883e912aa0e941fd8021062a3d4450d869f1f320e844058317031a0ddc2c9431787f60fa41d1863b10c21ca4769418d8e7a18cc29d831b062e063414082e1028628da405c03f019e064c1f883e912aa0e941fd8021062a3d4450d869f1f3244cc37489450e5e26845288a6f101618cc51b81430319286e8dd8e010a9635ca0c6c3a1031a164e6b791e11ae10c560c980cf0d3e0fec1f48f9907f20e8c00d863d0c6e164c18a8a1b14fe11c42b484ed027245dc0434a7f87f20fa41d192bc943700fc009801b043e099441d85ef25ad2776132883b93ba27e44fb87b912f511be54289d113aa1ed44e643159616050414b82851141064e067869f07f60fa47cc803f032618dc2c9831500fe286c41d8297034229fc2f7846f150b2a144fc87c113fd2a163dd87b713ed29fe4c6899f0f76266241dc0270026006c01283a107a620ea50dc3f907d200941d08107025e045c0818d3d1a7634e4275840d1de10c56094803f0d3e3d5c0b882e1050a0c520c9c0cf07e20fa44aa83a507f600847a8873d0d3e3e6401f83f9004a14ec0c98dc51b8614fc8d28d2d1fda286c18cc28514a1064e06783f107d225541d283fb00423d4429d873d1f32064c17082850631064e29d8193027e22941728d3b1a7a01e45118cb494df00fc180890b12be1ec43e1896522962582528c73d007e241c18d894914571ec43e1894f2296252a50dc73d007e0a047e3908722660c6c394842713f61eb44fb41938a761cf401f83f9004a3fb4082819302ae056483982850636492c4c0c9430f66253a4aac23304e5033e1fd83e91f3200fc4aa80cf04f20a841558233061a30045f6839906ee0a1449d49558d3e0fec1f48f9907e22fc45c68c2d17ee3e0403e8bd490c3248c48e87a9123d109e50d87b10f86280a067c69f007e0e941d08981019e3d5c4aa863310c21cbc41e8427128a0ac437485c1141b09842ff49558d3e05c44aa826512f5255634f817112aa1e94132898692ab1a7c0b88265130505c60b887b10f7a28120b8c9fb0f4e27e2067c3fb07d21a7c4c0803f02e2033c31b89f904ca25ec3dc89f70c4b17bc4cc40cf82e20fa434f8981007e0fe401083f10e7a189429d88c3019e05d40a0417187d21a7c4c0803f07f200841f8895502ea05c4312853b141a28ac3e18141118d28ae31983fb07d23e6401f8a2b1d6e1bd451b8e6f04ca25fc3e08970946f0fe4012810502822294454902504be4c2a515c69f007e0e941d08a1b04a2097c21385ff230a170250dc9870f5225fa506c53b0c6605d41fd83e91f3200fc89986e91d6e28348ae8141115128363d88377129e27ac6cd81bd04c2240a0b8c03f02e209944b487bd133d27764eb89830f6a25fa4ebc7c30f7a27fa0b8c3fb0d3e0fa431b803f0bde112413281710f8e262e3e189d082e30fec1fc83e907e205c43dd898292ab0fec1f4869f130200fc1fc80250742262c31b80851ade2554082814300fa40fc96749559ace35544b187b512c217bc4aa49a187f2009408381031a69262e1f4803f07f200841f8873d0c4a033e04280ce8a770fe401281070a763fb46ef81191a6114ee1fc8025020e04bc08b8fed1a79033e00d80830742359c6b08c6f1ae62fa45f28d6f025e3c6c6ba853b099e46941f18d1d019e45dc9674981807e0fec1f483a30c7618f47698729123a248c3d887af0f52243448a8b9f123d202e0a0889c8f3f173448d403f8f3e202c1d0803f0f3121ee17280ea807f3c94041803f1afa412c705417f82fe236c0c388d29027170c1d2887b11f6174c2eb89db102627ba49acf251c4521ee1d285cb0b9a171447f881311f121162e585cd11fd207633483fb07e2198c4f7824f0bae23ea409c6eb0991202e792803f1afa078465047fb83d217023cfc3a10f33)) (q (ReplayFast.packedGroup 6 0x1e9613783fb004e004c1f883a104b209ac33181d71d8e2c5a38dc6c305ae1c6c16586b72036465c01f826512421e944914a1b84b21992361c36104de068c50d86c307f60fc458e85e504b2198a58ec3fb07f20fa41f88025089e159412c814102761994190850f02091b0e58e82d7008a00fc1658b1f1af2384406986c2963f19b47098d7b0e82034c4484a1b85ae00fc50d856b163d2c9e593867b0cda3822593ce070cea389258fc03f13aa1e944ec8367256e245258ec2d706c2068c022803f004e004c51e92470dd603741598083043e4adc0eb8b090cf62c5e5518d9e961f186448c4361961e0d8456f4b0f961e00fc1fc83e915be4b8c8f788cb09da1eec45c80dd010615aa587c03f15be0d8497188cb114221ac3dd88b924aa2bf604e88b086c30b5c1fc83e9004a040c1b0831f21be2c2c44e4adf84de00fc40ec26510392b66446809912912076490891f0f6a24723cfc44d0ad51c9628789fc86630e941d0881c83470994137826b0662011401f83a50742096448e889900fa021447389050e4a16e43cf81a28e4b0fec1d283f107421c943318ad90731226644c86770cf6381244cce1f0cfa381a198c045007e2b7c44c8335066209bc13588bd22d62bf433b891c961345ac57ecda715474a0c4734899871a2b7c02283f907d2099444c826f070e09ac45e870124ae27d437684ed16151c065518700917b0e94013801301ca166c14681d691332b7c022826f04d6230c44c85cd0ba6175c45f88bd118e1bac7644ae78de611c256fc38d1aee2b7c132917111392b7e01f83350a92011470f803f15be381448a844912212b7e1d08df9081a19ec21e4ad9854a16f2569c5f512d12b4602783d2853737748f18d3a840f03a46984201840e0a6c1004ac992d22b042f7883a958f17bc4cf46258c4a2b062f685eb03351896312883a95671efc3e289fe908b21144ff87c513a92a7624889b6952317e44b44a858de62fea53fca030f4e27fa537c3731d55294601f898312fe1e8c3db8987172625c251bc83b0bf2066a16dc2db11b128ae03a8c0e93bb027443c49a183420d32493c7b712e121163dc87bf13a1207632785b890270e941d089771db223b2405c50709091dee4f785d113b51c961fd83a507e20e843bd41a9908a06a44fb462f8b8a172447e45938e0e1ca44a2453b92fe171c4ba427d857e48aa133c44b07a109762e7899c831b0e8402e83d4819f0e8460585a7185902be1748926808b01141368045019e189c31580af007e0634137891f121a1ee4490424f862e24020c9c3a11bb6169c6f3418d874a009c009909101fb1bac2cf40cf808a0e8405783a5032616e407e80cf0d4a0e841e8899481fb0e847108df904ba099c13481a31209033e02283fb07d2033c134863e819f02bc02286a5032618bc48c86690742171c2e4859300ee0f544ce89cb11e1011605780cf0326093c1d083a50b7200fc1fd83e900420fc429d80fd0c763f0c31b822d04fa01140c689df0b8e17244fb8ebf11f906362e288130b963afc4f14045807e14ec1278de31c4237245e68045031909f61fd83e9015e033c0c9824f01fa18ec1168637007e14ec01083f1074a3f0c1d085b90736006c4f689db04fa378c7108dc9179a383c33a812f1c0a408c45f8e17010a04f47c0917719f109f640985d11d7e27ba127c3a1074a16e401f82a1055608cc1868c011812307c615839906ee4b4a07ec3fb07d200fc0578193049e18f429d80cf01fa09f229dc3a1074a16e46058c23185a169c33889ec84fb02bc01f824f224609f418cc0270026210475a81d684fb00fc0578861049f0e9426486330dd627720d4c5cf11f9068e7108dc9047633e20c9c0cf015e00fc1fd83f907d20fc401283a10d1a2e3413e824f183e064c18c87f501fa202c85c846f10761adc37c86f7232e0d9c1cc850f010a068c0d492f707a21c9218cc193015e09f41278c1f019e378c1f883fb0d1a2e341f483a500423f0c7d1863722be2f3429d8318832702bc13e824f183e033c6f183f107f61a345c6803f07d20e9401083a1054a16f4331865f1016207407e8f510dea18ec7d18251179a064c0c6481d87f60fa431e82511075202e1fd83e9074a25143948c3f0c7909f61fd868d07d2449a127c3f107f61a3413e85a50cc6202c2e685cb11fe093c48f480b87e21a3413e85a507f6198c4fb85cf11fa093c48e427d87e20fec3468b8d019e02bc01f83a50742202c13e89ed1db216f455182ad260a277c07e8999089211ba13ec80b00fa033c05783a500260fc41d0881d04f209ec15082ab055a08cc6008bd704fa16f41cc82530d5e257240ec3f107f61a345c6803f074a0e8440e8ed90b7a2a8c98289a113c603f42378449145520761f883fb0d1a2e341f4865f103a4b9407e8fa4934300fc3da85d711f203f4480480b815e00fc1d283a1101619f44d08cf300ee3e1c1ea8ed9145726742eb88f093430e8401f80af019e2554405867d1be60fc41fd868d171a106401c89a1145603f43fa4a2b87d20e846f98fa31b86367c0d8904e934300fc34683fb07d2277431e480b8d1a0e841e8899881fb0fec1f483a500420fc47a887291da9033e057803f07f60fc40678c2301fa30b4333c68d171903f61d08c0b0e0e1c1415c870907f20fc401285a70ce227b44f789f30d4a1e8c3d6878113e2) (ReplayFast.packedGroup 6 0x9c009826d063210f4191833f0682077a21ec273004e09b40098319180e0bfc0d18975087a24ec37285e312fe169e2fb8e94887b0cec4864319834609b44ba8045007e0e8418c89830dba0c8c88087431bb624342d3897f0f6e25c42f181c911da17546f1843d12ee17844b4443d8cd2169430084471bba103421e45e392ea06ec1d2802700260e8449d81dd21c6178c4068977105a171c2b6858c8b4f0c64191826d04be0fe41f480270026169c27286ed1f9a3bbc0ee45a7834609b412f827309ba25ac2d388411d26277449d45a7804e004c2d392088647068c136803f1076179c7e683228bcf009c009914c863309b412f82730346011401f84e109c625c44b5831912f61ebc3e08987065a25fa18cc1a3004e004c18c849b12fe3afc910431983462b4c24d897e84db097c13981a3008a00fc1d2826d06321384378877512e2166c39489870f5e1eac4bd85eb12fd0c660d18045007e0e9418c883b0dd6179a18cc1a3008a00fc564898322021d0c1d28de30b361bac386897e84db08ac139825f026a068c022803f074a09b418c828d0bcf2b242cd4319930600fc0138013068a075c75a897f0f4639a44c3426d874a42f419f85e684bf09cc13681a304be260c0228779062f0d04486425f8346011401f825f062e03944ba92fb0e82440470f897b0b8a174c4094317807e011412f87cb0e8a068c18b85f112ea169c18c88ec8b4f17ec4b44317807e011412f87cb0e8a1cf40d1883b1522068c01f873d062e0c645648974863306f4486833b1275097e01f80450e8a1cf40d1802700260c6441d825f15222b24603425f807e011439e81a3107644043a0897f0f46261c3c98e0f066225dc2e785a7049e097c70945f7804e004c2f585f7180d0c6601f80450e8a1cf47e681a3004e004c191822b0632077a191c03f004e004c56489690bf60772136c273008a00fc136874506460cec3d2822b11691e96191803f0e7a1e9245ac03f008a1f2c3de85f104d2277c4a481bd10171e7c47e47cb9b4e1d046d0479f940226623c9c3a11bf61d046fa458787460e844054323807e1ef40228793064617c43cf891d220217dc3a08da10b0e24623cfc91d008a00fc88087411b4201142f888e71f9a4a0a3c9c03f008a1d143de873d0346009c0098793180e189445e4793804e004c1918eb50f26077a191c03f05131ee448f426d84e60c8c3cf8289008a1de41a0803f123e1f0c136891c85131e7c13980450ef20d04013833f05fe0c8c01f801303ae2fe448f890711ce246416487ad0f861b6c94185d51246247414487cb101a24143ff88148f3f0c8c3cf827284bf20ec1d0821504261a6412f479f807e068c41d8ab313aa06843cf489d8df2168244ac03f0f4b068c237c26910750c8e139832308de20743d28861867644ca3d2c81d0f4a253402285f113ce24040de8da110c247bc23289b290c30e8c43088778dda11aa430c891013a26ca2f8c3a50be1207602283a5103a1bac563859a903b009c0098fcd03ba1e96500899e8f27085442045f18dd61682237c921064709cc022803f0ef211bc3d8833f0682009c00986e90646077c2f8891d1396239c9418ead1b2d17c6880891c88df09cc022877906821ba43b9872912450c8e1d2859b0b4217c48b542738346011401f88a904e60c8c463846f0f7e1ecc46588cd0dd21ca43b9446f8646231c2378fcd114111be45c8323118e09cc1d1828108de21ac3c988cb0dd211cc57e479385020c8c4638273034622a4022803f074a0e8c39e87a70e8a23341a38eb10dda2bf2237c323118e09cc0d188a9008a00fc01380131d2621dc51e88cb0dd61ef446191010bee1d040ee930b1b410c8e13981a31152011401f87b90f8a1eb43e188cb1172233446190810de622c424f886b0f3e069c45c4273834622a401f83f9074a0e8c00d83f1004a09cc19188c70f8a1eb43e188b9119a230c26d87070f9639bc39484d9116201cc07f88950eba251473386f5114a22841808d3119ce127c0a2886b034e359a191c1a3115209cc022803f074a0e8c382832311721f1c3d988c3119a0cde26c875d06590c8e0d188a904e621dc43584db11620fe41f483a3074248dc1538489092622d2139c03f07f20fa41d188cb09da1ee446381a58dda11c20d1c1a30356068c0cf8337008a0fe41f483a3034a1de457384e6834b00fc137846f0646068c0d28273139a26bc24e888c84e700941fc81a3032e03fc139803e866f0e340d1432387f21bb455b427387f20fa42758c6711961eec45c41a3834609bc132891c8347068c13987a50646099419b471b804e004c3788792866f01143bc826f007e218440e83670a9a41ca191c1a307f2009419b83230672040c38d47a5a2ba068a139c1a304de011401f83fb07e209cc5938b8d0f4a1ba44a2872914351e960d1826f007e011459383f107f62e3413983a507461e9419b875d0ad620723d2c265007e01140d187a52162207648a87c1123d1e961fc80251fda1c6e971889c8d870ccc74541a383463f3456f41a384de00fc0d1881c8bcf08548b5436186c649120d1c361020e09bc1ba8045007e0b5c361871b164e2c5c3d28e071af2152c0d1824704920e6467d813521fa350a0d1c26f034601141fd83f10742198c2f38ec716111e9601f8045164e19ec3d24b1787f60fc495b82512489))) (q (q (ReplayFast.packedGroup 6 0x81c01f81c9130625fc3db89710f46261c19b8045107644043a087430632234c3498a508633254408383f907d20e8c0748d311a7a0c641a3420782e2041c01f81c9108a0cb419b8e69088e07240b8810703460d1c103444782e2041c01f81c9108a0cb419b8328840f05c4083803f039221141968337034620ec10386931725081e22387b912c2081c470444792c6081c471433787f20094081872501fd0cb653f87b90f5a2812194c10707f20fa41d18c670633215c27641c983920a54186c02502e2041c1fc804504c60ba608192e2852b068c12e893b051211b44b5849f092221e488f896c851300fc0d1817102120a244c387ab12e2136c1394109820e0fe48bc8bdd02120c32144c7290e0e25143798273813e25aa12ec03f07461eb43e18ae702e2011412e8779049e09b65858171020e0fe40128c6702062f044fe425d82e2041c1fc83e909ce097408383f9004a093c73780ff1cce09b41038939013e255a103c303040d09b6467809f11a909761fc83e9020e139c1d283a3004a1dbc12787071cde3ac43ae80ff09b22f7446f80e912bd093e4da809f129d07260b881a3007e25fc127825d0223136c4d881c9007e05c40d1897f049e136c4d88107008a0fe401282630206044404d888e82231bd413c83a5074625f43ae811117bd098e37a872f06521dd212ec3a325b201143bc8171020e0fec1f483f104ba097e7938c6684bb26c402281710ee61bd40e4424f8682274438387290a3e13644a286f30dea07f64d881c9813e252a0b8c1a3007e09cc12f826d02e20a540e481fd049e13841a087070e5209744e8851f09b2251410a871a84bb00fc0d1827304be09b40b88295039207f412784e106821ca438387c50f86273426c89450e3617e44c6424f804e004c41d8a37158207720fec1c9052a05c40dd826d0346011401f83a504c6166c35b86f110762114144894b13fe29fc15f827d06622ff4406831505d21ffc0fe824f0396247a0fec1e7074220540fe825d009e111c1ea4289808a00fc14a81a304c60e942cd86f1107609b43dc828884c7072414a817104da097c13981a3007e009c00981dd03be0cb418c87c30f8a138413189cc865b07240b880270026077c0ee829504da097c139803f065a13844e882630a3d0cb60b880130392009c0ee829503be068c01f831984c620ea16dc3a51ef50a26134892083930b6c022803f052a09cc12f826d0b1a05c40e4828885b7011401f8295034609cc12f826d0b1a05c416d81d305130a2449042db9076009c009826903b50a560b88045004e004c14a82db24120e9437585eb0b350b6e18c826d04be09cc022803f05b6138419684510f8e1ec44ec42db852a05c413681a3008a00fc1d2802700263f340ee881d0dd61ef42374295807e459413681f305b60a5218cc31904da00fc139833702e220743de81a3008a0e940138013180e1bac237c6250b350c660b882730b4e09b401f8337052b05c440e87bd0f3d05c60b8829502e209b412f82730346011401f83190f72163423789208b1b00fc270833f0bc50c660b8826d04be09cc022803f0b1a0c6427085e38dea3b441a0458d8676247a18cc03f03460c5e2c6883a82e3068c01f8171063220ec18b858d84d2247a18bc171062e15e418c827304be00fc136884509ba1bf40d1883b074a0e8c3dc87ad129a281475889630602163444a83448b1b366c0de890104c6248218cc17104da097c139803f09c20c642b7c51f1316273228fc7c70f8a27da18cc03f04da05c4139825f09c20d0438384e3062e0e941d184d90eba147c3e2894b0ade06f418c8263123d15be1a083e91b360ddc1808d5912c237bc733451f934e274424f84911106447c4db4341868227643d689d086831f143d98a02863323d43e288fe82e309b412f8273008a00fc0b884e10dd20c6419b832d05b63bbc47a87b312050b6e139825f09c209b401f82db068111464fd87b313990d0647e87c711e90cde382825f074a0e8c191c75d0542236218cc1710dd209cc12f84e1062e15e41368045007e0c643648bed0eea0d0494143198dd21c141d283a30eba2514196872f130206f46cd830112b21ecc4b24171862e05c44a6899f06322804480431984da0afc12f8045007e06f46d38319179a17d42f289f913e219b428f4319807e0fe41f485c30cee23dc4fc831909c905c618b826d04be09cc022803f07f20fa43df832302e244043a1845109ca250c19b85c311ed114618c843d84d2244219bc6dd07360e840de8d9d1b3609f409a880d1a4a20b43ff808d0b1a08042b790c282e31b743df87bd074205c44a489cd0b0e09d418781bd09ba26f46d38bef1b3a366c13e89af08a21cfc09b8807101a1fcc6ac87ff0af60784100432384da00fc3de880b04da00fc3df916511ea0c64478431784da097c1398045007e0c5c1d284e10646476c4e387c513c50c8e1d283a30e0a17c44e387c70f66277c19b89ea862f09b401f831713ce1ef43dc87bf13be278c4e3899106330e842fa844707a10c5e01f804501ca068c13685f113ae1892136c1a3008a00fc1d2826d062e168407286f115910c5e0d1897503460c5c134890c862f09b412f82730346011401f897b062e260c41d86191b4e0c6447681bd12762184486431983464b4218bc4e112e21ebc3e0898712fe0c5c196426d84e6) (ReplayFast.packedGroup 6 0x39427b468580b60f5a137c3fb07d209bc342470f9226127c438468584ca18f2311c5ef0c6d0cb619688f88bf30e941d084a11db21c022eac3a30742126c311832313a2123c86689be8b7f0e942df435b919a229446188bf06b61a122cdc3a50bde166a2e7c27b0e5e1b922e4c5cf0baa17244f7418d8bf2063237fc2711f821aba37ec3a107a20f4c02e85fe8dcb1c1437489448d5f1abc48546c9974e1f3c13846b7874a476a0cdc3a103351a864898907013a21c234ac07517e515be1fc83f10f12145a27dc6e104fa1fc43a542db81ca0b6c8b544f795462f3201fc56f0fda00fa1a0c4f713b20d0447244f789ee236c27988d689ef13dc27d89b68d230954332467f87f20fc42378516891b180c24685fc8c030e941d186008cb30fe432c466d927e127c43942c98daa0b24817870e84b71b54164825b0e1d196637b8ab68ca71bc42c9464d83ba42aa312c3a30dee30f230ec491093e196223dc3a5074211ea300c2790dea1b422fbc7290dd23eb22b7c56f12e225fc3e0897a89370c8c311911f09362a722f5c3a31509179e37985e68bd31bcc2c945e78746138c23945e3874a0e8429585b8858b178c16289fa8bc7192c32689ec8b9f278c2e789da8bc30e941d085e10b721a541e84205859a07942e791ed0409171e1d0869b0d420f422d4c8ff0b8e23e22d3c9b30c3226ba2c6c1d30a1d16060f29284863f0fec1fc83e9074a0e8c1f8802502063c9c18f84cb0da10cde19b89008a7714ec0de89490c32253229dc9010c3223f2295c3fb0026008400d83f1004a0e8498293030cbd03f62f780fc8a3f172c48f450f874a2272273c3a5074609e42c0435186a20baa265c7050e0e1f9a250c4a1099627da26ec9e3110e12644dc44cb894227b42e389de89431dec2e285cb13c512361d283a10ff511ee0f485e90b790c8e3118323093e12744e8432391060c8c447445188f621fc228887c88f711ec2288497134d11ee4db849d134911be1fc83a307e20e84242848901861472228c493091e220a223c921161e24721a3c0b725890d0627a89c2858b19244f9429d8c8e24ba0c2c2c5068e208414e818512c20814767901c853b0b141a04185858a0a740f28185060a2572213c97f12ee0e06166901d03ca3b6a1a3c84b0ffa407410281e513dd0d061a88305030905c62e181710f420e941d08ae30bb6190c4c8867f0f050cde475830f11d90cb64ef85cd13b503f61d280fc84bb0abc12e43238936128213fc10b04fd0c6630892f8862f04dc8a143158bae4b1a188c69718850c361179124860701045bd42078f62081a174c42520e10a562028f4a85133c944aa42778dd20e02025c42b009509ce17f8a6a84db0c2440b4263a3fe474212fc42b244509761539216849f0fb47b842078cd22d4a090c121200d07f62a7861c80af05d402b41c9881246520d1c69121d9066e02d83d282e33c9402240af82a2347204dc0af10e6228404d893e815f02bc458809d10d504460e580e48133231c04c888e82130e8c26e887681d30e8c37d8472815f4c3449f809910f901160b88107015e0424074804503360444236824e822300fc022811102e203a43d3894d0346026444841a3815e0114074894d02e247bc0e4411182e202bc07481a31276026404f887923de25aa022c111015e1c141d283a3064602bc3748171020e01141fc80250eea1cbc1744111815e1ba40b88107008a0fec1f483f10ef2097c3b9410981d2068c08881091276260c0578171020e011401f83a50746066c3a283471d621bb41394111815e05c4083804507f20fa437487290b261dcc1509236821302bc0b88107008a00fc1fc83e9021247bc27681fd0f7a04448808e11099626ba0fec17101d202bc08491ef129a072604f89b2821303a40b8810902e2041c05780e90336011401f87bd0222440456c419b87f20fa41d181a509d904460b8831104da3d3a084c89101322532074cfcd015f068c01f80af03920c5a057c0af022203a412e82790dea164a074c0af007e1ee4088820703460e8441d884506620c5407485c713ce4c240cd40e9815e05c40fe8963040e00fc4228025020e0fe40818d4101d245c40cc88e2815f04440128171020e0fe40fe8103040e068c022803f074a0e844bf89510dfe09dc084883b130614ac88083310daa1cfc3a087b7062a25c418c88d314a20dcc246850f0c86194c4b6879b015e1adc0f3859b12ea14ec2b685a91bf2385c418847b108504260d1897f022205c408485930dea0a52088c02502e2041c1fc81fd0206319c0d1811104c624ec4bf803f130e1e8c144898284c700fc0d1811112fe261c3d1830d1305044601f81a3084e05c40fe8207065a04443d6896513f60c0c26c8263066e1c346f14337874a0e8c3ae90bd0e12308c4f585c713e5098e0128171020e0fe40fe810318cd044601f832d03460d040128171020e0fe40fe810318ce04440b841fd82e2068c022803f066e0d04223832d0e5e098c85d825d03f9111e01f81a3066e0d040b8804512fe261c3d189830e5e098c85d827312750d061a08f4c866f068c01f83a507463ac44fe8337088e21144bf89271305111e0b88107008a0fe41f480250de6139c3bc8c6717822c2a19bc171020e0cdc734420782e2041c0d1803f0392081c4bf89830f461edc4c38971066e39a40b881070346)) (q (ReplayFast.packedGroup 6 0xe941d18025028204fc0cf8191007e3ac4082418d81c2027c2d28f25008a44046128c27030a387c0c685ff032606a40da86f10ca6251401f8755033e0cd20dacf2517d601120d4c3a11e4a37ec0b885230892478470341938b4a027c79281851c3e44040c685ff02e201143d0891d123e45ac48386b71b4e216c1428745124221244898819013a0654438819b1229063604f8f25074237ec0b881f300ba39ec64e41859e4a027c88085c3094206a407281cb0a3e2472070c09f02e23c941fc83e901c2170c250874b022244042df80e50352026c27681cb0336131c7084111894216940b88111031a18ac2a141118942064c13081a881c3044404f81711e4a0e840708dfb030a032402d8cef1939061604f8f2501c2309c61291010b4a026c236817107460a7422484710dee1bf2070cf25008a0e8c34d80e1013611c41fd83e90de61bdc31b40e19e4a011434d81710336016c0c287530ebe038486991ff128906160b8819b1e4a011434d826f0fdd04460b883a10d0a027c7928e1f183e011461192d502e20fec1f4811108960c6c31b411187420f440b840998132252a04fc17107420b1404f844b260d02a679283a11c0a39546fc409f858a185c0b883a5015224742c689490222168437b89af013a027c44690d5118504462d28617058a02a44fb891d0b1a04440d489491e4a01143d0885b109e1ffc0dd8580822305c42f9811081530b140b883a1015217cc02e83d681530b1430b818502e202a412c8253123e14ac329803f0bd6066c38740a9858a185c0c286b703761bc40d485a51e4a01143d083fb07e2198c054858d04ca08ac10281f111d623b4474885b058619240f38847060237344179009036a0e9a102c3fb0b4a0fc43318f2512fe252c49986490e4a379c615894506021cbc4b041f183ca3c9402287a1250a1fe4400882f10a22ec456e89250d6219241d340a9804e006c2d281f1058a185c0c286b703763c9402287a1123e239c295890504e20b340f286530c920c541c2839512461c943fc82bb01520d7a0c2c1a902e23c9402287a1030a10d422487ef04b2099448f88e7120a0b340f28832830b1c0c2d28f25008a0fec013801b07e20a240c287e50fde1c1c1c7825904ca198c0f8891f1242239c4828e97203a0b340f286491eae02a44238c2912160d64408418582e20e845688171033606a416286170b4a3c9402287a10646163412982650fce132c16f85870eba061447f8901066e23b412d88e8830b169479280450f4206144ff894d0db608120c2c185084d0c8e48f89210702239a18dc1710892196419142c58b4a0b1418d86690b890c6e162831b0b4a17162238f25008a17145f5431b82e2112c2508f250742197418d83d4858b128439e85e90b9247f416245e989423c9430e865d183e16944fb891d0b8a099401f85e9093519762d28f25008a1aa4506891c8c9b1bd42c9803e8c3b185c334865d0cde191c32484a10b4a009c009874304a60994130892d126e18742ff88e90e52180432689248e8712842d28923120a1c1c39482570c0217fc27b443d82e20fec1fc83e9004210f232ec5a50942197433481710dfa05c439284490dda175232ec6690cb91b3e36785d48e4b3c941fd83f1171a30b232ecf2507f60fc460f8c2b0bfe18fe12b86628c3b05c47928045182611248ff45c982e2112c79280450d5238122e2c17108921bf22d4cf25008a0e941d18bed1b362fc43ab44a18b4a05c425085c9031a16a2067cf25008a0fec1f4861725fa18fc31d8a2b0d121a6c96a80cf184514ae1d280130d7a49042d0448d9e4a01143b38c01180a4b520c9c5c31e4a01141fd83e9074a0e8c1f881a90c7a448c3788767039e064c5c6852b25aa1f3c75886af1801064e79280450ece033c0c992d504f609ac357443d80ba40aa0b8c43d02e10dfe79280450df2073c55d417f87460e843a190cd02fe21bc441818110f10d5e0ce84ea858b3c9402286a90d2e388214ec3f907d213ac3768ba483fb0b1449882c5053a24da0b8c1fd131218740fe89890cba266479280450f420fec1f887e30fa21f644b489a3133e0d5c0b88e9d11e217144ca865f0c8e173483e8865091a0dfa2e2c5db0bc505c679280450fb2267c3e889a30e461f8c4b4835713320fec1f483f10c6e264430c85c51c3e1c940b889290cca192c71247259346266479283fb07e2265432f86471c4917164cc85c30b8a178c4ca461d8c3a2672376cf25008a0e8c37984730eaa25120fec3a303fa11c22fec725112107f637b86ed03f917c66fd84791c31123679286170be22444132822b03a625a46f3830f127907f6236876f1e4a07f42fe85f9184612323b7cf25008a0fa41f88d1a8bfb07f42368f25008a0fc42fe86a70e12123679280451322266430c899f0de61d544aa894483fb11b4792804507f63eec1d183a11bf626744c889990ba2387c24681fd090a472470c462f8f1212241578944865b0cb431789ed0ba623ea0c6c44b0319160647e858113d91d761b6827b07f6009c00d83f1004a198c0f88eb31f650a3e2eb828e8e970e8c8ba47458dee0fec1f483a5004e004c31e91ad1d3617cc0eb474387460e8428a848481d30fe41f4909909d603a23a0c7891da50cd619a81408e7f169c4d54725911a1864443419b8892066a38dc36705ae1f4c1cc44f7a2d6) (ReplayFast.packedGroup 6 0xe8402e85fb07ad009e012803f0e0a05c4792804507f60fa40138013074217bc388863703ba25142b780e31b4e36746d1847901eb26f44e086191371038e7928045007e1c1438889450ade05c42f783a301d211c407140e9928226e40de88f281c70fa41fd80250c6e3c941d080cf0a7617c2067c9c7091e26aa054c025007e05c479283fb07d2009c0098279055e0a8435e84d90e3a19042f781dd0c6e2fb4612853b013226e424b823317ae038c2fe4025807e05c4792804507f6004c1f887c90fb61f5c374809b0c8202a42f2865f004a09e4615847d03fa2fb41298aa2804b00fc0b880a90bca170c79280450fb21f24237867f0b9e1f5c38287a107f20e941d1802507421b943ab86ed0e421d54228805b07a610d406781fd1fce0d040828e0d1a7e314408d835b033a0502067cf25008a00fc3eb83fb0f920fc40b880a90bca197c3ec846f0cfe0e847098dfd0b76386a054cf25008a00fc3ec87c908de1ba4382809f0e3a114415086ec813f05c41fd83f907d2008402d902a813700fc37485cf0e0a05c479280450b361d4c24686330c021aba04cc9cd13aa18644e3403f82e20fec1f483a10132027c01f809b089202a431b85dd07a102a601f80991e4a01141d283a10d121a6c2dc409b807e027c04d80991e4a01143f787e90d360cc201fc09f013602640b88f25008a00fc2e387ee807f02640b88f25008a171c01f8171033622244f7809b013e3c9402287e70b0e12644dd409f8136026401f848d013e25dc054827904f6251c180895c815300fc04f80a91392026479280450ebe0fe41f892d50b261c2c78489f3137613cc60d40a9807e027c4f780991e4a011430b8171089217ac51589ad25aa1c2c24889ba813f026479280450eca185c0b8870925aa28ac22486ce81370264792804501361f7c3b280a90e12027a054cf25008a026c3e780990eca1f7c3ee825903fa1b3c39292d4813f1b3c96a409b84de02660b88f25008a02642f08099007e09a448d4099807e05c404c809b08f6246a04dc09b013200fc0b8809f0bba246a04fc09b01323c9401380130bfe076c06784471b4e2a8c04f80a91e4a0fec1f882590cca389448e89230c962412054c2cf1e4a248402283f907d20e941d08ba70faa489c7ef84e5122602a448a409f8132033c04d85ff1e4a01141d283a1013e1f9a067c0990026009c0ed809b0bfe3244792804507f60e941d183f1074203a40678c251bf6369c3ab8aa322be0a942e086651dca092467d40cf8132026c6488013004e076c7928045074a0e8c07a82790dea421c3ab8291019e0b4c2f588711226127c48f40f58132026c64885ff01d2004c01381db0b863c9402287a107422a8c4838d9d0b522fb407a89450e421cbc3aa8da11b2e247c491890b10b60b8c423885d0f0a37843c140f58132004c01381db154616a417f86f30dfe026479280450fbe126c48f40e99e4a01141d283a10d91027e5d38270813702647928045074a0e8421e82db0e02027c04d8c2309ee111c2dc85e30f0e1802054c4c51c21026e01f891b013305c404c8f25008a11241d182650fde2b9c2ea409982e20e841e980e9013202a40b8805b1e4a0e8446e809b1bfa03d486080e081eb3c9402283a10a8e14b429c8d6f1bee37d40cf91b8813700fc04d40a982e2016c01f8f25074237ec04dc40d075e125421c409982e2016c07480a91e4a0e8404c8c25184e37ec206809b08da3bc414e4099815205c402d8f25008a0fa41d183a101360264238846d0de61bdc82384850bfa126426e89bd0c322702074c3a11e4a00fc07440a99e4a02a401f83a101d305c41e98df309de01dc67940cf84f23c94022864d0fdd02a60b883a107a63c941d080cf01523bc420980e180ee33c2067c40d1de202a61d188570ba9027e79285f91c3d00fe79285a5013e00fc0679101030a387c05480e10b1a2832054c0cf013e3c9488080a9007e05c402284490fde03a42ea40e18152248448f86d5019e0614792809f220200fc2d281710dfa3c94880891d1c3e05c402287a10a1e17cc0dd88e703ca2ac456e40cf815200fc0b88f25008a1e841fd83e9074a0e8408880e1123e2484067863d15de0dfc36a85ed0df2239c1ea859f03ca0b34163804f0376080a070cf25008a1a8c01f83e907f602a431b81d31fba00fc1f483fb015218dc0e980e109ce1c8437c811104f23c9402282ff065e0cec18f83290152027c79280450f42231c45482c9119503861f483fb0c6e0aa475d40a9807e09e42d28f25008a02a4088876725aa0aa4611915f0d36165407080ce815300fc13c86f50b26027c2d28f2507f60fc488081850cbe387c71280a90b1a03861a985fe815324743238922807f05c47928045031a044401f866908961a6c054403f831a0444070809f1e4a01141fd83f907d20e8c01f86370c7a03d43f7819f066a45d427240f58c4a05c40cd80f50cda252a07ac1a11e4a01143d080f5136226cc36d885b109220640c98141066a04ec17f832b12d6039c1a8895683273c9402287a109862ecc3a88749061e1c84391896b1d3226d207ac17103363c9402283a307421b9c04e889101ea2ecc24285a281eb06840b8819b1e4a01143d08141066a04ec17f832b10f2039c1a88874807f03840b885e7007e066c07a86a0807f03840c68f25008a1d9c3af876507f2))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3224138421d80fe03a2107c431041e087408d435786ae0eb41ad435786ae103421d83a1070a48ec71043a180f233e21c2c40d087619a421c903f0552431427a8e1686af0e841c288bb0d3e01fc2068439207e431427a843b24760d5c64f43a3850a04a405343a1870a01fc45d839b881a327446e84390876327c33482a9207e431427a8c98870b01e445d807f18b90e063a987e686ff1d9496e435fa09203a21add04b01d101ae217803900d640fc11a81430cc63dfc7ad4357855232621a9c67b0a664bba1a0c60d139d0cee7c292c085b70ed427e85a505b50cde25a8f90866b2f142a8815921163e9c77f4331812a0412197cf5702010cb603b8cd4865331d42c18c9c821b0514172810d01d50c963b28b751fad05c6217817086470fac1f3879502ba1482171c42f05c50c7e25c81a4863710c494d43198d2e39b218ac2590fd90bee1b9904285c712e430a81a485730ae415a816b1e150b6e3bf866085930b2464e42d18c1a3ee2166c07719ad0b2603b8cfa858f001493f42c58b5615da0b3c42f171a3a0c0d240e982ce03a2161c68d045e1d6c83a42a9885e103421c852315f50a761c78387023627f2009c01325bd0a4600984de8183004c060427b8026475a062c013018909be009926484cf004c3fb40b5802602d212dc0131d0d08ce0098dd8840b004c7f74203802614120fec013257507c60098c8c83df004c80841eb80263f520f3c0130cad079600990e883bb004c77c41d380261caa0e5c01320dd06f60098e80836b004c73e41a98026398a0d2c013080500a6009802883031e2c2b1416782ce06047928c6f00ee330c0d28d7b0352218c6bb41a99e4a1a4c72a81a90cf635f20d4c039081a40fc73983b3076210e427a82350b4a39b46ba41a59e4a01dc66186071ac1066e3b8819a833b15046c7419b881a39541d484391d0a19a422f85232315064e04990f6831b08b42ca90351f9206168308fec8303059c7928c6f1af201dc6618e73046a103401c806920ee2f2421c84ef218a19a46bd84f50b4a18345e58d7482ff004c20492bb1fde04e446041798d1a18347ec41778e12483a07ec60d0d3e10cc7c38b8d0b5603f20b8c78b0fe9059e45d80e88237059c0214111845a4afc81a869f042a092494f4109895e3f8207ec0130c1a10cc030840909623f0a07ac6bb098103a67928d6e81c70bfc17d8306819f07a42ef8ec4815319f4788409f82ee06040be81791421026e37b8f3e813312ac77340819c5614947164045802640c495d89fc807f0b440e79166804f1f0c1924025802607ac0f78028804303bc7488aca80372b2c76280ee80270e840b8803f002617d41334013804a004c3698171007e006c30b859b074611c4009802113ce1b8c4d9402180261b7c013401b9e4a011401f80210fa2006c01280130da605c41fd83e9074a020470c86370c7a17bc264408180261b4c04f40218036009400986d3007e1c140b88f25008a0fa41d183a10042112451583d1128a17bc18c8e190a9e11ac70884631366009e36e89aa8043006c01280130da600fc0b88f25008a0fec1f487eb0cfe0b5c70c86230e39006e0128021004e0fec1f4863707423c946fd84f100260e8c242847900362702013c17100261b4c01f83fb01fa166c1a1803f1e4a01143ed809a8043004c369803f0e0a3c94515894509e205c402283e90742008423c83d11bf617bc18c4021802600fc0b883a30742009424283d1138217bc00dc6dd1371004e01f81711e4a01141fd83e907460fc41d0802500261f8422487d107a217bc2f286370cbe00842788485003637ec7128479137a26ec32389c2803700847928045007e004c3f083fb0fa20fc40b883a108920f442f2865f0736006c23c8dfd1be619bc4fd84f9214100867928045007e004c3f083fb0fa20fc40b883a108920f442f2865f0e2217bc3f1819b004a0e8c01085fd004e0424235854f0aba386c7018d750cde25ec0c188c2804f009c7928045007e004c3f08171074211241e885ef004a066c01085fd09261cfa010cf25008a00fc00987e107f61f441f88171074211241e885e50cbe0fa401285ef0c6e148c01040279e4a011401f80130fc20fec3e883f102e20e8422483d10bca197c1f480250bde18dc291801b004337ec7128e07082e10e200dcf25008a00fc00987e107f61f441f88171074211241e885e50cbe17bc01283a30036111c0108f01090a3c542ab825303fa01cc6bd8cfd1c1222147094021807e05c41d0801308920f442f78f25008a1f8401280f48027038c012803f02e23c9402283fb07d200842f785f50e2218dc040809f0026009c0548e1901ea009404c83a3091e215c2d380ce81530fa41fd803f02e200842fa80250bde18dc79283f9074202a423c8dfb0132125c29285310bfa37d41ab8d6e81533c94022803f00421c4438281710bde020404f8013128a1c842f285f50b8600943d089bd138226dc4dc89bb0a4a18642b687490b1620ac42c401381c63c9400983a104f2302423e8c1917da11e4074409f810200fc3828f25008a15bc0548944810300fc3828f25008a0e8c1d084850c5e11ba010c0e3007e05c4792804507f60fe41f483a5074600841d083d12056112c040809f090a11bc244878b0fa60a9c2dc817f0e3a35dc375832c813f00fc04f83a3034a1142071c03f02e2) (ReplayFast.packedGroup 6 0xa741078270801301140bf860d0d1a08bc0518079091e0a5c0bc80090ece41e48984009807204c4346807f01460e7c7928c951b8606c47d78009046a40fc044814305da03fc1f98f49208505fe306868d008a46341ad822f0512028c0bf82db091e09242198f8700ee05dc82185b107361834346918d045e0b6c0518037065e477216dc35b05121a343068419007240fc73982db028608d421790531e46198c2d283b508ee14641ff83eb096e0b8a1cdc795041e436408d432f8efe08bc051832f1cf607cc74282710af20d9c1aed1490c710cbe8be8c6518e20e6c65342dba07e02bc05184171b0505fe0518079091e05e40518079207e3c9422340f1a07e39cc0a182da808b0114051832f02fe03c42478f8700ee0d742d2803707f63cc4701435d8d1a09240b1823e806f028c71c8ca51a12105401b8fb71f0d0cbe0bf80a300f2123a0bfc04502fd0b6e11a823e852f3c946cf423f885e12ec1979042840336047fb8e3882ff05e434680a31ce608d401c84191e4a380c70084a50a4a11e416d41138a6e46aa022c0f1008a102425a825b0146123a022c039008a1024078860d00c6072c0518f2508c501160788409096a096c051848f007212d40998bdb00c6183420481a508161a3481f8e73028608d48d78045255903c607880a31e4a34ea078c0f106b62e8c089823f085e04fc2e180a31bba1a3430b8643052e05fc12480772086399c1008d991ac63ca4642429781460e7c01c8ff31a3e357211fc42f01463774346860d00f244c40bfcd0921fe337a089c0f1174604fc1ad868d0c8612240898249086601dc82180791cce170c0518ddd0c2e05fc100c2e523ca03ac5418a6906ba1a04130883514b2200c0f1823e82ff028c6b181e1190903c630684090926072c257842f0146377434680f1022e05fc09c82971136227c12982652086229c4078301114505fe0e58061014601ac2068d0c81e3183420484930396018425780a31bba1a3430b86430b8603c47aa813902fe0a5c3408087113e20e4027821f0ffa225c142820081e3124c3068409039601840518ddd0d1a045c0358ccf19be023417281b124e203c2035c41900d5124e0518ddd09263d5434683ad027212540898249086601dc8218e671bba0f5454082e5053636647cd8dd4892b0a2407e81128927028c03c81131a9a3dac65c41138146377408984898072028c6ee839f022e3d1c24492911b65123e7928cf28227342c0898cde85c70b8c7698fa0891b1f04546429788120a5c37d876b09d902be0a680ae88fb028c701847d1a7512266e98ee91a5d11f601c8fbe88f7028c7b58e0288df0a8c839446b8a6e063a231cd711fee380a0b3c2e302cd0d6e051835b08d6342471d8463194a1a3c700446b81460d6c2318ca500f207846c0446386b6028c03b8d090d1a1834231807f1b01118e01c80a31fee3f6471c44519a523efc6d9432f82820cba223d0371a75054617281511ef1105e01c80a31fee3fcc6a6435b81460d6c201cf251c090d6e1d6841707aa1a3420180a3088e0d6c6ee812f1e623254277896f03e607e42e68d9f152e39cc116924c86b71a34051822f071a3cc464a835b12dd111e051843d9e62477220bc40300fe105a213cf572085105e34680390c1a028c7988d711fee3f64701440d814633cc7cd8cce8807028c798929719e50fee20a927887f32c8c59287c516410fc68ad86c509821aec2cf43e9976e3f6a1d9c05b10a90ea63e6907281eb074c07a8776874b2e5c2248b808737105494443358e2e1c34589423b94c6297c2e88a6482c30ac4762898481473d6419a8f2507660e6c1d98f2507520cd405183ad08120fa464f816119363e643028c8304760e921f4c22d081210d4306868d095a3e6465083d5193619f458243b39e4a0cd462e840d075a0d7e03c835e875f3c9464b43a991763c9419a82f9192d0e9e67b855d05a10e962068e56866b10341d6833486ff04ac909435788122f1a196c60d0d12197a18fc23107d10b4642f839723fe042441391b902b61c5491f91570b620c62166c4090d120b42154c611063d00960129302814b19f478740a391760be419680a30c1a1a341548fd9059a029420683ad18fa0cd603f835e81470aa4166832d06ae058401c80a5081a36dc051835702c202946dd840d075a34ac1af913502660cd2196c357014a218c1d942cd9d9a0aa60528357081a0eb41d290b7074e12bc431832d08120b34154825b087619f41bf8cd8865b0cb463f42cda0d20d5a154c2cd190102961ab8fcf05f2029210ed0c901d1066e3b28310814b0d5c1d683a91caa19cc33e80a5020e0474971812901d2066c10e8f9b192e385403b8f7719ea3b34706421d80fe32ca0cdc4b517b625cc117807f03360eba052c3571caa19f43398669075210341d684391f3608741af8f9b014a01fc64b40a58c1a3e6c206918d07e20aa404680a5190e028c03b803919cd02962068439050a0292154cc63216e01dc69f82a919690fc609984b517b601fc650421d875a327c2a3821c87530d5c72a86690ce610340a784390a463e6c1648e251d9a0ea470c43e98d12435a1d9cf251b4d0ec630684ad231a25ca1d7c409190e4ba464f43a9885e2bea1abcf2506ad0e9e669807718f90e96668807718f50e860d88609191608a41708ff0870b2ea4331435b83e6)) (q (ReplayFast.packedGroup 6 0x3c465b41cb801237446f681cb1a9107de6818fcb1c6d079603081fd1bed01a6034810e83c718343438b8d081206940f290ad059901a685b80a50c2e01d412d868d03c607f400a801f03ee0d442bc861700ea078c0fe8015003e07dc06c868d208201a21d7c35103fa0054257842b0c1a2e3420490430cc61e442da82e30ed61bdc1ed84e50a0e3d821a8c1fd003e0054215860d171a102431b876b0eb23154171c6d108fe0b161ed8f6083ef10ac306868d171a3d942d7824725fe09741e387911cb248fc23f8ed30bfe0b143894069895e10ac0fe84d1081218340fb8413006241dc86090b300d2148c11a81430a3a0d0433185191eae449c1db899b12a61f046ab41f7997a338c6768117228a0b9411a925d0682427468a41e39e4a036462884d103c607e44b782e283c7185c3218cf7082600c483b90b312de291c034823503c607dc7b28c4f1896471495a425b88561a342688409049241ac12d80791ebe410c1b980c382de030c94c410f814a043c1a88f2518e90d4608782f906a239dc6684351821e0be41a880791352357a1a8c2f9021e36d40048dad00ca0d448c480791b7202a46af405580623a149588054821f029417c810f075d096e346842b04b5043e85b82f9021e0f7c0188e8907c63c9421590c11c1e16bc97f878b1de50f8e7928e0c87bf0be408783511f3607e41ef8cf500f246246b980a91c290f7e68880791e6e362a1a8cf2506a1096e124825b1ebe144c821435199ea41ac70743358a2a4a62143d145190d08a623f8ed2838714541e34113823212ac781410f80120be4073cf251be9029603b81c30226043c07384d1014a420c93e80d91bba08a47cd8d0c84533e6c6a7810d1ba9070e0e180a519e5070e07380d9021e039c08984d1014a377469d810d1b85044e03f80a51aba043c8418d851f3635c2073c0e7014a043c84181131b623e6c71d41139e62039e052810f2106381408980a501ce33cc69d900f1c01039e0528d9f014a043c700811300fe14f4841868d07be08bc073857920fe18e4705856b0eda0cd2073c0a51b8606c417f811301ce185c0e181b11c0214f4092846d21461194069828707c6134c586818f04521ef41a843df814a38040898ddd050a0e7623280d3115908e6092814d083a105c5d54113814a01fc6b8810f210636146ae85851eea3602052c10f00fe044c052823901b2420c268839d07be32f46768b7724c10f7e742835b0b0a02a466c4239822603640878113014a134403f8cc3196a339c66d810b24bd029679290c9021e420c03f82391aee043c089807f01b202942688d1d1ac235f46b383fb228908e6087811309a201fc68e92e31e8e35d2089c10f2106044c11c8f3119a23e6c689439d997e3e6c6624239822633d4089810f210633e41ce82390226332c82c83df015233fc1a082351f1a336a1cec11300fe330a11cc11319ea271467b4113a192043c841807f0472288c0898d5e8473104c03f90931ae5044e7cd8d8c821f01fc004840d082a36ac0048dcf001237cc6808d7f0d0e18340898e2d021e10240da8d47021a4b2c6ee410f801234046bf8df3187630dc715843d05fe04940d8853d08c23ce41ce810f09a60f741f184a9094e16242be8e5704521ad411c881b22a510f60048d7f1c56044c7168df31bba049400484611e7249441ee83e31c620fec72b4113801237cc0a692771c5603646ee812302260d6c7184427829a2f8201bc469006e3dd220ccf251bf1105e80f84fe881b002403f8417081a1056004807f043a105220bcccd1b5643246ad44159e4a33c2206ce2f1f3637ca08acdf5022a34e2205ce3f1a190fee11a8340876b1bac38e43ada08a0aea1cdc42b0c1a2e3412e815b090616d432d8f9d0a4200741f5919f0eda059a1c8cec50cc10b6e11e82da870b0e34116868d20fe1d9c0e790790462183418f86890ece1fd41a683450f0e45821adcfd305990cde8b191a085db10bc12382ec865f456c0b0879b0fe903063068663208615d43c680c11cd50bb62b98984807b00f4049802885c732ec0e58ce085b7102414ec133066d0a5e1c88560841f1a243b38bc2840308c48b441cb836203c20bfcf2518b905e631c906120a103c6172927120bd01ae20484b504b50026004868d01461834035918d06b603c434680090c1a01ac8c6835b042a08b487092bf066609c42ca924920fe3f348ea8ee480d70024144868d014601ac078835b08123e8c85c85790b2216643ac92f51d0a33ca078c111091d01ae0518009045a18340bf806b01e20d6c20481cb1f4642e410285791d423a1414d890880d71a34306817900d60d6a078c17f01460024346860d1f3210247928d711fe603c469d417f801218340bf820106b610247d185791d0a11ea100cf99081208020bfc22d0d1a0eb4306817906b60f4420484ad1f4642e489385790b321d640bf84b5026643ec1be848b0d8211c457f417f9d0a11f20bcc22d0d1a0eb430685951f32438410a9249081201fc1e98ee50bee180a0bbc4270209011601c80a31e4a34ec7df8e02806f448426940098c1a1a34022918d06b608bc14480a302fe0024107848f049210cc7c3807702ee410c2d8803723461e540bc4037814610f401b420f8c1a1a348c68419007240fc7398143046a3c8c100842f09760e12100c03901460804798846282f3) (ReplayFast.packedGroup 6 0x3e8c1f7822d0d1a418431c860d1052004476f86f512fa09c40438ffd03b61e2c13741db8856197c1db8520836b281c527849f14a906b63468055045a18e4215817305123bb40b5916f056e00440da821307b502de3468055045a18e40ac813d06f6004437786f512fa3bdc05b4179918a22cc24c886882e7015411681c102b3084c043406987b60f02024c42b0c1a1a345c6828900aa08b40dc8049040a12ec0348f7702b202442cc863102ca077c11e86ef13a61e44103865f0e7614844b980f7076e04a4536416582b212ec2158b8d01fe47dc7ab81a123250246306868d171a08b431c817703ee05e41438fc880d3012425d8205085618343468b8d051201540a081570b3218c41be87910e7601a40ef80f90dde274c8c987e70ad501a602a842b051205040ab8063018601a40f78041010d01a602a804900d210ac306868d171a050425d828902ae0df43c88665018608b412c857902820b64139809082af08b43468173030a077a048ce851bbe339c4428d6680d31a341238165047d012603180c3085618343468b8d0512015411681b900d201fc0ab86ef03ee01240078023012249ac0ed8fdb0af216641c98fc504e2004c11a81ad03423bd40f281e3173219f43a790b31ac9078e7428e1d138a38520d6c055085601a40ab81f7051218343468b8d00920244935822d001e008c7ed839304e208d403181b903b616647e28013047a48742bc86ef01860a7c77a81ad028603e40f1873b0cb60c3c5548af30cfa0dfa187c9350252298214fc055045a0a240348157085607dc024800f004618343468b8d012249ac0ed8063037216647e280131fb60e4c377819902023d5c3f38560840f2d3c5818b4d040e1ed45aa41f7845a1a3415181c122de073c31c40498dde018c215860d0d1a2e340dc81790b3248740f78fc500920a7c0c881a124e61b1c0fb429f88560124306868d171a0df407f86c7033207de7c78ae482f308b40b9819102f1055e034842b0c1a1a345c6828900aa06e40ef81770b323f140ab81f6845308447fd81a883ef0154215828900d205dc0dc860d0d1a2e342cc8fc50af2077c114807f045a06440d0819f020a47d414f81e583ee07947428e0c853f0f6c580429395d62c541878af882ef077c306868d171a08b431c906100220a1c0abc24702ae05da143d26b107a05520efc60d0d1a2e34116800f0046024404a81d703be43dc108926b247e0a7a114c06900aa018c061842b0c1a1a345c68289045a06e40b985790b323f14009837d21f6040c07f8f5705e6050c98286650d7e08d41c981e303f30c4c13941f78a66149c7428e1483cb14fc7ba8e1c83c742946758f7519cd01a6215860d0d1a2e3414480550372050403486ef030a166490e8fc505260df415386c708da158c5724185845a18e40b9916f04223f220b9c1850c7101a60a080c3085618343468b8d0512015411681b9010e00ac10990db03ae070400880230b323f1407f92e122ae05cc236806883831a3412381c083970f6c0da40b788da158c54f8aa7093e2842034c0b700d10706821836704e106d6215860d0d1a2e340ce824705f506768ab815d9ff63d82061c68d085601dc03c82491ebe410c1b9815d0186066e346842b0492410c7af80770669057602a868d085609248218f5f06e6090411680790c1a2e34144816302be084413883950e36159c83982d90282043c53881139c960672087c2d902822aa207ec73905ed02967ab836905ed01ae0ae87950a3501a62b1906280ab01a402a80091b5601ac2688d29014a31e430b86950d1a096c06c8ccf1bba03f46cc8031022e47940da845080d701a402a8d9f00d2015491e406980aa01a400492a080d301ac0348055014a3d9411a8f25192a370c3668cf281fb3d941448253039503c67e28fe880d741ac034c06901b20a24034868d00d601546ee84d11e4a029464a8d3b19e6370c08b81b11f5e3d1c11a83af1c0501ae07880699e4a01540528c9500aa3c9470280691c0a07e44b78cf280d3015403482491ebe050c0fc81131c0101a6346842b0492410c7af8373028601e403581f91d12000c0e0857900d101ae1248f5f02c634ea034c68d00d208bc1ae40699bba469c7208d7080ab0294004861700ea043c034819b18ee015407e8e77199901560048069033636740048069014a066c63b810f179a0154666806100d601e40fe8d2701d23cd46d741b5846a0eba0cdc10f033601a40da41cb8b5e10ac97f86870c1a26140f18015078e2e3420484ad1f424bc43ac822920e506d67b2823509a203647928d9b1a4a45146cb419b821e01a40cd80a518ea029430b807504b631642688c5f01b231cc08b868d1d0a15e47a3835118f9066e034810f0336029430b807504b61a342688ccb1a4a42cc85f8235075e368a0cdc0a50c2e01d412d868d179a0154742835b0af233641a8843719a501a6034819b001202947928c92833701a408780a5036a3d9411a84d101b23c940cd41b5821e01a430b8075014a1a3406c8f25036a42dc64c41b589a20ebc11a819b99060a1c63140f1814a096a034d0b70012043c03480f11e4a185c03a80fd0396183420481b501b237046ed8cf11a72043420980e9033642746ff41cb9cee340a078d0b71e4a01a408784090012183406c81e503ee06d40e581f91d1225bc0018cdd19d2))) (q (q (ReplayFast.packedGroup 6 0x4c629b85291b0103c60f7834c805301540098231004e2edc2b080288093152c2a085331b1500a602a81b9085618343468b8d0512009c7d1859901e24b8c02a80271f4615e40098231176e03ec014868d026201241254229885618343468b8d051201540e58229021d04c602a8289085618343468b8d004e3e8c00982c321ee00a44bc8fe903721664078813b08aa1164393402980aa009c7d18599002608c45db8716804f0154009823108561834014875b0c6218b43b380270666465c3488010804f004c01487670ac2004c01487670a5e009a024c049156a1f1454540498f8e1232013c055002608c401487670c5a1db43188193004e03ec58989350ba22c42013c42b00aa004c11880290ece04c483983710c5a1db430681b9009226144fe863103260fac013833f0202319c125caa7154a1f0c5444027a43e0bfc842802700d107de3e185d11685009e72d83f916da2dac59d802716cd064e4208eeb002104c630680290c5a10ac3329305171a004c318875b0eda01540dc917f048e0a247fd81f7057500a63468028817f0dac125402987d60fbc02a8013046210ac3068b8d0c7204c413c828b038e075419a831d06c23fec014819308562e341b08ffb071e465c3638069017e121a0c9c60d171a4c1439d819305750d6e3c3878d21ee3fec014809308b60eb219ac055002608c431c813103aa071c0e7828b04f210ac3068b8d07de0cd490f434b96762dbc5958f6709f504c602a8013046218e4215860d171a0fbc144813106b6072c114926b03be024c09d90f706960d3439a869086b701540988211002608c431c81c503a20a24215860d171a0fbc19b8665066b0f6c19a4337871a0d141b6873506410cd62158247247e3fec06283c086430e3419b413187b601540098231033a10ac0e082890c7216643068b8d037204c40878563070e0e3c025852f062609cc6908a92862704ec19091f68263015411886390af20e348d083450262068417e87350fd614bc747829301f5043e087921e86032bdc574830115e109be1378aa912e50c3e215804102ee00ac02f8f61038a031405941818fde06043f341e3885601040bb8063151e03c2063c481018d03ee0f180fa833b003c26640f180c603c2025c04b03390c2e3f587ef0f1a3cb211fc23f166e2ca41858b2c860b3d5c1b482f480e318342b18f230f1601c40ed42fb9c9a0be4721429397320a4c5ce87c316910a4e3de87bb0f6a2d1a11fca9b15020c2453d41f98a1629dc53e830514f1079625c91be830b10ac32781c282ef1c2c8c7410387023ef43f340f98fde1e1c7de40b79a963772048c42b00921e540ed404986e60dbc3324013816e0154081807f009210ac306868d171a0a2411681b90dde03e409f8063012215e42cc81cf13a63f140d08271002620243f780fb16a2196c0b2c3db01dd0246116868d20c2024207cc0491bba04a405b86ef00aa040c03f868d01f215e40e78313101103ee71e8f751c1503e637782811bba08b431c81850e7a45bc5d182110186353c8978dd4816f040c0248ddd085618343468b8d0512015411681b9016e091c1c1904306e63d5c183813f03be05dc2cc91f6816f0154081822d009210ac306868d171a0a240dc81e50af2166405b813f00c6077c7e28fe90026059409f8ddd033e06440d091f7052647d47428e011c0614a470540b780aa3774144822d085603e407d883d016e08fa07dc22d0d1a467c0fc80fb174508fe116883d061e0e5c18341f9845a1a348cf826f05ea03ee0ef80fe81f337740cb8307107a0bd407c80fb03f1079602a810300fe08b40248ddd085618343468b8d051218e48308091210a004441e813f24d60c1c1cb8255208608fc83941038282040a0abce851c0235c45d58e028207072c0ab810283971a34215824702e60bec7af415785b2012414081570af23a14700839d1ae1055e02a81cb042601dc3778289045a1a34215863902ae030c8b78eed03ca102a0e5c055045a1a340e586390b32073c4e9819a839745bc76f8211033709c4087c249010d040e0248ddd066a15e4081819b021e072c1cc435180b60c0a139cfc501fd072e02a822d0d1a10ac12c846d1e463a148218e010f9e131a087c0550426377419a8579045a1a34215839505ae0c3c12c8f231d0a043c705419b80aa040c109822d0056075c01180491bba0b64215860d0d1a0c1c05282f5097e09ca081c0491bba0a2402a822d0d1a10ac04382490482066c7af90431eae0c1c0e582a7072a05bc7a481df02050cd61448055045a1a34215863902ae004475080b784d60c1a024c049027e02da189c3db14b502de0248ba300aa02dc03f822d07b629b2187c63100f63b540e9829f803e075a137ca7514ce29a211fc48300d108ee54b8a870f862a620fbc6d1090201a20acca2717362e5c3d68b448187030c11d413d954e1ea455540c38186175c55640c3956a174c55740b78092030c1448055045a1a340dc842b0c1a0dec09e817305ea02dc2cc815903ee00ac020821308da08fc7ed81d71dda1bbc90e89d31ffa09c40d6816703de0fac04b91bd03b508fe215860d171a008c00f816707d618c48df91c283ef030c043415980aa01241168158835b21a446288c11126225c45385d702fa2b820acc13d06f63bdc2b18a70816f030c0248055016e06b40ac81e580aa) (ReplayFast.packedGroup 6 0x10ac0098027005601040bb8023015601a402f8213046218340088fc91dbe0c74236917303ca40547c1405f80aa0c7c2b5802b046246a4215804102ee06e404e879500be02bc368847f223102be118828d0eda0d141b583f4813b015418f856b013a085c01582312352082c215804102ee06e415d848304ba02bc3b6875b0da212dc07b40afa2e63cec31c409d80aa08c41008055005646a43469061016101a6013809d002601a402a823108560702034c02700d20276109805480d301540098231004e008c105842b008205dc01591a904020aec03480bb1eb901a602a80270046004c0158231235211b4105842b008205dc10082bb00d20c7c055856710aa008c02a80130462009c01591a9085606e4240868d017901a602a80130462008c18f802880bf18343ad82ef03c9008e2158027008205dc02a802b002608c40dc859900462edc0f180ab00be3a3c2b5821300d1017e02a80270426017a024c113009204c45678d828127024c67b8d75028a34fa049c0af1986051c65a405f80aa004c1188023176e009c015852f0b32017c92b80ab0ace06e40f1804f03761a3416190b9232e0ce42368d2114ba2a9436c8aab154e1ea4147405f80aa009c1098055002608c40118bb70156009c2158e8f038201540dc85990056078c02f8231248210ac02081770c1a02443ad8627229243dc98282bb09020f04049804100ee05b402d80c6812342e402a405f808200ac118842b05464474145801f05be017c7f4875b098211647ae406984621834920806b1d4a007c0eb846d00d2189c04b90f725c6079419388b680d318f419f92e3116d017e11881d7068a007c17e87391fd1008e02a8599004e0104015801307de0fac31486311df6008c04e805f0ad601a438e8071871e0602034c023004e027402a801307de0fac31486310056010477d805f0ad61e2c118860d054e0a8c145838b03020b7418781db00e201a202fc599046206e4306820f1d1e036c0d5805f039e268202fc42b008205dc01581a1034e06641a6834900be076c0f78eb10122141c04983ac81b7085c145838901b60b7a04ec60d085618a400980270046015403f809d01e20d8401580411df60fac0bb82590cc6410c2db8791057643dc07bc48301261172078c0550056010477d862907d608c4058c42b008205dc02a821304e2072c91f848323b2097204ec0550026009c011807f0c62166411881b905160e1c1a6834508da256c09d919321ba3ac2011c013013a008c14b8562804701540098027016202741c7852f00ee02ac2cc871d0056010477d83eb07de10ac0bb81b908da03c41a3826701be008c05d831301fe348455040f180aa009c058846d013a084c2cc871d0c1a10ac314802b0082017c12c92010cc502c604e83870025027602a80270056010477d86310c520fac1f78599085605dc04e871d016215843f3835b0f0e1e342368023036e43dc80282ba816301540098027008218c41f78231015602c40e781a9068a0d3407b813a816302ac02a8013004e027431485990e3a00ac0208efb07de10ac0bb823104e248fc05880bb06a202d2058c041085605dc01580411df618c41f7846d0162071c0628854816308c40ce8345069a256c09d80c705e243da055c07f004d0276013807f0ac6004c02a8629004e01fc03b92e1042e08c4138863105160af415282a70056010477d85990af210ac0bb82ff0376185c32180b10f421fac185865b078e466c078809d01563bdc0ab849d1492289437084c503fd02ae5a28ac316662b5c5228b9506aa02ac0be8275147d027604e8ef70d06055c41b883f103220940ca815d1cc20a640c38a1682bb127451440f18af23a1470786451c2d027607885cd158a286404e8ad481e3290c5c7809d166102c600980550c52009c118863105160d1488e821705fe10ac306861713fa197c058830300b63a3c16f40b1808206ec1db8ffd1d2614bc1a580b10e462dba05ec60d171a18e43b6928e812f10ac23f84b70a323a9428b8015030901ae25b83ba80d3453c0b5402990823a540084027804e004c02a81b9085618343468289171a00a41618fa321ee166423f8167002a01a2014c055004e0a24014842b0c1a1a345c68013046206e4035831f0c7245fc3b6875b0da211fc2b5832307b60572035c3ef004e00a4009863100d6025c1c7856a812f10ac346828900aa08c40878229039e0d340ef813a80d70a2402a868d046210ac035904324c6073c19b406b871a10ac306868d171a08c412381a1034e0d341cd828b247d00a60098027085618343468b8d051201540dc802905863e8c87b859908fe059c00a82c4805301540098027051200a40e5842b0c1a1a345c68231037201ac31c917f0eda1d6c7fd82e280d701540098027051200a4215860d0d1a2e3403583870512096404392351ebd01ae02a82890052072c1f583ef085618343468b8d021e08a40e881c524d602f4062851880530fac215860d0d1a2e3411881b9005218e48bf876d0eb61b4423f90450a3201ac7b44029885618343468b8d046206e42cc86310052110c5e082f1047900a61c683eb08562e34014838d08561e543c882fd0da20d2423f81910a3100a61f583ef0856464c28b865f0322025c1de80f0804f00a402a80130462009c5db842b0c1a1a3416191971435044e08983ab1b11)) (q (ReplayFast.packedGroup 6 0x6dc7ed4025812e015401380970012003402a868d045a00941098f43002215d44208a5708310096012842f0c1a1a345c68055045a185c004800d007a02c403c82491f0e066c0f485730422046a058c00d001202c46ff8f311c6902c60068055012e1a3411683d5001210640578617007a007475f884d1db21ae43658473004a10bc3068b8d04120bb493590610162021c0d0823b21f6319a058c211085e021c0ad85191d4e02c493a87c70f822cfa058cb6b03ee2db2057c01110822b2a012c09700aa009c006802500aa084c1ea80970d1a185c004803d003a3afc20c85610a5e2dac5b685d116cd009604b86170012003401e801d00aa1834346822d1f4609c47d480111f9220a41f78247108241cc055865f033600ac01240978c2e0024006803d003a015430685910b32189c318809702ce02bc75f80cf04260f544cd841916ae265a057c6170012003401e801d0c66189c138824307a2031a055c00d001209c403f824307aa02f204bc6170012003401e801d0c4e01543198097042609c412183d10c4e084c0634097801a025c0578097001a185c004803d003a189c319819a812f01540068617001200f400e863300f2025c0e780ab01b615843ac84e109aa02c415a837d01c634cc6288ee919d1036e02a8097001a084430b8009007a007475f83d501620acc24592ec81630034067862720e60272055c00d012e033c30b8009007a007475f841907aa189c06c85610a5e2db45b485cb16d5027612b8660812f002400683d50c2e00f400e86270c66036a01ec0751871007600680550c1a0074217809d00aa00f485c40819a6604646f5403d80aa02c402a83ef003a003404b87950e0e02ac3c890f7007a020431486350b2200ac217860d04b2198c2ba845303ae09ec1e88ffc8157015485c8055016203c4006801d085e020431480970f2a1c1c2bc84090e3e002403c82491f0e15ac76282a50086058c09d80ab1a422aa2078c055001a007421780810c5203c404b87910e0e10241f583d90e3e002420c8087071a067c1be8ba314b503c6306822d04aa08247e8863881030074217800d00aa1834040809d8d121e2c3fa809c81031a3402a809d001a0f44346808081b709c412180c79d1e02f600d8418817703a46bf40b3801a01e47c380cf0335020600e842f0c1a020400680cf0c7d020602a808101631a3404ec22d0c7102063468055045a3a3c0068009083209c4121801a80e337ac7988dda803b0154116801c80930ac41b38363072100f60158217038a00f4059401d80aa0074344860d20f20034024802b042601c4040839504b2198c2ba8fda81030154006801d0d1218e4857809700e23d5c024807f042615e4256800904e2196c00980b90dde0b640a08a61013901c602a801d0d12012403f82130c7200348578097095a0024913865b00e21f446f283d117063bdc040404980aa0074344860d20f22e3431c800d215e025c3c38161233e12b402480b10176066c1ca808704923e1c0218ec5056e05bc0a0837c8177003405740b18d1218e402a800d071e043c057c0cf1f0e021a024c055001a00743448639215e025c0578f57001210641cb83d50af20124009913b004502be004800d0c1a015400e8689215e10641cb83d520f218e404b8161070a0cdc90f82432276006a055ce351eea37fa04ece331eea37e204bc60d07ce18a43fa40919d0a302a034c1a1145901261a280b900250076006805500121834346822d217241e431c84090af216442cc87f513fa0244015821300fe159c024801d00d2096433185750b7a114c0eb82b707a22df47fe406985263a146ff401d9082495c00e806881230154116868d20f2003430686390fea05843cd86c7217210241ea85611d1e2904297848516b22db42488b6080d30d14009402381722cd40e78acd04e207b400d401d9082495c05c40139d0a376a006c055001a004c144842b0b5e4bfc39486870c1a26145c685950372007412e878b03b217fc7e686e9201a4acc368401d8d0e10ac30685af130a4bfc5c685951eca06e483983a924b21f3c8ea80f904320764240930e8027003481a8054801b008c5eb8013001a07f4011805500d21d9487c87710856134475087590ed6007403084af008205dc20481b90c1a1b4423f901509c6136c04b851901223bb419e916f12f225cc1168306812301fc011406980261024048405f833e4bca00fd13f09c900362158023008205dc02a802b0026134420481b90c1a1a3411680d900ee084c93d807f217200340b98305095a05b47a890730ad2449c00f847507623f6c015801f03ae0b4c09c8f07035a045c68e40238856004c01181fd002a05dc204805503723e8c85c82890b321d64171400d881210ac306868d045a03647d18b8d06c212b42cc839904220032011c0230026096c043402380460154009802788123e8a011c055004e08b400984ad004500360dc82a1059e12cc94a800d053d008e011805500261024215860d0d1a0e0c1c990b905123fec3ac907307b643dc9828f6109020aea011c055045a01542cc80130372008c15a82ab09664a541ed890e8047015400984d10046009c1ed84ad1d1e10240dc842b0c1a1a3485c8289060a1d647a8907321ee00547b0848124d6265c4a9899b12ce23bc46885d71aad009e215860d0ccd008e06c801380aa) (ReplayFast.packedGroup 6 0x2e12038c0110dea4152011c07100fe00240118935010e43ac83b8d18810f19cc72989c51c9d008e6eb8e450046343a038c013010e01c4116826b191d01c6009808704ee0e348ef80091dc23b5439680710356065c0cf8101016e2ae404bc13d0f821ebc55e4071a3be15841c68197033e0404014807117462a92048c271211e295a043c01300123b84116805f009101c629f8e490875017e75f926713e90126297856102b100a633e86751e4a3882009d03500260124204822d233e017a011cfab1959004e024840900260024116807f0c7245b431e859900e20f5401489730e2e021c0118934810f184417b91c701030ad416d40298052081a038c049081208b431e8639001245b48cf907900fe004c014820712e60f6c0388271004224d2038cf1f007e0efc5c580b9143e04cc8e3406984ae0082024c009009201a411686390b32441492b826b00fe0f5407784190146100a034c07f045a41e403483db25d501a631c90790012004c024871f225a0e4c1c18ffb07b60f0c1e0910904663b040ea83830c7216642c881970356067c1398ba305ea09ba02ac0fd05ea018c0d24049845a18e42cc801300120124775803f00aa081c7d980b92322158414940558c7215e407d404980fe18e42cc8591001209c48a8908f00920a8c38c820702ca24d2024c0090c7209c48a885990af201a40244013802608c400480550812416c09b8b1b22da23dc1c682310c720f440049105069a081c0e780ef1ca2390c7668d1480ab004c1188639001244142cc8579071a01fc1ea80550f3a01c4775804880e31e741c68071040e03bc49a4071871a487c034d1f30e31004e118907900264bac0bb804107b5004e11886390b32004c82d813716363f8c22b8231026e416c2008b1b0c7241e4004807f23420f6c0ea8a09160d004e0348611046218e42cc8fe30802164483c8009071a01540098321243e0754145908f049a3fec1e3845b103d01a6118863d07de18e42cc859120f200241c6807f00aa1e74009921f0e2e0f6c847820701de0bea02ac38d0c7215e4151871900aa09c489e83370091015615182b3071a3ae4024c20701f5004e0e282111cba49ac0e880c5261d0026009800902220152021d1c7060900f61f98c4c8043170c01040299d1e00a2013c70b013500768fc8012801b15c42af40098012015400990351dbe4afa004c055002600744118055002600240068687003a40d4013876700fe4a8410d8141031a3c9408a40278012003400e80550026165410d822d0d0e09c403f9035004a15ac8ea92a101d2151c0ac8e35110a341a012cfcd11b20864008401d80aa004c2ca86870c2e0024006803d0c1a08b47cc9035257e085492490610812066c1388c910382090c1e98b731f9a0b543b382bb107a055400e815b0ec5007607380251e4a0072012c12f010100766e08cf11a72376c0a88df6803749bc54a401380aa08b430b8009001a00f400e80250ebe1d9c34480130f9e0e5400d8fa92086095482a401b8026009430b8009001a00f400e87cf0d12025c318805500f60e5411682590cc215d41f4401380aa08b430b8009001a00f400e80250ea61d9c3b286890c1a004c7d18fa907de02945c6801b147201dc03c82491f0e066c0f48211008603040af806880370094344860d00aa08b40098fa90c2e0024006803d003a1d9c01383410f16197c2ba8f4307aa106412b801a804f00943448055045a004c7d486170012003401e801d0ece1d9439e802704263d0c2ba832d0bee295c0248dec804f0094344860d00aa08b40098fa9171a185c004800d007a00743b38753014a3e8c1f790610eca0f5420c801b004e21342ba8257010e19943c683a924d60a1c03480b5018a28b2034c1cd027e0c1c03840278c2e0024006803d003a009434487c904ae410a00dc0110dde2b2a009c055045a0094344800d0c1a05c400980770165004e02a86170012003401e801d0af208b401287670eca1a2439e8027042609c41238243107a004c02483d100361bbc18040499c5e38dc71984a50a4e04bc267402780aa185c004800d007a007403d8579045a00943b3868907aa009c0e281cf019e47c441e8049013a0fdc048801324d60c1c05a80c500d2021a04ec00d004a1a2401380cf0c1a18fa024c0250d12003401380cf0c2e002401e801d0f920272013c009001a01541ea8579045a185c01e801d004a1d9c34482710336091c00980ab107a44ec1804025804a185c004800d007a007402a802708660184306868d045a01e412483610d8619941359073002218342c885990c4e18c40b34027804e10bc01286170012003401e801d00aa1834346822d06c20124015821300fe096436186630aea075a024c68d004e185c004800d007a0074012827700aa0f5420c804904d62b2a024c60d0b22166431881671336265c76e85cb11de033c4c94027804a185c004800d007a007402a860d0d1a08b4013821300fe01247d4801106c21b0a024c055042600ac116868d004a185c004800d007a007402490730d86075c2ba82590cc1009e02a822d0d1a009430b8009001a00f400e860d07aa10640138fa9015e0d8412a9202804f1a3401286170012003401e801d009241cc0138097819e09543304027801a1a3430b8009007a0074012805500f610641ea822d04ee021c00d838d0726)))) (q (q (q (ReplayFast.packedGroup 6 0xa14673408f828a47a2040c04b043901a608e8aec80c31194093404b80fe004201bc4bb034900c63c592c10cc20ff41db8d68804f2ed40f34023895e10bc15c854f0212209c34b878b090611fc0b58f2b06ca1faa00fc4330492011c0578f5e80233c94008801f0146324a00fc01105f2325c21a801f00123274013824900f23d7c6378031193619e464180230c12326c33c814317722ef40b18c63021610ec1ee80ed1d5a186c92e887b0152023c2bd857f05ce1d32018c2491ebe01e46378047085602bc4d48c98804f004417c8c97003e31740138c9b086a002490a8c9c804f004462e8413086a0a2417c8c97003e4a2c21a8009193a320c30485af0d263174209842b177e395c11a8f050cc60ff4309802719323ba41a98c63194204cc2ae8317049e025414e4027886a002464e86930aa20b449038ca0804710fc64c401f993e007c8348c9a803f327c00f8023193a009c63a8079206a31bc3b284411941009e00f807918de047494392a91ebd008e64f801f086a015c03c8c6e803f104462e92a51905004600f8011004e092403c8022804f007c0088249086a002403c80311af246dc01340318022007c03c8031006e151c03c80370492020201bd0b71ae900c6008801f04923d7c0a18079008e028c0348433086a0a240b48163015e0f6c867804b08fe054c0188547145d00c668e8d770cf2053c6b08d590c12186c9148f888047008c07440278a8e02ca011c54701ae3d148658be0803f028c21a80110012009c011801f016e33c2011ccfb1fd635e200fc02705f200440118031003e330c78c8cf8803f104c738801e806316bc0188cc319b6151c21c8f45213e000c8f380aa806300c420984390a5a00da018d23320ee19ec6be80a12165009e17c8011004610d400482891cee33ec0138cf901361cf4738840f19ee427c1888cfe804f10d40048cfb0d26427c85b83a719fd008e67a8031012e371420984350012384490384391c2a14b40588e0c803f104c9199077087219ec2968f631b2a41746c840138d2e487a008c2f9086a0a2400980c7018a00440518dfd08220d7a008c01f086a028c03c8d7b085a01a41ed8023019a433c8848e250022036a00fc07913d2104404e4011881210b40238061095e11fc15481a50c1e19547f18e5d1ebe1dac0b18509017a007c0de80f3004e04e4887802d045e0042062c0a300f203146fe89e901d103160638079018a35ec06780dba1e64122067c0a300d2008c7128dcd0d3e12bc06d80cf1b263d7c6f38235048a094c8a281c918da0cc46a240238a8e038c067802281c73d7c6e682352449033e06b85470286058c8f48d44818b031c03c80cf082203144f48af51ae9031620880a300d2036c6c99049018a359a06dc42d008e01840f8847f239e433a062cd61081210b403084af034a181420884390a8a03147c69199046a460468e40cf80f2104446e90491af1031e709841100f241246b9401380264a72062cd7d018a356204bcf451ae5004e0638097086a0a2417c8013018f39dc67e4013818e033c34f84351cee036c665822d2486085495f90350b2a339c140873d0eca3f2466d912f00262f1465a40db8d3e1024208909d19fe1d942ae83251ff204dc65a8cdb2332339a067c0cf11ba33ea067c8dd21ea372a063ccf51c263eac6e240c58eca40d2060c0d1074502f6257847f0a1207ac3b584e481731aa42a78e9704c502067af8143010102de7f580e880e31c2c03840b58956182c1f083e480ab0bdc39b80548167035c7a290cb031502c63048e57046a400c34b833a815f1a4c2d781c30cc102ae209840f19fe0c6467b40a5829e35da050c235063102768338d76812f41a404b8dc8813733ec33c8f0d1ce1025e7d5906919f1024614281290141021e7a99112809301240bd408181ae2f82038c709078901a61068c0a80bf086c95c404d855e0ab402681dc80931fbc1b387e4808b117c819403f858e047a01bcd7519ee48cc64c4029824a00da012c7310f2e1ccc0d24023a1e610e2010c0f50349004e009800900424afc0118edf045a16543b882150b2e026a011c013004208b410a92bf00123b7c13890f122de004c11680210b2a4afc76f8029042a3f24648859720c21d6c940920d00461e6401285ff16e616b41db845d0da1008e05180228053008411685950012004c77080250091008e022848e804308b400980230ee200a40108071045a102431d860f0ed6064c3b8800900fe24d404d8e5d01390086009807b004600a43b88009004209dc03f893507b609ac1c9822d01de16747ed40218026008c0408771005208b4004807f00be24d4010803f07b60c044b94021845a01fc004827107b60082014c01300461dc41168069005201c6135839300e100a6009806904ee008c3b587710eb20024770807f005209ac20183db1bba164400480870dae06ac0cf8671012e12cc1be81171aa100a613b800900520f6c043cb81170a06ac3d58b6a80d3004c0118409045a0024770807f00be01a431d860f010e024472e8403013b0f6c42640918122100a043c07f0012021a04dc27121e24152034c009045a017c03f87711dc2020404d8ddd00d209c401f830709c2156a034c00900be0f6c0348402810f00a404340818ee21d6475080811079026e004822d00fe00a402f8ee1010f0f6c59e8b810f5a) (ReplayFast.packedGroup 6 0x24204cc0ef1155024627584e90d661154238408f8d4a282a036c07100da023c02ccf2500b1023e036808300e23c9404e406d80261834004840700c610940d284a300da14f4851406d80261834004840700c610940d284b5094603cc030806d1fd632ba036c0130a62053420e80f100da140411a877f01f1021e8148fff192d019e00980618106002201cc0c9030e00c201bc0371fe637da01bc065012640fc69c4031942a2afc0c18a528047101414a892b0199004e79280130106008c7f58c9c80473c9401c8013006e0184043810b0d32008c0338feb19063fcc649827f1e8e043481d8c99190e08d4505854d045600c41e48ca11936152433b8b1080cf023c043402380c2004c01b80870216019404784051fd6486c7f98c931e8e019c64c80e519360ca41108c83004602b433b8ca0811f05147f58099192d019e1e48699028a042c2d78f21005e3d1c03382351e0a19847f581a31931021e7f58c6280d33fac6344061802601c47f58083193d00de01b80398106004a01bc0630026037401b81bb00c23fac034921b177e034c08e803909761a6464b84050a9a282c08983d71936021c2a48ca102121e2c018847f04b23cac3f5408781fa062c33b8143104e328201bc01300c2021c03186991fd601a463a8c97097615342028a0b006e044c641860519360f5c8ce9057046a19dc0188ca0810f0374261846d01a6049429e84652146048450e8a0f09460452030c07100b33fac64f403fa12e021a009cf250025006e9518104802702d4800828900e2006c0dd809d0426034c08e803900ea02c4304803f012a0514075827f011e062400882250a920dd411a8013015500fe08e8aed015e034c1098071013a0164059903f1ce6050c11a8827007e02ac3498549031e0dd41bb921f018d016603180750c12047406982130142420c01f814303160624291854906ea02ac34b81090f1611fc3f5873d0eaa3cac3b0861f0da20fb42bc91c0807f01d430488270156226405692050af248c40634039824a14f40698465115a063c0c5809b2072134c15f827d02963b0a00dc071013a013c069811d15da02bc00d8095028a0234047809903120244291854901620dd406380ab0d2e1da47b9401b823a2bb4057804f01a6400425d8061016200e407280a90b0600fc0638135142629cc02c805b04d2006a01cc071013a420c059839f007240fc0a183a100e9018608e8aed015e12ec06984c30a7a11940308121031e062c81c84d3014e02240028075057e050c0a5837901fe09b480441158112130c29e814103160cac7be40e7879e1a7201bc423006d01c679280e700e247ec641406980d23262038cfeb00e1039e04180e68227108c1e48f131925044679280a4821f119c69e4103897a12fc87b90608203037407ec0fd1466112452240fd8cd2112c8f540e7a3f6039a07dc11710f500f61fe803c81bf037c0e040f981be410a070c0e120e903de73f800881eb0ba400440f381c20812078c68b001103be03192e281d310c408d40819e4a02c2038c071010239dc042841f254a31aa040c0711cee107c952808080e3020c03f841f254a01c2073cf2500e9038e79280bc81c3101c00440df884a002206dcc61190d012611686a50ab21d949498de90b3218440248e9d0e3a0b5c93340cf9116009452540cd8a9a4c42020c0410a310046008829a818f00446ee40c58022361a05ec011192902e60088c0c816f004460840b58022381a059c0111be502c60088e00815f004470140ab8022382a054c0111c0902960088d708147004467940a18022304a04ec0111c11025e0088caa812b004469d408780223542040c011190901d60088dc280e300446b1405f8022328a027c0111b3d012e0088d08808329bc28b40119e4a0104040843500be0024008807719f9010600880771e4a0204020804b138a33d2025cf250022025c02f88230082020466d8ccb0c1606c40258cc3083632d47c68f6f05c2047404084b50a6a332c5e78bd3012e170c008804f01a627940c78143029204049808135012a06fa020cf250822020467b804b1986028c678807119ea010467f86752229010604b805f0d3e00441e6804108520f0c2d985ad078211fc241808119b62f54208861700ea021c74b878f02061c442ed8fe30da241fc3a984b919ce1cec05a82f3196901c600880970102028c67883cd00822f5402f861700ea01c42208cfe812f004403b8435012e020402f80091e4a33f204bc011010241a46b64081a1923c9404040878022087c1e6804100be185c03a84290a1a0f0c241847f0b5a3a5c15d87150c061d0408140818096104c21a805f001235ec9528d6080bf3c94008805f009635e402790c9059101c621483c31d5e0f0202fcf25002201dc008807100be012c66185471e3233e484190ef19f901c602f80a301c2004202fcf25013a020400880a517ae004403f90830142151c015805f019201c40438607084e386a043c4271b8d01c6008807f210602842a38041079a01c4015805f085214341e1847f090616cc2d680df012e43bc6f392071c52021c04d8e12814b432402592151aed0276792809c810f3a5c354854f010e02e204ed0c90102004404e9083009602866b086071af5027602580a51ab100fe069803e813711940964097842601dc1c3917f0bb243c490f40959996)) (q (ReplayFast.packedGroup 6 0x25e0068cca812300346644087801a330a040c00d19cd01fe0068cfe80f7003467e4071801a3302036c00d19ed01ae0068cf080d300346724067801a33e2032c00d197d01860068cd880bf003468b405d801a33d202dc00d179d01662a491b0809b451480b80fa8097148c886404380ee00de0068036807f00340048030807b1b2c35c8591230d00e606890271b7d00de79280a2806300c40258f31014500c60408079007200dc7da8030807301dc01c80d3024a14f403c80dd0316050c908846d08ca287201cc0791e62029201bc077012e48b402f4031818a48b405d402d801202d2014c12324d9009e1168102802b3e5c804400d802a021400640159cee038c03f800d802a00347928e7718dd008634c8a0a803b018c25a81a4802b020c006811080270f2c8848090801b01c40068059001a01b40418071007e0272006c06d002a348409d80130012101c078860d00ca0084011800d00c2037400e802711b2457437482a11dda00a404f8a0700722932014c425089222ac10191cd02cd009e0048425080e03c430680e1046e18da00ec013002a01b409d8d2108da0084006806101ba0024212840701e2183400e802701ea215401485dd01ee0994129809f01f214540da40298cbe198c288851504b221b40d240278c1a00242038f99005a109407880650052112407b88ab0de2163c0d281670a063e2c51d401d802600343068009080e03c431b859501c20054036813b1a4200840118425005208bc554804304ca3f740fc8972801b004c0108023002a11b40048425080e03c4306801d00ce037400680f510aa0f5c1db83b90cbe198c28a825910da009a006c00d002601b40108023002a348409d8009084a101c078860d089222ac01481d3040603dc07c865f0de23b5412c85712416059a006c01300da0084011801d002a348409d8009080e03c430680e10c6e003406e846d00121094078860d005203d442a825307ae0edc33140298012101c078860d0892094c455820301f100362368009084a101c078860d001a03d4746805b0fea215428888b70349003621284491156069410185030cbe2784006402380121094078860d0682431c2a9878b0cbe008c2f283148047002486385530f16008c3af84250c1a03c432f8341171a020c1eb825704a616d41db80f70b3e35a403d80cb00d5008e00484250c1a03c432f84070c6e1fac3f285dd05ae0ed2010c01508da004c0048425080e183403680290aca03d4018802301ce037404380f704ca08bc78380208047004c00a856501ea0194036816d1a4204ec0048425080e03c4306801d006e3a3402d805d004606d40618ada806f0194036816d1a4204ec06e8069036900c600980150052159407a8009084a101c078860d0c6e00c407380868063004c078801500521594032806d02da11b4690813b003a2aa407880e1045e0132014c013005203dc03380dd006e00f4032806d02da00542368d21027603c4132825301f21f342fb809f036900a603380dd006e00c4032806d02da00542368d210276004c0788633010e03d429187d9036a05140a680930052354a01bc031007a00540098009084a101c078860d00da038431b85790b2a3f740338099008600da043c0dd00ca01b40b6801508da348409d801300121094078860d0bde177404d81b50cc60f740a2814d046a397c634403780da348409d8265006e07e40438c5081370194036816d08da17bc0da8145029a024c79c8d528133094c7b24031807a0194036816d002a11b4690813b0026002421284070c1a026439e8031013606944578893028a024c624810e81371d4c004842501e2183436284c108b2278484a87cd0bee026a018c06500da05b4690813b01ba01a40da8a07149e1f648ae849d006101a60a2814d00d1026601e87a100ca01b40b6801508da348409d804d002502464f08233220d01363068009080e03c431b84250c2e0d0c7ee83f10086069445188c9115e224c44f86df028a052c18482ea807b004c00484070c1a0c3201bc06d04723a1401b40238fea0584839401580ce03740098009084a03c4306806d00ca005425781fd0a9a463409c8091052a008c28c8eed05964b8c0bc40158026183400480f100da019c06c813901220054054806501ba10942038f99005a02b43ac876b007a013407b80991e0e1124129826101f211bc91c409981e2465c12880f8809b004c3ac806d027218cc04c8009084a03c430685f30bba037c895403d971a069402690a9007902b603380130c1a005400484071f3200b4078806d01b204e404880a900ca18dc05683ff01b613aa056c60d001210940788b8d080e069402690ac81530f2412f4015802601b403380d902720244004842501e2183400a83d701ea02a43ac8291015a0392054c009084a101c078860d06860cbc31b4015802601b403380d90272024400e80dd002a1d6405480c901cb004c036806701b204e406e80091e0e036e2248098819303c4056d19704b203e2054c009084a101c078860d034a0a4401e84d7240203d200ac06d0026036409c8009080e03c430680e10c6e02a400a8d230dee3a8c51a84c88153004c30680090686101c078863700da019c06c8fdd084a010c07081390122069401e85b509921bdc2748449047e314481480da81370ecc07a40918012101c16687650ab2) (ReplayFast.packedGroup 5 0x2c48b80948017117c09a8f2f0112001400a400988da001a000c02d018e02f4000804f000e0294051812304920024055837724da0b8400891a3015e03442354009814609240638075005a02f409184330c86117c34b800d015e2eac8bd80b1012a12d4004814300e6005c0078104801348bc05e400180ea002400080948013028c03b80bd000e117c48b80a48003028c03b80bd03620024003845f014a02dc05c80d1023a3cbc05380890002022c141805103ea445c05881350efa3aa40a182e103123dbc06c82228013028c03b80bd018e001c22f80c10149001e00c8009012a009c052800b015e01d430580068017006403a860b004e0294004809502160064051922d0166002c11a8f5f028603ac008808d0146050c00c8027014a015c05a8009012a042c84d80ed0162128c204877100961392004c0a3003e01d402180bd003200a405a80310012013c05190890166011c216802f015e182c0d88225046a460c0394031824a048c0588357018d00be00c80a302c601e4052922d01663d7c03a82350c160474005c00b1f1a013a014c0a300ae007a013c0790145006602180bd01460064068801f80f2029200cc043017a014c04e802d0146092405b80b9000600bc0008035006601e473280a50286034408e81891b7e0afc06c8030801f034403a8609014602742198249016e02e41708f572012089c3328003000a06cc1f680511b7e0154160834f017e031401d80b28017002405a80a300ae027403a8043017a092400680ab001e025418d91a30016006401782e1201249b400280c7045600e2007c043017a002405a800d015601d400782e50051003e00480b5008602f400680ab0146015c04e80c7003e003c059401f816a01d430480a3049202844aa8241003e05a407488991e7a45fa007c04303c202f2006c0a300ae027403a824912aa1a5c6d283190c26003404a800f018e08ac9138747042a3b62007c0a308660134872806f104e02c2006c0a3131e0c6a004c043017a002403a803d018e00fc055800f015e2ecc006400f8d46028c0ba8009013a48b40598047085a182c11680a112aa45ec04a80271cea050c0398235044a089c0018005035e0b84082800f007100fe01e80c706ee016201ec0a302ea002404e922d0166011c05089550086036c01f84090ee20d5c01e809501be3db40578621095e423c27283db1ebe142422240df97663db405740db8012490c0064031a07601d2006c00d006103660069102819700340bf40c9801a3592062c00d1009030e0068d048177003467d40ad801a331a054c00d17a5028e00680a2813f00345e8409b801a32d204cc00d19b5))) (q (q (ReplayFast.packedGroup 4 0x170c0088027003e00340568071010e446c42986a5000e024401886710e1a08b458c400d806e00ec002803f004e007c06b8405002e1a94006800f0eca2ecc06681070089010680c8096801f10142e184230a9a12bc7848007001201fc034800f10a61d6402080611e6e0edc23f81f321ee295a004c671001100fe2a685c3011e282c35680070ca2017a002c0370076009c335801f00223c9404380d7023a40cc22f901b0e7a001201dc0370032007c064803b007b3c9402e403b8d5600442a6802f080a108c22783c91e4a078403540398022021a018c01100c900be7928086805b3c9403640198032007a014d02d0185009e792807a8013152438680090749007e071807d0195006e20385590eca003a00ccf3100223ed404340179e4a02ea00ac06707923d640354011810a01e401b400f9f260ff4964400d80fa3c9404f400b82864a340494009889611345b6400791ee455480d40059d5a0262000cf25014a047400480bd00020274003845f01463cbc48b8089000a025400580b1175602bc25d8163020a0b84007400b801202f4052811d01a2001c22f8f2f014e245c04a80050112000404e84b50016031c006800fa02601d2006c2e10035002e09a807524b63aa2004c077014500060518077005a001c22f80a5017a01d40008009023a) (ReplayFast.packedGroup 3 0x7430280030131001601b8f25001a001432180a900b6026400780bb0c12002400f802100060052007c005001a3c9401b854d03fa03d4008802301a601fc2a490d1110100160048004801b3c9401c40039e8a3cdc0018035006607ec804822506b20312004c083006d001e2108407005e001c1e486a7003e0014016802701ae3c9403f878101ba3db408e809b00c600945108f1d045e0ddc0404007803e009c002802f005a1a9400480070191002606486a500360124020400781ae108420380071e4a01fa003c7810ce2002474980ce800b006401e8007000a00ec013801f005200dc047803b0aaa001e00280370076)) (q (ReplayFast.packedGroup 2 0x19c00f806d02ea00dc08e81e11eda01ac04d8421079212d43538be31e3a01fc0a18377010204d407f800b2431000e002806d02ea000c03d866b10ce025c29880d3001a00ac03d85c300da00dc7b6809b00c63f94035842100250036080803680070024002806d006e1094321805b0152101400f8f6d0136) (q (ReplayFast.packedGroup 1 0xc01e4005806e020c095801f01aa28c2001cf2500723c9400180bb000a002400f806d02ea00dc0f08f6d00d6026c2688006800700dc04180050006) (ReplayFast.packedGroup 0 0x300f2000403e8003800a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28536 : (runProg 6 (evenMask 217) (s28536,get4 s28536 0) p28536).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H4_R1.H1 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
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
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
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
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1053 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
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
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
  have Z1371 := (m.upC 26 0 [30, 18] (by decide))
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
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1893 := (m.upC 36 1 [37, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1897 := (m.upC 36 1 [38, 4] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1902 := (m.upC 36 1 [44, 4] (by decide))
  have Z1903 := (m.upC 36 1 [52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2129 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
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
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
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
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2552 := (m.upC 49 0 [51, 53, 57] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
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
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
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
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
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
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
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
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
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
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4050 := (m.poolC true [11, 13] [4] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [4] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 49] [4] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [4] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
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
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [4] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 49] [4] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [4] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 49] [4] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 28] [4] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [4] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 49] [4] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 49] [4] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [28, 35] [4] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 49] [4] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [4] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 49] [4] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [4] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 49] [4] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 50] [4] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [4] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [4] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [41, 49] [4] 1 0 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [4] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [4] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [4] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [4] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [4] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [4] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [4] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5915 := (m.poolC false [33] [24, 58] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [24] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5989 := (m.poolC false [3, 33] [24] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [58] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 39] [58] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 63] [58] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [24] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6129 := (m.poolC false [6, 33] [24] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6131 := (m.poolC false [6, 33] [58] 0 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [58] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 33] [58] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 51] [24] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 33] [24] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [58] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 33] [58] 0 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 33] [24] 1 0 (by decide))
  have Z6412 := (m.poolC false [20, 33] [58] 0 1 (by decide))
  have Z6414 := (m.poolC false [20, 34] [24] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 39] [24] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 51] [24] 1 0 (by decide))
  have Z6493 := (m.poolC false [29, 33] [24] 0 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [58] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 51] [24] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 39] [24] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 39] [58] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 45] [58] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6553 := (m.poolC false [33, 51] [24] 0 0 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 51] [58] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 54] [24] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6565 := (m.poolC false [33, 63] [24] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [58] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 39] [24] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 39] [58] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6658 := (m.poolC false [45, 51] [24] 1 0 (by decide))
  have Z6670 := (m.poolC false [45, 63] [24] 1 0 (by decide))
  have Z6673 := (m.poolC false [46, 51] [24] 0 0 (by decide))
  have Z6674 := (m.poolC false [46, 51] [24] 1 0 (by decide))
  have Z6675 := (m.poolC false [46, 51] [58] 0 0 (by decide))
  have Z6694 := (m.poolC false [51, 54] [24] 1 0 (by decide))
  have Z6696 := (m.poolC false [51, 54] [58] 0 1 (by decide))
  have Z6698 := (m.poolC false [51, 63] [24] 1 0 (by decide))
  have Z6700 := (m.poolC false [51, 63] [58] 0 1 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 46] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 33, 46] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  intro h6 h8 h10 h22 h24 h36 h38 h44 h72 h74 h85 h88 h98 h108
  have u6 := posOk (f:=f) (i:=6) ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mpr h6)
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u10 (R u6 (R u1 Z40 1) 6) 10)
  have u70 := (R u6 Z247 6)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u6 (R u1 Z201 1) 6) 37)
  have u134 := (R (R (R (R u6 (R (R Z270 u2 2) u5 5) 6) u8 8) u22 22) u38 38)
  have u194 := (R u134 Z3372 134)
  have u195 := (R u134 Z3373 134)
  have u198 := (R u134 Z3375 134)
  have u199 := (R u134 Z3376 134)
  have u201 := (R u134 Z3378 134)
  have u203 := (R u134 Z3380 134)
  have u204 := (R u203 Z3613 203)
  have u162 := (R Z3641 u204 204)
  have u163 := (R Z3651 u204 204)
  have u165 := (R Z3670 u204 204)
  have u168 := (R Z3696 u204 204)
  have u174 := (R Z3749 u204 204)
  have u202 := (R u201 Z3756 201)
  have u175 := (R Z3757 u204 204)
  have u182 := (R Z3816 u202 202)
  have u200 := (R u199 Z3823 199)
  have u197 := (R u198 Z3854 198)
  have u193 := (R u194 Z3866 194)
  have u196 := (R u195 Z3868 195)
  have u129 := (R Z3317 u193 193)
  have u132 := (R Z3352 u196 196)
  have u135 := (R Z3382 u193 193)
  have u138 := (R Z3415 u197 197)
  have u139 := (R Z3422 u193 193)
  have u141 := (R Z3441 u193 193)
  have u144 := (R Z3470 u196 196)
  have u146 := (R Z3491 u197 197)
  have u149 := (R Z3517 u193 193)
  have u158 := (R Z3602 u200 200)
  have good : Claims4 f s28536 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3515,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z1012 u24 24),Z4726,(R Z1012 u24 24),(R Z1012 u24 24)⟩,⟨(R u101 Z1903 101),(R Z6494 u98 98),(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨Z2697,(R Z7742 u98 98),Z2697,Z2697⟩⟩,⟨⟨(R u72 Z397 72),Z4094,(R u72 Z397 72),(R u72 Z397 72)⟩,⟨Z1307,(R Z5128 u36 36),Z1307,Z1307⟩,⟨Z2211,Z6804,Z2211,Z2211⟩,(R Z2882 u24 24)⟩,⟨⟨Z668,Z4308,Z668,Z668⟩,⟨Z1501,(R (R Z5466 u22 22) u36 36),Z1501,Z1501⟩,⟨(R Z2406 u175 175),Z7137,(R Z2406 u175 175),(R Z2406 u175 175)⟩,(R u57 (R u27 Z3012 27) 57)⟩,⟨⟨Z787,Z4546,Z787,Z787⟩,⟨(R Z1632 u24 24),(R Z5783 u36 36),(R Z1632 u24 24),(R Z1632 u24 24)⟩,⟨Z2553,Z7462,Z2553,Z2553⟩,Z3219⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3616,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1053,(R Z4965 u22 22),Z1053,Z1053⟩,⟨(R u101 Z1985 101),(R Z6555 u98 98),(R u101 Z1985 101),(R u101 Z1985 101)⟩,⟨Z2781,(R Z7764 u98 98),Z2781,Z2781⟩⟩,⟨⟨(R (R u10 (R Z480 u2 2) 10) u138 138),Z4140,(R (R u10 (R Z480 u2 2) 10) u138 138),(R (R u10 (R Z480 u2 2) 10) u138 138)⟩,⟨(R u91 Z1378 91),Z5165,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u44 Z2242 44),(R Z6847 u98 98),(R u44 Z2242 44),(R u44 Z2242 44)⟩,Z2899⟩,⟨⟨(R u10 Z684 10),(R Z4364 u22 22),(R u10 Z684 10),(R u10 Z684 10)⟩,⟨Z1529,(R Z5532 u36 36),Z1529,Z1529⟩,⟨Z2434,Z7301,Z2434,Z2434⟩,Z3105⟩,⟨⟨(R u72 Z818 72),(R Z4586 u36 36),(R u72 Z818 72),(R u72 Z818 72)⟩,⟨(R u101 (R u65 Z1698 65) 101),Z5853,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R Z2592 u98 98),(R Z7525 u98 98),(R Z2592 u98 98),(R Z2592 u98 98)⟩,Z3264⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3833,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u88 Z1180 88),Z5033,(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨(R (R (R (R Z2037 u8 8) u36 36) u38 38) u168 168),Z6616,(R (R (R (R Z2037 u8 8) u36 36) u38 38) u168 168),(R (R (R (R Z2037 u8 8) u36 36) u38 38) u168 168)⟩,⟨Z2805,Z7811,Z2805,Z2805⟩⟩,⟨⟨(R u91 Z555 91),Z4174,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u27 Z1396 27),(R Z5276 u36 36),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2325,(R Z7069 u85 85),Z2325,Z2325⟩,(R u121 Z2937 121)⟩,⟨⟨(R (R Z723 u70 70) u74 74),Z4440,(R (R Z723 u70 70) u74 74),(R (R Z723 u70 70) u74 74)⟩,⟨Z1546,(R Z5716 u36 36),Z1546,Z1546⟩,⟨Z2450,(R Z7358 u98 98),Z2450,Z2450⟩,Z3172⟩,⟨⟨(R (R (R Z906 u2 2) u22 22) u146 146),Z4644,(R (R (R Z906 u2 2) u22 22) u146 146),(R (R (R Z906 u2 2) u22 22) u146 146)⟩,⟨Z1813,Z5999,Z1813,Z1813⟩,⟨Z2646,(R (R Z7588 u85 85) u98 98),Z2646,Z2646⟩,Z3281⟩⟩,⟨⟨⟨(R u101 (R u65 Z233 65) 101),Z3882,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨(R u88 (R u72 Z1239 72) 88),Z5083,(R u88 (R u72 Z1239 72) 88),(R u88 (R u72 Z1239 72) 88)⟩,⟨(R u44 Z2128 44),Z6768,(R u44 Z2128 44),(R u44 Z2128 44)⟩,Z2854⟩,⟨⟨(R (R Z615 u74 74) u108 108),Z4244,(R (R Z615 u74 74) u108 108),(R (R Z615 u74 74) u108 108)⟩,⟨Z1447,Z5409,Z1447,Z1447⟩,⟨Z2371,(R Z7102 u85 85),Z2371,Z2371⟩,(R u57 Z2953 57)⟩,⟨⟨Z764,Z4504,Z764,Z764⟩,⟨(R u91 Z1580 91),(R Z5761 u36 36),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R Z2482 u108 108),(R (R Z7413 u85 85) u98 98),(R Z2482 u108 108),(R Z2482 u108 108)⟩,Z3196⟩,⟨⟨Z935,Z4682,Z935,Z935⟩,⟨(R u37 Z1882 37),Z6270,(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨Z2679,(R Z7692 u98 98),Z2679,Z2679⟩,Z3307⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u5 5) u129 129),Z3564,(R (R (R (R u1 Z18 1) u2 2) u5 5) u129 129),(R (R (R (R u1 Z18 1) u2 2) u5 5) u129 129)⟩,⟨(R u88 Z1016 88),(R Z4906 u22 22),(R u88 Z1016 88),(R u88 Z1016 88)⟩,⟨(R u101 Z1939 101),(R Z6534 u98 98),(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨(R u37 Z2710 37),(R Z7746 u98 98),(R u37 Z2710 37),(R u37 Z2710 37)⟩⟩,⟨⟨Z406,Z4104,Z406,Z406⟩,⟨Z1329,Z5141,Z1329,Z1329⟩,⟨(R Z2220 u108 108),Z6830,(R Z2220 u108 108),(R Z2220 u108 108)⟩,Z2887⟩,⟨⟨(R u10 Z672 10),(R Z4322 u22 22),(R u10 Z672 10),(R u10 Z672 10)⟩,⟨Z1507,(R (R Z5472 u22 22) u36 36),Z1507,Z1507⟩,⟨Z2415,Z7146,Z2415,Z2415⟩,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨(R (R Z798 u8 8) u144 144),(R Z4556 u36 36),(R (R Z798 u8 8) u144 144),(R (R Z798 u8 8) u144 144)⟩,⟨Z1644,(R Z5788 u36 36),Z1644,Z1644⟩,⟨Z2561,Z7467,Z2561,Z2561⟩,Z3240⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3763,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R (R Z1067 u5 5) u22 22) u149 149),Z5010,(R (R (R Z1067 u5 5) u22 22) u149 149),(R (R (R Z1067 u5 5) u22 22) u149 149)⟩,⟨(R u101 Z1995 101),(R Z6561 u98 98),(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨Z2791,(R Z7768 u98 98),Z2791,Z2791⟩⟩,⟨⟨Z512,Z4148,Z512,Z512⟩,⟨(R u91 Z1382 91),Z5176,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u37 Z2284 37),Z6859,(R u37 Z2284 37),(R u37 Z2284 37)⟩,(R u88 Z2903 88)⟩,⟨⟨(R u10 (R u6 Z688 6) 10),(R Z4384 u36 36),(R u10 (R u6 Z688 6) 10),(R u10 (R u6 Z688 6) 10)⟩,⟨Z1533,(R Z5588 u36 36),Z1533,Z1533⟩,⟨Z2438,Z7312,Z2438,Z2438⟩,(R u121 Z3132 121)⟩,⟨⟨Z822,Z4598,Z822,Z822⟩,⟨(R (R (R (R Z1734 u2 2) u36 36) u38 38) u162 162),Z5869,(R (R (R (R Z1734 u2 2) u36 36) u38 38) u162 162),(R (R (R (R Z1734 u2 2) u36 36) u38 38) u162 162)⟩,⟨Z2616,(R Z7530 u98 98),Z2616,Z2616⟩,Z3269⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3859,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u88 Z1184 88),Z5052,(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨(R u72 Z2055 72),Z6670,(R u72 Z2055 72),(R u72 Z2055 72)⟩,⟨Z2813,Z7835,Z2813,Z2813⟩⟩,⟨⟨Z565,Z4182,Z565,Z565⟩,⟨(R u27 Z1401 27),(R Z5375 u36 36),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2345,Z7081,Z2345,Z2345⟩,(R u121 Z2941 121)⟩,⟨⟨Z731,Z4456,Z731,Z731⟩,⟨Z1550,Z5736,Z1550,Z1550⟩,⟨(R u44 Z2454 44),Z7366,(R u44 Z2454 44),(R u44 Z2454 44)⟩,Z3179⟩,⟨⟨Z920,Z4656,Z920,Z920⟩,⟨Z1850,Z6114,Z1850,Z1850⟩,⟨Z2651,(R (R Z7593 u85 85) u98 98),Z2651,Z2651⟩,Z3291⟩⟩,⟨⟨⟨(R (R (R Z322 u5 5) u8 8) u135 135),Z4050,(R (R (R Z322 u5 5) u8 8) u135 135),(R (R (R Z322 u5 5) u8 8) u135 135)⟩,⟨(R u88 (R u72 Z1243 72) 88),(R Z5090 u22 22),(R u88 (R u72 Z1243 72) 88),(R u88 (R u72 Z1243 72) 88)⟩,⟨(R u10 Z2135 10),Z6774,(R u10 Z2135 10),(R u10 Z2135 10)⟩,Z2859⟩,⟨⟨Z621,Z4260,Z621,Z621⟩,⟨Z1469,(R (R Z5433 u22 22) u36 36),Z1469,Z1469⟩,⟨Z2378,Z7119,Z2378,Z2378⟩,(R u121 Z2973 121)⟩,⟨⟨Z770,(R Z4516 u36 36),Z770,Z770⟩,⟨(R u91 Z1590 91),(R Z5769 u36 36),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R Z2486 u108 108),Z7435,(R Z2486 u108 108),(R Z2486 u108 108)⟩,Z3200⟩,⟨⟨(R u91 Z971 91),Z4690,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u101 Z1890 101),(R Z6311 u98 98),(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨Z2683,(R Z7696 u98 98),Z2683,Z2683⟩,Z3313⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3572,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u88 Z1026 88),Z4914,(R u88 Z1026 88),(R u88 Z1026 88)⟩,⟨(R u37 Z1961 37),(R Z6539 u98 98),(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨(R u101 Z2734 101),(R Z7756 u98 98),(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨(R u65 Z443 65),Z4116,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1355,(R Z5148 u36 36),Z1355,Z1355⟩,⟨(R u44 Z2226 44),Z6838,(R u44 Z2226 44),(R u44 Z2226 44)⟩,Z2891⟩,⟨⟨(R u10 (R u6 Z676 6) 10),(R (R Z4332 u22 22) u36 36),(R u10 (R u6 Z676 6) 10),(R u10 (R u6 Z676 6) 10)⟩,⟨Z1516,(R Z5490 u22 22),Z1516,Z1516⟩,⟨Z2420,Z7158,Z2420,Z2420⟩,Z3089⟩,⟨⟨(R u72 Z805 72),(R Z4568 u36 36),(R u72 Z805 72),(R u72 Z805 72)⟩,⟨Z1648,Z5799,Z1648,Z1648⟩,⟨Z2574,Z7479,Z2574,Z2574⟩,Z3251⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3786,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1139,(R Z5015 u36 36),Z1139,Z1139⟩,⟨(R u101 Z1999 101),(R Z6566 u98 98),(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨Z2796,Z7775,Z2796,Z2796⟩⟩,⟨⟨(R u27 Z531 27),Z4156,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u91 Z1387 91),Z5183,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u101 Z2307 101),Z6870,(R u101 Z2307 101),(R u101 Z2307 101)⟩,(R u57 Z2916 57)⟩,⟨⟨Z700,Z4408,Z700,Z700⟩,⟨Z1538,Z5633,Z1538,Z1538⟩,⟨(R u44 Z2442 44),(R Z7343 u98 98),(R u44 Z2442 44),(R u44 Z2442 44)⟩,(R u121 Z3142 121)⟩,⟨⟨(R u1 Z836 1),Z4612,(R u1 Z836 1),(R u1 Z836 1)⟩,⟨(R (R Z1787 u36 36) u163 163),(R Z5915 u98 98),(R (R Z1787 u36 36) u163 163),(R (R Z1787 u36 36) u163 163)⟩,⟨Z2627,Z7540,Z2627,Z2627⟩,Z3273⟩⟩,⟨⟨⟨(R (R (R Z162 u2 2) u8 8) u132 132),Z3864,(R (R (R Z162 u2 2) u8 8) u132 132),(R (R (R Z162 u2 2) u8 8) u132 132)⟩,⟨(R u88 Z1229 88),Z5065,(R u88 Z1229 88),(R u88 Z1229 88)⟩,⟨(R u57 Z2067 57),Z6694,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨Z2839,Z7845,Z2839,Z2839⟩⟩,⟨⟨(R u10 Z576 10),Z4210,(R u10 Z576 10),(R u10 Z576 10)⟩,⟨(R u91 Z1422 91),(R Z5379 u36 36),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R (R Z2354 u38 38) u174 174),Z7089,(R (R Z2354 u38 38) u174 174),(R (R Z2354 u38 38) u174 174)⟩,(R u121 Z2945 121)⟩,⟨⟨Z739,Z4472,Z739,Z739⟩,⟨(R u27 Z1554 27),Z5749,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2465,Z7375,Z2465,Z2465⟩,Z3184⟩,⟨⟨Z925,Z4664,Z925,Z925⟩,⟨(R (R Z1865 u98 98) u108 108),(R Z6130 u98 98),(R (R Z1865 u98 98) u108 108),(R (R Z1865 u98 98) u108 108)⟩,⟨Z2658,(R Z7601 u85 85),Z2658,Z2658⟩,Z3296⟩⟩,⟨⟨⟨(R u72 Z334 72),(R Z4064 u22 22),(R u72 Z334 72),(R u72 Z334 72)⟩,⟨(R u88 Z1249 88),(R Z5095 u22 22),(R u88 Z1249 88),(R u88 Z1249 88)⟩,⟨(R (R (R Z2167 u74 74) u98 98) u108 108),Z6785,(R (R (R Z2167 u74 74) u98 98) u108 108),(R (R (R Z2167 u74 74) u98 98) u108 108)⟩,Z2864⟩,⟨⟨(R (R Z643 u5 5) u141 141),(R Z4276 u36 36),(R (R Z643 u5 5) u141 141),(R (R Z643 u5 5) u141 141)⟩,⟨Z1483,(R (R Z5444 u22 22) u36 36),Z1483,Z1483⟩,⟨Z2382,(R Z7128 u98 98),Z2382,Z2382⟩,(R u121 Z2977 121)⟩,⟨⟨Z774,Z4528,Z774,Z774⟩,⟨(R u91 Z1597 91),(R Z5773 u36 36),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u121 Z2516 121),(R Z7445 u98 98),(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3204⟩,⟨⟨Z985,Z4704,Z985,Z985⟩,⟨(R u101 Z1894 101),(R Z6364 u98 98),(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨Z2688,Z7719,Z2688,Z2688⟩,Z3339⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3591,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1030,Z4945,Z1030,Z1030⟩,⟨(R u37 Z1971 37),(R Z6550 u98 98),(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨Z2764,(R Z7760 u98 98),Z2764,Z2764⟩⟩,⟨⟨(R u10 Z471 10),Z4128,(R u10 Z471 10),(R u10 Z471 10)⟩,⟨(R u27 Z1363 27),(R Z5154 u36 36),(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R u44 Z2233 44),(R Z6843 u98 98),(R u44 Z2233 44),(R u44 Z2233 44)⟩,(R u88 Z2895 88)⟩,⟨⟨(R u6 Z680 6),(R Z4348 u22 22),(R u6 Z680 6),(R u6 Z680 6)⟩,⟨(R (R Z1525 u22 22) u158 158),(R Z5503 u22 22),(R (R Z1525 u22 22) u158 158),(R (R Z1525 u22 22) u158 158)⟩,⟨Z2430,Z7172,Z2430,Z2430⟩,Z3100⟩,⟨⟨(R u72 Z812 72),(R Z4576 u36 36),(R u72 Z812 72),(R u72 Z812 72)⟩,⟨Z1655,Z5848,Z1655,Z1655⟩,⟨Z2585,(R Z7493 u85 85),Z2585,Z2585⟩,Z3259⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3828,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1162,Z5021,Z1162,Z1162⟩,⟨(R (R (R (R Z2033 u8 8) u36 36) u38 38) u168 168),Z6570,(R (R (R (R Z2033 u8 8) u36 36) u38 38) u168 168),(R (R (R (R Z2033 u8 8) u36 36) u38 38) u168 168)⟩,⟨Z2801,Z7803,Z2801,Z2801⟩⟩,⟨⟨(R u91 Z546 91),Z4164,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u91 Z1392 91),Z5189,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u101 Z2316 101),Z7060,(R u101 Z2316 101),(R u101 Z2316 101)⟩,(R u121 Z2932 121)⟩,⟨⟨(R (R Z718 u70 70) u74 74),Z4424,(R (R Z718 u70 70) u74 74),(R (R Z718 u70 70) u74 74)⟩,⟨Z1542,(R Z5671 u36 36),Z1542,Z1542⟩,⟨(R u44 Z2446 44),(R Z7353 u98 98),(R u44 Z2446 44),(R u44 Z2446 44)⟩,(R u121 Z3150 121)⟩,⟨⟨(R u65 Z866 65),Z4628,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1800,(R Z5989 u98 98),Z1800,Z1800⟩,⟨Z2641,Z7556,Z2641,Z2641⟩,Z3277⟩⟩,⟨⟨⟨(R u72 Z184 72),Z3876,(R u72 Z184 72),(R u72 Z184 72)⟩,⟨(R u88 (R u72 Z1235 72) 88),Z5076,(R u88 (R u72 Z1235 72) 88),(R u88 (R u72 Z1235 72) 88)⟩,⟨(R u121 Z2102 121),Z6734,(R u121 Z2102 121),(R u121 Z2102 121)⟩,Z2849⟩,⟨⟨(R u44 Z585 44),Z4226,(R u44 Z585 44),(R u44 Z585 44)⟩,⟨(R u91 Z1428 91),Z5403,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2365,Z7094,Z2365,Z2365⟩,(R u57 Z2949 57)⟩,⟨⟨Z754,Z4488,Z754,Z754⟩,⟨(R u27 Z1564 27),(R Z5754 u36 36),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2475,(R Z7401 u98 98),Z2475,Z2475⟩,Z3192⟩,⟨⟨Z931,Z4672,Z931,Z931⟩,⟨(R Z1869 u108 108),Z6162,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨Z2674,(R Z7629 u85 85),Z2674,Z2674⟩,Z3302⟩⟩,⟨⟨⟨(R u88 (R u72 Z387 72) 88),Z4080,(R u88 (R u72 Z387 72) 88),(R u88 (R u72 Z387 72) 88)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5116,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u44 Z2175 44),Z6798,(R u44 Z2175 44),(R u44 Z2175 44)⟩,Z2871⟩,⟨⟨Z656,Z4292,Z656,Z656⟩,⟨Z1496,(R Z5457 u22 22),Z1496,Z1496⟩,⟨Z2394,(R Z7133 u98 98),Z2394,Z2394⟩,(R u121 Z2981 121)⟩,⟨⟨Z780,Z4538,Z780,Z780⟩,⟨(R Z1628 u24 24),(R Z5778 u36 36),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨Z2541,(R Z7450 u98 98),Z2541,Z2541⟩,Z3208⟩,⟨⟨Z1005,Z4716,Z1005,Z1005⟩,⟨(R u101 Z1898 101),(R Z6414 u85 85),(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2692,(R Z7737 u98 98),Z2692,Z2692⟩,Z3508⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3536,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1013,Z4728,Z1013,Z1013⟩,⟨(R u101 Z1904 101),(R Z6495 u98 98),(R u101 Z1904 101),(R u101 Z1904 101)⟩,⟨Z2699,(R Z7743 u98 98),Z2699,Z2699⟩⟩,⟨⟨(R u88 (R u72 Z398 72) 88),Z4096,(R u88 (R u72 Z398 72) 88),(R u88 (R u72 Z398 72) 88)⟩,⟨(R u10 Z1321 10),Z5134,(R u10 Z1321 10),(R u10 Z1321 10)⟩,⟨Z2214,(R (R Z6808 u85 85) u98 98),Z2214,Z2214⟩,(R Z2883 u24 24)⟩,⟨⟨Z669,Z4312,Z669,Z669⟩,⟨Z1503,(R (R Z5468 u22 22) u36 36),Z1503,Z1503⟩,⟨Z2409,Z7140,Z2409,Z2409⟩,(R u57 (R u27 Z3014 27) 57)⟩,⟨⟨Z789,Z4548,Z789,Z789⟩,⟨(R u88 Z1640 88),(R Z5784 u36 36),(R u88 Z1640 88),(R u88 Z1640 88)⟩,⟨Z2554,Z7463,Z2554,Z2554⟩,Z3233⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3617,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R (R Z1063 u5 5) u22 22) u149 149),(R Z4981 u36 36),(R (R (R Z1063 u5 5) u22 22) u149 149),(R (R (R Z1063 u5 5) u22 22) u149 149)⟩,⟨(R u101 Z1986 101),(R Z6556 u98 98),(R u101 Z1986 101),(R u101 Z1986 101)⟩,⟨Z2784,(R Z7765 u98 98),Z2784,Z2784⟩⟩,⟨⟨(R (R u10 (R Z481 u2 2) 10) u138 138),Z4142,(R (R u10 (R Z481 u2 2) 10) u138 138),(R (R u10 (R Z481 u2 2) 10) u138 138)⟩,⟨(R u91 Z1379 91),Z5171,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2276,Z6848,Z2276,Z2276⟩,(R u88 Z2900 88)⟩,⟨⟨(R u6 Z685 6),(R Z4368 u22 22),(R u6 Z685 6),(R u6 Z685 6)⟩,⟨Z1530,(R Z5544 u36 36),Z1530,Z1530⟩,⟨Z2435,Z7303,Z2435,Z2435⟩,(R u57 Z3106 57)⟩,⟨⟨Z819,(R Z4588 u36 36),Z819,Z819⟩,⟨(R u101 (R u65 Z1703 65) 101),Z5854,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R Z2593 u98 98),(R Z7526 u98 98),(R Z2593 u98 98),(R Z2593 u98 98)⟩,Z3265⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3835,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u88 Z1181 88),Z5037,(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨(R u72 Z2044 72),Z6618,(R u72 Z2044 72),(R u72 Z2044 72)⟩,⟨Z2806,Z7814,Z2806,Z2806⟩⟩,⟨⟨(R u91 Z557 91),Z4176,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u27 Z1398 27),Z5294,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2329,(R Z7072 u98 98),Z2329,Z2329⟩,(R u121 Z2938 121)⟩,⟨⟨Z724,Z4444,Z724,Z724⟩,⟨Z1547,Z5732,Z1547,Z1547⟩,⟨Z2451,(R Z7359 u98 98),Z2451,Z2451⟩,Z3173⟩,⟨⟨(R (R (R Z908 u2 2) u22 22) u146 146),Z4648,(R (R (R Z908 u2 2) u22 22) u146 146),(R (R (R Z908 u2 2) u22 22) u146 146)⟩,⟨Z1814,Z6006,Z1814,Z1814⟩,⟨Z2647,(R (R Z7589 u85 85) u98 98),Z2647,Z2647⟩,Z3282⟩⟩,⟨⟨⟨(R u101 (R u65 Z238 65) 101),Z3883,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨(R u88 Z1240 88),Z5084,(R u88 Z1240 88),(R u88 Z1240 88)⟩,⟨(R u44 Z2129 44),(R Z6769 u98 98),(R u44 Z2129 44),(R u44 Z2129 44)⟩,Z2855⟩,⟨⟨(R Z616 u108 108),Z4248,(R Z616 u108 108),(R Z616 u108 108)⟩,⟨Z1449,Z5412,Z1449,Z1449⟩,⟨Z2374,(R Z7103 u85 85),Z2374,Z2374⟩,(R u57 Z2954 57)⟩,⟨⟨Z765,Z4508,Z765,Z765⟩,⟨(R u91 Z1584 91),(R Z5765 u36 36),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R Z2483 u108 108),(R Z7415 u85 85),(R Z2483 u108 108),(R Z2483 u108 108)⟩,Z3197⟩,⟨⟨(R u27 Z941 27),Z4684,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u37 Z1885 37),Z6278,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2680,(R Z7693 u98 98),Z2680,Z2680⟩,Z3309⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3566,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1018,Z4910,Z1018,Z1018⟩,⟨Z1958,(R Z6536 u98 98),Z1958,Z1958⟩,⟨(R u37 Z2716 37),(R Z7747 u98 98),(R u37 Z2716 37),(R u37 Z2716 37)⟩⟩,⟨⟨(R u10 (R u1 Z408 1) 10),Z4106,(R u10 (R u1 Z408 1) 10),(R u10 (R u1 Z408 1) 10)⟩,⟨Z1344,Z5144,Z1344,Z1344⟩,⟨(R Z2221 u108 108),Z6831,(R Z2221 u108 108),(R Z2221 u108 108)⟩,Z2888⟩,⟨⟨(R u6 Z673 6),(R Z4324 u22 22),(R u6 Z673 6),(R u6 Z673 6)⟩,⟨Z1510,(R Z5474 u22 22),Z1510,Z1510⟩,⟨Z2416,Z7147,Z2416,Z2416⟩,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨(R (R Z799 u8 8) u144 144),(R Z4560 u36 36),(R (R Z799 u8 8) u144 144),(R (R Z799 u8 8) u144 144)⟩,⟨Z1645,Z5789,Z1645,Z1645⟩,⟨Z2562,Z7474,Z2562,Z2562⟩,Z3245⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3778,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u88 Z1132 88),(R Z5012 u36 36),(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨(R u101 Z1996 101),(R Z6562 u98 98),(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨Z2792,Z7770,Z2792,Z2792⟩⟩,⟨⟨(R u27 Z518 27),(R Z4150 u36 36),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u91 Z1383 91),Z5177,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u37 Z2285 37),Z6861,(R u37 Z2285 37),(R u37 Z2285 37)⟩,(R u88 Z2904 88)⟩,⟨⟨(R u10 (R u6 Z689 6) 10),Z4398,(R u10 (R u6 Z689 6) 10),(R u10 (R u6 Z689 6) 10)⟩,⟨Z1534,(R Z5610 u36 36),Z1534,Z1534⟩,⟨Z2439,Z7318,Z2439,Z2439⟩,(R u121 Z3136 121)⟩,⟨⟨(R u72 Z823 72),Z4600,(R u72 Z823 72),(R u72 Z823 72)⟩,⟨(R (R (R (R Z1735 u2 2) u36 36) u38 38) u162 162),Z5870,(R (R (R (R Z1735 u2 2) u36 36) u38 38) u162 162),(R (R (R (R Z1735 u2 2) u36 36) u38 38) u162 162)⟩,⟨Z2621,Z7531,Z2621,Z2621⟩,Z3270⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3860,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1194,Z5053,Z1194,Z1194⟩,⟨(R u72 Z2056 72),Z6673,(R u72 Z2056 72),(R u72 Z2056 72)⟩,⟨Z2815,Z7836,Z2815,Z2815⟩⟩,⟨⟨(R u10 Z566 10),Z4184,(R u10 Z566 10),(R u10 Z566 10)⟩,⟨(R u27 Z1402 27),(R Z5376 u36 36),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2348,(R Z7085 u98 98),Z2348,Z2348⟩,(R u121 Z2942 121)⟩,⟨⟨Z732,Z4460,Z732,Z732⟩,⟨Z1551,Z5737,Z1551,Z1551⟩,⟨Z2455,Z7371,Z2455,Z2455⟩,Z3180⟩,⟨⟨Z922,Z4658,Z922,Z922⟩,⟨Z1851,(R Z6118 u85 85),Z1851,Z1851⟩,⟨Z2652,(R (R Z7594 u85 85) u98 98),Z2652,Z2652⟩,Z3292⟩⟩,⟨⟨⟨(R (R (R Z323 u5 5) u8 8) u135 135),Z4052,(R (R (R Z323 u5 5) u8 8) u135 135),(R (R (R Z323 u5 5) u8 8) u135 135)⟩,⟨(R u88 (R u72 Z1244 72) 88),(R Z5091 u22 22),(R u88 (R u72 Z1244 72) 88),(R u88 (R u72 Z1244 72) 88)⟩,⟨(R (R Z2164 u98 98) u108 108),(R Z6780 u85 85),(R (R Z2164 u98 98) u108 108),(R (R Z2164 u98 98) u108 108)⟩,Z2860⟩,⟨⟨(R (R Z639 u5 5) u141 141),Z4264,(R (R Z639 u5 5) u141 141),(R (R Z639 u5 5) u141 141)⟩,⟨Z1470,(R Z5436 u22 22),Z1470,Z1470⟩,⟨Z2379,Z7122,Z2379,Z2379⟩,(R u121 Z2974 121)⟩,⟨⟨Z771,Z4520,Z771,Z771⟩,⟨(R u91 Z1591 91),(R Z5770 u36 36),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R Z2487 u108 108),Z7438,(R Z2487 u108 108),(R Z2487 u108 108)⟩,Z3201⟩,⟨⟨(R u91 Z977 91),Z4692,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u101 Z1891 101),Z6318,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨Z2684,Z7699,Z2684,Z2684⟩,Z3314⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3575,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u88 Z1027 88),Z4915,(R u88 Z1027 88),(R u88 Z1027 88)⟩,⟨(R u37 Z1962 37),(R Z6540 u98 98),(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨(R u101 Z2738 101),(R Z7757 u98 98),(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨(R u65 Z447 65),Z4122,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R Z1356 u74 74),(R Z5150 u36 36),(R Z1356 u74 74),(R Z1356 u74 74)⟩,⟨(R u44 Z2227 44),(R Z6839 u98 98),(R u44 Z2227 44),(R u44 Z2227 44)⟩,(R u88 Z2892 88)⟩,⟨⟨(R u10 Z677 10),(R Z4336 u22 22),(R u10 Z677 10),(R u10 Z677 10)⟩,⟨Z1519,(R Z5491 u22 22),Z1519,Z1519⟩,⟨Z2424,Z7159,Z2424,Z2424⟩,Z3093⟩,⟨⟨Z807,(R Z4570 u36 36),Z807,Z807⟩,⟨(R u88 Z1649 88),Z5820,(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨Z2578,Z7482,Z2578,Z2578⟩,Z3252⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3787,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R (R Z1146 u70 70) u85 85),(R Z5017 u36 36),(R (R Z1146 u70 70) u85 85),(R (R Z1146 u70 70) u85 85)⟩,⟨(R u101 Z2000 101),(R Z6567 u98 98),(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨Z2797,Z7783,Z2797,Z2797⟩⟩,⟨⟨(R Z534 u139 139),Z4158,(R Z534 u139 139),(R Z534 u139 139)⟩,⟨(R u91 Z1388 91),Z5184,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u101 Z2310 101),Z6872,(R u101 Z2310 101),(R u101 Z2310 101)⟩,(R u57 Z2925 57)⟩,⟨⟨Z701,Z4412,Z701,Z701⟩,⟨Z1539,Z5634,Z1539,Z1539⟩,⟨Z2443,Z7344,Z2443,Z2443⟩,(R u121 Z3143 121)⟩,⟨⟨(R u1 Z842 1),Z4616,(R u1 Z842 1),(R u1 Z842 1)⟩,⟨(R (R Z1788 u36 36) u163 163),Z5966,(R (R Z1788 u36 36) u163 163),(R (R Z1788 u36 36) u163 163)⟩,⟨Z2630,Z7541,Z2630,Z2630⟩,Z3274⟩⟩,⟨⟨⟨(R (R (R (R Z163 u2 2) u8 8) u36 36) u132 132),Z3873,(R (R (R (R Z163 u2 2) u8 8) u36 36) u132 132),(R (R (R (R Z163 u2 2) u8 8) u36 36) u132 132)⟩,⟨(R u88 (R u72 Z1230 72) 88),Z5066,(R u88 (R u72 Z1230 72) 88),(R u88 (R u72 Z1230 72) 88)⟩,⟨(R u121 Z2093 121),Z6696,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨Z2841,Z7848,Z2841,Z2841⟩⟩,⟨⟨(R u44 (R u10 Z578 10) 44),Z4212,(R u44 (R u10 Z578 10) 44),(R u44 (R u10 Z578 10) 44)⟩,⟨(R u91 Z1423 91),(R Z5381 u36 36),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R (R Z2355 u38 38) u174 174),Z7090,(R (R Z2355 u38 38) u174 174),(R (R Z2355 u38 38) u174 174)⟩,Z2946⟩,⟨⟨Z747,(R Z4474 u36 36),Z747,Z747⟩,⟨(R u27 Z1558 27),Z5750,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2469,Z7383,Z2469,Z2469⟩,Z3186⟩,⟨⟨Z927,Z4666,Z927,Z927⟩,⟨(R (R Z1866 u98 98) u108 108),(R Z6131 u98 98),(R (R Z1866 u98 98) u108 108),(R (R Z1866 u98 98) u108 108)⟩,⟨Z2660,(R Z7607 u85 85),Z2660,Z2660⟩,Z3297⟩⟩,⟨⟨⟨Z352,Z4072,Z352,Z352⟩,⟨Z1254,(R Z5096 u22 22),Z1254,Z1254⟩,⟨(R (R Z2168 u74 74) u98 98),Z6795,(R (R Z2168 u74 74) u98 98),(R (R Z2168 u74 74) u98 98)⟩,Z2865⟩,⟨⟨Z645,Z4284,Z645,Z645⟩,⟨Z1489,(R Z5450 u22 22),Z1489,Z1489⟩,⟨Z2388,(R Z7129 u98 98),Z2388,Z2388⟩,(R u121 Z2978 121)⟩,⟨⟨Z775,Z4530,Z775,Z775⟩,⟨(R u91 Z1598 91),(R Z5774 u36 36),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u121 Z2525 121),(R Z7447 u98 98),(R u121 Z2525 121),(R u121 Z2525 121)⟩,Z3205⟩,⟨⟨Z989,Z4708,Z989,Z989⟩,⟨(R u101 Z1895 101),Z6370,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2689,(R Z7733 u98 98),Z2689,Z2689⟩,Z3341⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3596,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1031,(R (R Z4956 u22 22) u36 36),Z1031,Z1031⟩,⟨(R u37 Z1972 37),(R Z6552 u98 98),(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R (R (R Z2776 u22 22) u38 38) u182 182),(R Z7761 u98 98),(R (R (R Z2776 u22 22) u38 38) u182 182),(R (R (R Z2776 u22 22) u38 38) u182 182)⟩⟩,⟨⟨(R u10 Z472 10),(R Z4130 u22 22),(R u10 Z472 10),(R u10 Z472 10)⟩,⟨(R u27 Z1364 27),(R Z5155 u36 36),(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨(R u44 Z2235 44),(R Z6844 u98 98),(R u44 Z2235 44),(R u44 Z2235 44)⟩,Z2896⟩,⟨⟨Z681,(R Z4352 u22 22),Z681,Z681⟩,⟨(R (R Z1526 u22 22) u158 158),(R Z5504 u22 22),(R (R Z1526 u22 22) u158 158),(R (R Z1526 u22 22) u158 158)⟩,⟨Z2431,Z7296,Z2431,Z2431⟩,(R Z3101 u108 108)⟩,⟨⟨Z813,(R Z4578 u36 36),Z813,Z813⟩,⟨Z1659,Z5849,Z1659,Z1659⟩,⟨(R Z2588 u98 98),(R Z7512 u98 98),(R Z2588 u98 98),(R Z2588 u98 98)⟩,Z3260⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3829,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1164,Z5022,Z1164,Z1164⟩,⟨(R (R (R (R Z2034 u8 8) u36 36) u38 38) u168 168),Z6571,(R (R (R (R Z2034 u8 8) u36 36) u38 38) u168 168),(R (R (R (R Z2034 u8 8) u36 36) u38 38) u168 168)⟩,⟨Z2802,Z7804,Z2802,Z2802⟩⟩,⟨⟨(R u91 Z548 91),Z4166,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u91 Z1393 91),Z5190,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u101 Z2317 101),Z7063,(R u101 Z2317 101),(R u101 Z2317 101)⟩,(R u121 Z2933 121)⟩,⟨⟨(R (R Z719 u70 70) u74 74),Z4428,(R (R Z719 u70 70) u74 74),(R (R Z719 u70 70) u74 74)⟩,⟨Z1543,(R Z5710 u36 36),Z1543,Z1543⟩,⟨(R u44 Z2447 44),(R Z7354 u98 98),(R u44 Z2447 44),(R u44 Z2447 44)⟩,Z3155⟩,⟨⟨Z883,Z4632,Z883,Z883⟩,⟨Z1808,(R Z5990 u98 98),Z1808,Z1808⟩,⟨Z2642,Z7559,Z2642,Z2642⟩,Z3278⟩⟩,⟨⟨⟨(R u72 Z185 72),Z3879,(R u72 Z185 72),(R u72 Z185 72)⟩,⟨(R u88 Z1236 88),(R Z5078 u36 36),(R u88 Z1236 88),(R u88 Z1236 88)⟩,⟨(R u121 Z2106 121),Z6737,(R u121 Z2106 121),(R u121 Z2106 121)⟩,Z2850⟩,⟨⟨Z608,Z4228,Z608,Z608⟩,⟨(R u91 Z1429 91),Z5404,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2367,(R (R Z7097 u85 85) u98 98),Z2367,Z2367⟩,(R u57 Z2950 57)⟩,⟨⟨Z757,Z4490,Z757,Z757⟩,⟨(R u27 Z1566 27),(R Z5757 u36 36),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2476,Z7402,Z2476,Z2476⟩,Z3193⟩,⟨⟨Z932,Z4676,Z932,Z932⟩,⟨(R (R Z1870 u98 98) u108 108),Z6166,(R (R Z1870 u98 98) u108 108),(R (R Z1870 u98 98) u108 108)⟩,⟨Z2675,(R Z7688 u98 98),Z2675,Z2675⟩,Z3303⟩⟩,⟨⟨⟨(R u72 Z388 72),(R Z4084 u36 36),(R u72 Z388 72),(R u72 Z388 72)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R Z5117 u36 36),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2181,Z6800,Z2181,Z2181⟩,Z2873⟩,⟨⟨Z660,Z4296,Z660,Z660⟩,⟨(R Z1498 u85 85),(R Z5462 u22 22),(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨Z2401,(R Z7134 u98 98),Z2401,Z2401⟩,(R u121 Z2982 121)⟩,⟨⟨Z781,Z4540,Z781,Z781⟩,⟨Z1629,(R Z5779 u36 36),Z1629,Z1629⟩,⟨Z2542,(R Z7451 u98 98),Z2542,Z2542⟩,Z3209⟩,⟨⟨Z1009,Z4720,Z1009,Z1009⟩,⟨(R u101 Z1899 101),(R Z6418 u85 85),(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2693,(R Z7738 u98 98),Z2693,Z2693⟩,Z3509⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3539,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z1014 u24 24),Z4732,(R Z1014 u24 24),(R Z1014 u24 24)⟩,⟨(R u101 Z1933 101),(R Z6496 u98 98),(R u101 Z1933 101),(R u101 Z1933 101)⟩,⟨Z2700,(R Z7744 u98 98),Z2700,Z2700⟩⟩,⟨⟨(R u88 (R u72 Z399 72) 88),Z4098,(R u88 (R u72 Z399 72) 88),(R u88 (R u72 Z399 72) 88)⟩,⟨(R u10 Z1324 10),Z5136,(R u10 Z1324 10),(R u10 Z1324 10)⟩,⟨(R Z2217 u108 108),(R Z6810 u85 85),(R Z2217 u108 108),(R Z2217 u108 108)⟩,(R Z2884 u24 24)⟩,⟨⟨Z670,(R Z4316 u22 22),Z670,Z670⟩,⟨Z1504,(R (R Z5469 u22 22) u36 36),Z1504,Z1504⟩,⟨Z2411,Z7142,Z2411,Z2411⟩,(R u121 (R u91 Z3029 91) 121)⟩,⟨⟨Z793,Z4550,Z793,Z793⟩,⟨(R u88 Z1641 88),(R Z5785 u36 36),(R u88 Z1641 88),(R u88 Z1641 88)⟩,⟨Z2557,Z7464,Z2557,Z2557⟩,Z3234⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3619,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R (R Z1065 u5 5) u22 22) u149 149),Z4987,(R (R (R Z1065 u5 5) u22 22) u149 149),(R (R (R Z1065 u5 5) u22 22) u149 149)⟩,⟨(R u101 Z1987 101),(R Z6558 u98 98),(R u101 Z1987 101),(R u101 Z1987 101)⟩,⟨Z2788,(R Z7766 u98 98),Z2788,Z2788⟩⟩,⟨⟨(R (R u10 (R Z484 u2 2) 10) u138 138),Z4144,(R (R u10 (R Z484 u2 2) 10) u138 138),(R (R u10 (R Z484 u2 2) 10) u138 138)⟩,⟨(R u91 Z1380 91),Z5174,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u37 Z2278 37),Z6857,(R u37 Z2278 37),(R u37 Z2278 37)⟩,(R u88 Z2901 88)⟩,⟨⟨(R u6 Z686 6),Z4372,(R u6 Z686 6),(R u6 Z686 6)⟩,⟨Z1531,(R Z5548 u36 36),Z1531,Z1531⟩,⟨(R u44 Z2436 44),(R Z7310 u98 98),(R u44 Z2436 44),(R u44 Z2436 44)⟩,(R u57 Z3112 57)⟩,⟨⟨(R u72 Z820 72),Z4592,(R u72 Z820 72),(R u72 Z820 72)⟩,⟨(R u101 (R u65 Z1704 65) 101),Z5857,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2594,(R Z7527 u98 98),Z2594,Z2594⟩,Z3266⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3841,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u88 Z1182 88),Z5038,(R u88 Z1182 88),(R u88 Z1182 88)⟩,⟨(R u72 Z2046 72),Z6654,(R u72 Z2046 72),(R u72 Z2046 72)⟩,⟨Z2808,Z7817,Z2808,Z2808⟩⟩,⟨⟨(R u91 Z558 91),Z4178,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u27 Z1399 27),Z5345,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2341,Z7078,Z2341,Z2341⟩,(R u121 Z2939 121)⟩,⟨⟨Z726,Z4446,Z726,Z726⟩,⟨Z1548,Z5734,Z1548,Z1548⟩,⟨(R u44 Z2452 44),(R Z7360 u98 98),(R u44 Z2452 44),(R u44 Z2452 44)⟩,Z3174⟩,⟨⟨Z913,Z4650,Z913,Z913⟩,⟨Z1815,Z6026,Z1815,Z1815⟩,⟨Z2648,(R (R Z7591 u85 85) u98 98),Z2648,Z2648⟩,Z3283⟩⟩,⟨⟨⟨Z300,Z3884,Z300,Z300⟩,⟨(R u88 (R u72 Z1241 72) 88),Z5085,(R u88 (R u72 Z1241 72) 88),(R u88 (R u72 Z1241 72) 88)⟩,⟨(R u44 (R u10 Z2130 10) 44),Z6771,(R u44 (R u10 Z2130 10) 44),(R u44 (R u10 Z2130 10) 44)⟩,Z2856⟩,⟨⟨(R (R Z617 u74 74) u108 108),Z4252,(R (R Z617 u74 74) u108 108),(R (R Z617 u74 74) u108 108)⟩,⟨Z1455,(R Z5431 u22 22),Z1455,Z1455⟩,⟨Z2376,(R Z7106 u85 85),Z2376,Z2376⟩,(R u57 Z2955 57)⟩,⟨⟨Z766,Z4512,Z766,Z766⟩,⟨(R u91 Z1585 91),(R Z5767 u36 36),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R Z2484 u108 108),(R Z7419 u85 85),(R Z2484 u108 108),(R Z2484 u108 108)⟩,Z3198⟩,⟨⟨(R u27 Z945 27),Z4686,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R (R (R u37 (R Z1888 u5 5) 37) u38 38) u165 165),(R Z6309 u98 98),(R (R (R u37 (R Z1888 u5 5) 37) u38 38) u165 165),(R (R (R u37 (R Z1888 u5 5) 37) u38 38) u165 165)⟩,⟨Z2681,(R Z7694 u98 98),Z2681,Z2681⟩,Z3311⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3568,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1019,(R Z4911 u36 36),Z1019,Z1019⟩,⟨(R u37 Z1959 37),(R Z6537 u98 98),(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨(R u101 Z2729 101),(R Z7754 u98 98),(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨(R u10 (R u1 Z411 1) 10),Z4108,(R u10 (R u1 Z411 1) 10),(R u10 (R u1 Z411 1) 10)⟩,⟨Z1351,Z5145,Z1351,Z1351⟩,⟨Z2222,Z6833,Z2222,Z2222⟩,(R u88 Z2889 88)⟩,⟨⟨Z674,(R Z4328 u22 22),Z674,Z674⟩,⟨Z1512,(R Z5477 u22 22),Z1512,Z1512⟩,⟨Z2417,Z7148,Z2417,Z2417⟩,(R u44 Z3069 44)⟩,⟨⟨(R (R Z801 u8 8) u144 144),(R Z4564 u36 36),(R (R Z801 u8 8) u144 144),(R (R Z801 u8 8) u144 144)⟩,⟨(R u88 Z1646 88),Z5793,(R u88 Z1646 88),(R u88 Z1646 88)⟩,⟨Z2565,Z7475,Z2565,Z2565⟩,Z3246⟩⟩,⟨⟨⟨(R (R (R Z87 u70 70) u74 74) u98 98),Z3780,(R (R (R Z87 u70 70) u74 74) u98 98),(R (R (R Z87 u70 70) u74 74) u98 98)⟩,⟨(R u88 Z1134 88),(R Z5013 u36 36),(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨(R u101 Z1997 101),(R Z6564 u98 98),(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨Z2793,Z7771,Z2793,Z2793⟩⟩,⟨⟨(R u27 Z522 27),(R Z4152 u36 36),(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u91 Z1384 91),Z5179,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u37 Z2291 37),Z6862,(R u37 Z2291 37),(R u37 Z2291 37)⟩,(R u88 Z2905 88)⟩,⟨⟨(R u10 Z690 10),Z4400,(R u10 Z690 10),(R u10 Z690 10)⟩,⟨Z1535,(R Z5615 u36 36),Z1535,Z1535⟩,⟨(R u44 Z2440 44),(R (R Z7322 u85 85) u98 98),(R u44 Z2440 44),(R u44 Z2440 44)⟩,(R u121 Z3137 121)⟩,⟨⟨Z826,Z4604,Z826,Z826⟩,⟨Z1765,Z5871,Z1765,Z1765⟩,⟨Z2623,Z7533,Z2623,Z2623⟩,Z3271⟩⟩,⟨⟨⟨Z139,Z3861,Z139,Z139⟩,⟨(R Z1200 u85 85),Z5062,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u72 Z2057 72),Z6674,(R u72 Z2057 72),(R u72 Z2057 72)⟩,⟨Z2824,Z7839,Z2824,Z2824⟩⟩,⟨⟨(R u10 Z567 10),Z4188,(R u10 Z567 10),(R u10 Z567 10)⟩,⟨(R u27 Z1403 27),(R Z5377 u36 36),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R (R Z2351 u38 38) u174 174),Z7086,(R (R Z2351 u38 38) u174 174),(R (R Z2351 u38 38) u174 174)⟩,(R u121 Z2943 121)⟩,⟨⟨Z733,Z4464,Z733,Z733⟩,⟨Z1552,Z5747,Z1552,Z1552⟩,⟨Z2463,Z7372,Z2463,Z2463⟩,Z3181⟩,⟨⟨Z923,Z4660,Z923,Z923⟩,⟨Z1854,Z6126,Z1854,Z1854⟩,⟨Z2654,(R (R Z7595 u85 85) u98 98),Z2654,Z2654⟩,Z3293⟩⟩,⟨⟨⟨(R (R (R Z324 u5 5) u8 8) u135 135),Z4054,(R (R (R Z324 u5 5) u8 8) u135 135),(R (R (R Z324 u5 5) u8 8) u135 135)⟩,⟨(R u88 (R u72 Z1246 72) 88),(R (R Z5092 u22 22) u36 36),(R u88 (R u72 Z1246 72) 88),(R u88 (R u72 Z1246 72) 88)⟩,⟨(R (R (R Z2165 u74 74) u98 98) u108 108),Z6782,(R (R (R Z2165 u74 74) u98 98) u108 108),(R (R (R Z2165 u74 74) u98 98) u108 108)⟩,Z2861⟩,⟨⟨(R (R Z640 u5 5) u141 141),Z4272,(R (R Z640 u5 5) u141 141),(R (R Z640 u5 5) u141 141)⟩,⟨Z1476,(R Z5441 u22 22),Z1476,Z1476⟩,⟨Z2380,Z7124,Z2380,Z2380⟩,(R u121 Z2975 121)⟩,⟨⟨Z772,Z4524,Z772,Z772⟩,⟨(R u91 Z1592 91),(R Z5771 u36 36),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u57 Z2490 57),Z7440,(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3202⟩,⟨⟨(R u91 Z980 91),Z4696,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u101 Z1892 101),(R Z6362 u98 98),(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨Z2685,Z7701,Z2685,Z2685⟩,Z3315⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3578,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u88 Z1028 88),Z4930,(R u88 Z1028 88),(R u88 Z1028 88)⟩,⟨(R u37 Z1969 37),(R Z6546 u98 98),(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R u101 Z2740 101),(R Z7758 u98 98),(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨(R u65 Z450 65),Z4124,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R Z1357 u74 74),(R Z5151 u36 36),(R Z1357 u74 74),(R Z1357 u74 74)⟩,⟨(R u44 Z2229 44),(R Z6840 u98 98),(R u44 Z2229 44),(R u44 Z2229 44)⟩,Z2893⟩,⟨⟨(R u10 Z678 10),(R Z4344 u22 22),(R u10 Z678 10),(R u10 Z678 10)⟩,⟨(R (R Z1521 u22 22) u158 158),(R Z5492 u22 22),(R (R Z1521 u22 22) u158 158),(R (R Z1521 u22 22) u158 158)⟩,⟨Z2427,Z7169,Z2427,Z2427⟩,Z3096⟩,⟨⟨(R u72 Z808 72),(R Z4572 u36 36),(R u72 Z808 72),(R u72 Z808 72)⟩,⟨(R u88 Z1650 88),Z5843,(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨Z2580,Z7485,Z2580,Z2580⟩,Z3257⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3826,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1148,(R Z5018 u36 36),Z1148,Z1148⟩,⟨Z2011,(R Z6568 u98 98),Z2011,Z2011⟩,⟨Z2798,Z7786,Z2798,Z2798⟩⟩,⟨⟨(R u91 Z541 91),Z4160,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u91 Z1389 91),Z5187,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u101 Z2311 101),(R Z7058 u98 98),(R u101 Z2311 101),(R u101 Z2311 101)⟩,(R u57 Z2929 57)⟩,⟨⟨Z707,Z4416,Z707,Z707⟩,⟨Z1540,(R Z5668 u36 36),Z1540,Z1540⟩,⟨Z2444,Z7347,Z2444,Z2444⟩,(R u121 Z3144 121)⟩,⟨⟨(R u1 Z849 1),Z4620,(R u1 Z849 1),(R u1 Z849 1)⟩,⟨(R Z1791 u163 163),(R Z5978 u85 85),(R Z1791 u163 163),(R Z1791 u163 163)⟩,⟨Z2632,Z7552,Z2632,Z2632⟩,Z3275⟩⟩,⟨⟨⟨(R (R (R (R Z164 u2 2) u8 8) u36 36) u132 132),Z3874,(R (R (R (R Z164 u2 2) u8 8) u36 36) u132 132),(R (R (R (R Z164 u2 2) u8 8) u36 36) u132 132)⟩,⟨(R u88 Z1232 88),Z5070,(R u88 Z1232 88),(R u88 Z1232 88)⟩,⟨(R u121 Z2096 121),Z6698,(R u121 Z2096 121),(R u121 Z2096 121)⟩,Z2845⟩,⟨⟨(R u44 (R u10 Z580 10) 44),Z4220,(R u44 (R u10 Z580 10) 44),(R u44 (R u10 Z580 10) 44)⟩,⟨(R u91 Z1424 91),Z5383,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2358,Z7092,Z2358,Z2358⟩,(R u57 Z2947 57)⟩,⟨⟨Z751,(R Z4476 u36 36),Z751,Z751⟩,⟨(R u27 Z1559 27),Z5751,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2470,Z7388,Z2470,Z2470⟩,Z3187⟩,⟨⟨Z929,Z4668,Z929,Z929⟩,⟨(R Z1867 u98 98),(R Z6132 u98 98),(R Z1867 u98 98),(R Z1867 u98 98)⟩,⟨Z2662,(R Z7608 u85 85),Z2662,Z2662⟩,Z3300⟩⟩,⟨⟨⟨(R u72 Z384 72),Z4076,(R u72 Z384 72),(R u72 Z384 72)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z5100 u22 22),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R (R (R Z2169 u74 74) u98 98) u108 108),(R Z6796 u98 98),(R (R (R Z2169 u74 74) u98 98) u108 108),(R (R (R Z2169 u74 74) u98 98) u108 108)⟩,Z2867⟩,⟨⟨Z647,Z4288,Z647,Z647⟩,⟨(R Z1494 u85 85),(R Z5452 u22 22),(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨Z2389,(R Z7131 u98 98),Z2389,Z2389⟩,(R u121 Z2979 121)⟩,⟨⟨Z777,Z4532,Z777,Z777⟩,⟨Z1606,(R Z5775 u36 36),Z1606,Z1606⟩,⟨(R u121 Z2529 121),(R Z7448 u98 98),(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3206⟩,⟨⟨Z992,Z4710,Z992,Z992⟩,⟨(R u101 Z1896 101),(R (R Z6410 u85 85) u98 98),(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2690,(R Z7735 u98 98),Z2690,Z2690⟩,Z3460⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3614,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u88 Z1033 88),(R Z4957 u22 22),(R u88 Z1033 88),(R u88 Z1033 88)⟩,⟨(R u37 Z1973 37),(R Z6553 u98 98),(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R (R (R Z2777 u22 22) u38 38) u182 182),(R Z7762 u98 98),(R (R (R Z2777 u22 22) u38 38) u182 182),(R (R (R Z2777 u22 22) u38 38) u182 182)⟩⟩,⟨⟨(R u10 Z475 10),(R Z4132 u22 22),(R u10 Z475 10),(R u10 Z475 10)⟩,⟨(R u27 Z1371 27),(R Z5156 u36 36),(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨(R u44 Z2236 44),(R Z6845 u98 98),(R u44 Z2236 44),(R u44 Z2236 44)⟩,Z2897⟩,⟨⟨(R u10 (R u6 Z682 6) 10),(R Z4356 u22 22),(R u10 (R u6 Z682 6) 10),(R u10 (R u6 Z682 6) 10)⟩,⟨Z1527,(R Z5505 u22 22),Z1527,Z1527⟩,⟨Z2432,(R Z7297 u98 98),Z2432,Z2432⟩,(R Z3102 u108 108)⟩,⟨⟨(R u72 Z814 72),(R Z4580 u36 36),(R u72 Z814 72),(R u72 Z814 72)⟩,⟨(R u37 (R u1 Z1666 1) 37),Z5850,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R Z2590 u98 98),(R Z7522 u98 98),(R Z2590 u98 98),(R Z2590 u98 98)⟩,Z3262⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3830,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1167,Z5026,Z1167,Z1167⟩,⟨(R (R (R Z2035 u8 8) u38 38) u168 168),Z6590,(R (R (R Z2035 u8 8) u38 38) u168 168),(R (R (R Z2035 u8 8) u38 38) u168 168)⟩,⟨Z2803,Z7807,Z2803,Z2803⟩⟩,⟨⟨(R u91 Z550 91),Z4168,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1394,Z5191,Z1394,Z1394⟩,⟨(R u101 Z2320 101),Z7064,(R u101 Z2320 101),(R u101 Z2320 101)⟩,(R u121 Z2934 121)⟩,⟨⟨(R Z721 u70 70),(R Z4432 u36 36),(R Z721 u70 70),(R Z721 u70 70)⟩,⟨Z1544,(R Z5713 u36 36),Z1544,Z1544⟩,⟨(R u44 Z2448 44),(R Z7356 u98 98),(R u44 Z2448 44),(R u44 Z2448 44)⟩,Z3158⟩,⟨⟨Z898,Z4636,Z898,Z898⟩,⟨Z1811,(R Z5991 u98 98),Z1811,Z1811⟩,⟨Z2644,(R (R Z7578 u85 85) u98 98),Z2644,Z2644⟩,Z3279⟩⟩,⟨⟨⟨(R u72 Z186 72),Z3880,(R u72 Z186 72),(R u72 Z186 72)⟩,⟨(R u88 (R u72 Z1237 72) 88),Z5081,(R u88 (R u72 Z1237 72) 88),(R u88 (R u72 Z1237 72) 88)⟩,⟨Z2112,(R Z6738 u98 98),Z2112,Z2112⟩,Z2852⟩,⟨⟨(R (R Z613 u74 74) u108 108),Z4230,(R (R Z613 u74 74) u108 108),(R (R Z613 u74 74) u108 108)⟩,⟨(R u91 Z1430 91),Z5405,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2368,(R Z7098 u85 85),Z2368,Z2368⟩,(R u57 Z2951 57)⟩,⟨⟨Z760,Z4496,Z760,Z760⟩,⟨(R u27 Z1570 27),(R Z5758 u36 36),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2477,Z7403,Z2477,Z2477⟩,Z3194⟩,⟨⟨Z933,Z4678,Z933,Z933⟩,⟨(R u37 Z1879 37),(R Z6254 u98 98),(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2676,(R Z7689 u98 98),Z2676,Z2676⟩,Z3305⟩⟩,⟨⟨⟨(R u88 (R u72 Z389 72) 88),Z4088,(R u88 (R u72 Z389 72) 88),(R u88 (R u72 Z389 72) 88)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5125,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2188,Z6801,Z2188,Z2188⟩,Z2876⟩,⟨⟨Z665,Z4300,Z665,Z665⟩,⟨(R Z1499 u85 85),(R (R Z5464 u22 22) u36 36),(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R Z2403 u175 175),(R Z7135 u98 98),(R Z2403 u175 175),(R Z2403 u175 175)⟩,Z2998⟩,⟨⟨Z783,Z4542,Z783,Z783⟩,⟨(R Z1630 u24 24),(R Z5780 u36 36),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨Z2551,(R Z7452 u98 98),Z2551,Z2551⟩,Z3210⟩,⟨⟨(R Z1010 u24 24),Z4722,(R Z1010 u24 24),(R Z1010 u24 24)⟩,⟨(R u101 Z1901 101),(R Z6434 u85 85),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2694,(R Z7739 u98 98),Z2694,Z2694⟩,Z3510⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3563,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z1015 u24 24),Z4904,(R Z1015 u24 24),(R Z1015 u24 24)⟩,⟨(R u101 Z1934 101),Z6518,(R u101 Z1934 101),(R u101 Z1934 101)⟩,⟨(R u37 Z2703 37),(R Z7745 u98 98),(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨(R u72 (R Z401 u70 70) 72),Z4100,(R u72 (R Z401 u70 70) 72),(R u72 (R Z401 u70 70) 72)⟩,⟨(R u10 Z1327 10),(R Z5138 u36 36),(R u10 Z1327 10),(R u10 Z1327 10)⟩,⟨(R Z2219 u108 108),(R Z6829 u98 98),(R Z2219 u108 108),(R Z2219 u108 108)⟩,Z2886⟩,⟨⟨Z671,(R Z4320 u22 22),Z671,Z671⟩,⟨Z1506,(R (R Z5470 u22 22) u36 36),Z1506,Z1506⟩,⟨Z2414,Z7144,Z2414,Z2414⟩,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨Z796,Z4552,Z796,Z796⟩,⟨(R u88 Z1643 88),(R Z5787 u36 36),(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨Z2560,Z7466,Z2560,Z2560⟩,Z3239⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3620,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R (R Z1066 u5 5) u22 22) u149 149),Z5005,(R (R (R Z1066 u5 5) u22 22) u149 149),(R (R (R Z1066 u5 5) u22 22) u149 149)⟩,⟨(R u101 Z1988 101),(R Z6560 u98 98),(R u101 Z1988 101),(R u101 Z1988 101)⟩,⟨Z2790,(R Z7767 u98 98),Z2790,Z2790⟩⟩,⟨⟨(R (R u10 (R Z485 u2 2) 10) u138 138),Z4146,(R (R u10 (R Z485 u2 2) 10) u138 138),(R (R u10 (R Z485 u2 2) 10) u138 138)⟩,⟨(R u91 Z1381 91),Z5175,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u37 Z2281 37),Z6858,(R u37 Z2281 37),(R u37 Z2281 37)⟩,Z2902⟩,⟨⟨Z687,Z4380,Z687,Z687⟩,⟨Z1532,(R Z5550 u36 36),Z1532,Z1532⟩,⟨Z2437,Z7311,Z2437,Z2437⟩,(R u57 Z3118 57)⟩,⟨⟨(R u72 Z821 72),Z4596,(R u72 Z821 72),(R u72 Z821 72)⟩,⟨(R (R (R Z1733 u36 36) u38 38) u162 162),Z5863,(R (R (R Z1733 u36 36) u38 38) u162 162),(R (R (R Z1733 u36 36) u38 38) u162 162)⟩,⟨Z2600,(R Z7528 u98 98),Z2600,Z2600⟩,Z3268⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3858,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u88 Z1183 88),Z5039,(R u88 Z1183 88),(R u88 Z1183 88)⟩,⟨Z2054,Z6658,Z2054,Z2054⟩,⟨Z2811,Z7833,Z2811,Z2811⟩⟩,⟨⟨Z560,Z4180,Z560,Z560⟩,⟨(R u27 Z1400 27),(R Z5373 u36 36),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2342,Z7079,Z2342,Z2342⟩,(R u121 Z2940 121)⟩,⟨⟨Z728,Z4452,Z728,Z728⟩,⟨Z1549,Z5735,Z1549,Z1549⟩,⟨(R u44 Z2453 44),Z7362,(R u44 Z2453 44),(R u44 Z2453 44)⟩,Z3178⟩,⟨⟨Z918,Z4652,Z918,Z918⟩,⟨Z1817,Z6027,Z1817,Z1817⟩,⟨Z2649,(R (R Z7592 u85 85) u98 98),Z2649,Z2649⟩,Z3284⟩⟩,⟨⟨⟨(R (R (R Z321 u5 5) u8 8) u135 135),Z3886,(R (R (R Z321 u5 5) u8 8) u135 135),(R (R (R Z321 u5 5) u8 8) u135 135)⟩,⟨(R u88 Z1242 88),(R Z5089 u22 22),(R u88 Z1242 88),(R u88 Z1242 88)⟩,⟨(R u44 (R u10 Z2132 10) 44),Z6773,(R u44 (R u10 Z2132 10) 44),(R u44 (R u10 Z2132 10) 44)⟩,Z2857⟩,⟨⟨Z618,(R Z4256 u22 22),Z618,Z618⟩,⟨Z1467,(R Z5432 u22 22),Z1467,Z1467⟩,⟨Z2377,(R Z7118 u98 98),Z2377,Z2377⟩,(R u57 Z2956 57)⟩,⟨⟨Z768,(R Z4514 u36 36),Z768,Z768⟩,⟨(R u91 Z1586 91),(R Z5768 u36 36),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2485,(R Z7434 u98 98),Z2485,Z2485⟩,Z3199⟩,⟨⟨(R u27 Z954 27),Z4688,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u101 Z1889 101),(R Z6310 u98 98),(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨Z2682,(R Z7695 u98 98),Z2682,Z2682⟩,Z3312⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3570,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u88 Z1022 88),Z4912,(R u88 Z1022 88),(R u88 Z1022 88)⟩,⟨(R u37 Z1960 37),(R Z6538 u98 98),(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨(R u101 Z2732 101),(R Z7755 u98 98),(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨(R u1 Z424 1),Z4112,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R Z1354 u74 74),Z5146,(R Z1354 u74 74),(R Z1354 u74 74)⟩,⟨(R u44 Z2224 44),Z6834,(R u44 Z2224 44),(R u44 Z2224 44)⟩,Z2890⟩,⟨⟨Z675,(R (R Z4330 u22 22) u36 36),Z675,Z675⟩,⟨Z1513,(R Z5479 u22 22),Z1513,Z1513⟩,⟨Z2418,Z7151,Z2418,Z2418⟩,Z3074⟩,⟨⟨(R (R Z803 u8 8) u144 144),(R Z4566 u36 36),(R (R Z803 u8 8) u144 144),(R (R Z803 u8 8) u144 144)⟩,⟨(R u88 Z1647 88),Z5797,(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨Z2568,Z7478,Z2568,Z2568⟩,Z3247⟩⟩,⟨⟨⟨Z88,Z3784,Z88,Z88⟩,⟨(R u88 Z1136 88),(R Z5014 u36 36),(R u88 Z1136 88),(R u88 Z1136 88)⟩,⟨(R u101 Z1998 101),(R Z6565 u98 98),(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨Z2794,Z7772,Z2794,Z2794⟩⟩,⟨⟨(R u27 Z524 27),Z4154,(R u27 Z524 27),(R u27 Z524 27)⟩,⟨(R u91 Z1385 91),Z5180,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u101 Z2304 101),Z6869,(R u101 Z2304 101),(R u101 Z2304 101)⟩,(R u57 Z2915 57)⟩,⟨⟨(R u6 Z691 6),Z4404,(R u6 Z691 6),(R u6 Z691 6)⟩,⟨Z1537,(R Z5616 u36 36),Z1537,Z1537⟩,⟨(R u44 Z2441 44),(R Z7324 u85 85),(R u44 Z2441 44),(R u44 Z2441 44)⟩,(R u121 Z3138 121)⟩,⟨⟨Z830,Z4608,Z830,Z830⟩,⟨(R (R Z1786 u36 36) u163 163),Z5872,(R (R Z1786 u36 36) u163 163),(R (R Z1786 u36 36) u163 163)⟩,⟨Z2626,Z7534,Z2626,Z2626⟩,Z3272⟩⟩,⟨⟨⟨Z141,Z3862,Z141,Z141⟩,⟨(R u88 Z1228 88),Z5064,(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨Z2058,Z6675,Z2058,Z2058⟩,⟨Z2837,Z7842,Z2837,Z2837⟩⟩,⟨⟨(R u44 Z574 44),Z4204,(R u44 Z574 44),(R u44 Z574 44)⟩,⟨(R u91 Z1421 91),(R Z5378 u36 36),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R (R Z2353 u38 38) u174 174),Z7087,(R (R Z2353 u38 38) u174 174),(R (R Z2353 u38 38) u174 174)⟩,(R u121 Z2944 121)⟩,⟨⟨Z735,Z4468,Z735,Z735⟩,⟨Z1553,Z5748,Z1553,Z1553⟩,⟨Z2464,Z7373,Z2464,Z2464⟩,Z3182⟩,⟨⟨Z924,Z4662,Z924,Z924⟩,⟨Z1863,(R Z6129 u98 98),Z1863,Z1863⟩,⟨Z2656,(R Z7597 u85 85),Z2656,Z2656⟩,Z3294⟩⟩,⟨⟨⟨(R u72 Z331 72),Z4056,(R u72 Z331 72),(R u72 Z331 72)⟩,⟨(R u88 (R u72 Z1247 72) 88),(R Z5093 u22 22),(R u88 (R u72 Z1247 72) 88),(R u88 (R u72 Z1247 72) 88)⟩,⟨(R (R Z2166 u74 74) u108 108),(R Z6783 u98 98),(R (R Z2166 u74 74) u108 108),(R (R Z2166 u74 74) u108 108)⟩,Z2862⟩,⟨⟨(R (R Z642 u5 5) u141 141),(R Z4274 u36 36),(R (R Z642 u5 5) u141 141),(R (R Z642 u5 5) u141 141)⟩,⟨Z1477,(R Z5443 u22 22),Z1477,Z1477⟩,⟨Z2381,Z7127,Z2381,Z2381⟩,(R u121 Z2976 121)⟩,⟨⟨Z773,Z4526,Z773,Z773⟩,⟨(R u91 Z1596 91),(R Z5772 u36 36),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u57 Z2497 57),(R Z7444 u98 98),(R u57 Z2497 57),(R u57 Z2497 57)⟩,Z3203⟩,⟨⟨(R u91 Z982 91),Z4700,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u101 Z1893 101),(R Z6363 u98 98),(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨Z2687,Z7703,Z2687,Z2687⟩,Z3316⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3589,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1029,Z4935,Z1029,Z1029⟩,⟨(R u37 Z1970 37),(R Z6548 u98 98),(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨Z2753,(R Z7759 u98 98),Z2753,Z2753⟩⟩,⟨⟨(R Z455 u74 74),Z4126,(R Z455 u74 74),(R Z455 u74 74)⟩,⟨(R Z1358 u74 74),(R Z5153 u36 36),(R Z1358 u74 74),(R Z1358 u74 74)⟩,⟨(R u44 Z2230 44),(R Z6842 u98 98),(R u44 Z2230 44),(R u44 Z2230 44)⟩,(R u88 Z2894 88)⟩,⟨⟨(R u6 Z679 6),(R Z4346 u22 22),(R u6 Z679 6),(R u6 Z679 6)⟩,⟨(R (R Z1524 u22 22) u158 158),(R Z5493 u22 22),(R (R Z1524 u22 22) u158 158),(R (R Z1524 u22 22) u158 158)⟩,⟨Z2429,Z7171,Z2429,Z2429⟩,(R Z3099 u108 108)⟩,⟨⟨(R u72 Z811 72),(R Z4574 u36 36),(R u72 Z811 72),(R u72 Z811 72)⟩,⟨(R u88 Z1652 88),Z5847,(R u88 Z1652 88),(R u88 Z1652 88)⟩,⟨Z2582,(R (R Z7491 u85 85) u98 98),Z2582,Z2582⟩,Z3258⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3827,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1160,(R Z5020 u36 36),Z1160,Z1160⟩,⟨(R (R (R Z2032 u36 36) u38 38) u168 168),Z6569,(R (R (R Z2032 u36 36) u38 38) u168 168),(R (R (R Z2032 u36 36) u38 38) u168 168)⟩,⟨Z2800,Z7787,Z2800,Z2800⟩⟩,⟨⟨(R u91 Z544 91),Z4162,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u91 Z1390 91),Z5188,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u101 Z2313 101),Z7059,(R u101 Z2313 101),(R u101 Z2313 101)⟩,(R u121 Z2931 121)⟩,⟨⟨Z713,Z4420,Z713,Z713⟩,⟨Z1541,(R Z5670 u36 36),Z1541,Z1541⟩,⟨Z2445,Z7349,Z2445,Z2445⟩,(R u121 Z3149 121)⟩,⟨⟨(R u65 Z859 65),Z4624,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1799,Z5986,Z1799,Z1799⟩,⟨Z2639,Z7555,Z2639,Z2639⟩,Z3276⟩⟩,⟨⟨⟨(R (R (R (R Z167 u2 2) u8 8) u36 36) u132 132),Z3875,(R (R (R (R Z167 u2 2) u8 8) u36 36) u132 132),(R (R (R (R Z167 u2 2) u8 8) u36 36) u132 132)⟩,⟨(R u88 (R u72 Z1233 72) 88),Z5072,(R u88 (R u72 Z1233 72) 88),(R u88 (R u72 Z1233 72) 88)⟩,⟨(R u121 Z2100 121),Z6700,(R u121 Z2100 121),(R u121 Z2100 121)⟩,Z2847⟩,⟨⟨(R u44 Z583 44),Z4224,(R u44 Z583 44),(R u44 Z583 44)⟩,⟨(R u91 Z1427 91),Z5399,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2361,Z7093,Z2361,Z2361⟩,(R u57 Z2948 57)⟩,⟨⟨Z753,Z4480,Z753,Z753⟩,⟨(R u27 Z1560 27),Z5752,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2471,Z7394,Z2471,Z2471⟩,Z3188⟩,⟨⟨Z930,Z4670,Z930,Z930⟩,⟨(R (R Z1868 u98 98) u108 108),Z6138,(R (R Z1868 u98 98) u108 108),(R (R Z1868 u98 98) u108 108)⟩,⟨Z2665,(R Z7611 u85 85),Z2665,Z2665⟩,Z3301⟩⟩,⟨⟨⟨(R u88 (R u72 Z385 72) 88),Z4078,(R u88 (R u72 Z385 72) 88),(R u88 (R u72 Z385 72) 88)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5115,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2170,Z6797,Z2170,Z2170⟩,Z2870⟩,⟨⟨Z650,Z4290,Z650,Z650⟩,⟨(R Z1495 u85 85),(R (R Z5454 u22 22) u36 36),(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨Z2392,(R Z7132 u98 98),Z2392,Z2392⟩,(R u121 Z2980 121)⟩,⟨⟨Z778,Z4536,Z778,Z778⟩,⟨Z1622,(R Z5776 u36 36),Z1622,Z1622⟩,⟨Z2537,(R Z7449 u98 98),Z2537,Z2537⟩,Z3207⟩,⟨⟨Z1003,Z4712,Z1003,Z1003⟩,⟨(R u101 Z1897 101),(R (R Z6412 u85 85) u98 98),(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨Z2691,(R Z7736 u98 98),Z2691,Z2691⟩,Z3465⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3615,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u88 Z1034 88),(R Z4960 u22 22),(R u88 Z1034 88),(R u88 Z1034 88)⟩,⟨(R u37 Z1974 37),(R Z6554 u98 98),(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R (R (R Z2778 u22 22) u38 38) u182 182),(R Z7763 u98 98),(R (R (R Z2778 u22 22) u38 38) u182 182),(R (R (R Z2778 u22 22) u38 38) u182 182)⟩⟩,⟨⟨(R u10 Z478 10),Z4138,(R u10 Z478 10),(R u10 Z478 10)⟩,⟨(R u27 Z1377 27),Z5158,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u44 Z2239 44),(R Z6846 u98 98),(R u44 Z2239 44),(R u44 Z2239 44)⟩,(R u88 Z2898 88)⟩,⟨⟨(R u10 Z683 10),(R Z4360 u22 22),(R u10 Z683 10),(R u10 Z683 10)⟩,⟨Z1528,(R Z5507 u22 22),Z1528,Z1528⟩,⟨Z2433,Z7299,Z2433,Z2433⟩,(R Z3103 u108 108)⟩,⟨⟨(R u72 Z817 72),(R Z4584 u36 36),(R u72 Z817 72),(R u72 Z817 72)⟩,⟨(R u37 (R u1 Z1672 1) 37),Z5851,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R Z2591 u98 98),(R Z7523 u98 98),(R Z2591 u98 98),(R Z2591 u98 98)⟩,Z3263⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3832,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1173 u24 24),Z5029,(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨(R (R (R Z2036 u8 8) u36 36) u168 168),Z6614,(R (R (R Z2036 u8 8) u36 36) u168 168),(R (R (R Z2036 u8 8) u36 36) u168 168)⟩,⟨Z2804,Z7808,Z2804,Z2804⟩⟩,⟨⟨(R u91 Z554 91),Z4172,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u27 Z1395 27),Z5261,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u101 Z2322 101),Z7068,(R u101 Z2322 101),(R u101 Z2322 101)⟩,(R u121 Z2935 121)⟩,⟨⟨(R (R Z722 u70 70) u74 74),Z4436,(R (R Z722 u70 70) u74 74),(R (R Z722 u70 70) u74 74)⟩,⟨Z1545,(R Z5714 u36 36),Z1545,Z1545⟩,⟨Z2449,(R Z7357 u98 98),Z2449,Z2449⟩,Z3160⟩,⟨⟨(R (R (R Z904 u2 2) u22 22) u146 146),Z4640,(R (R (R Z904 u2 2) u22 22) u146 146),(R (R (R Z904 u2 2) u22 22) u146 146)⟩,⟨Z1812,(R Z5992 u98 98),Z1812,Z1812⟩,⟨Z2645,(R Z7587 u85 85),Z2645,Z2645⟩,Z3280⟩⟩,⟨⟨⟨Z191,Z3881,Z191,Z191⟩,⟨(R u88 Z1238 88),Z5082,(R u88 Z1238 88),(R u88 Z1238 88)⟩,⟨Z2117,Z6765,Z2117,Z2117⟩,Z2853⟩,⟨⟨(R (R Z614 u74 74) u108 108),Z4240,(R (R Z614 u74 74) u108 108),(R (R Z614 u74 74) u108 108)⟩,⟨Z1446,Z5408,Z1446,Z1446⟩,⟨Z2369,(R Z7099 u85 85),Z2369,Z2369⟩,(R u57 Z2952 57)⟩,⟨⟨Z761,Z4500,Z761,Z761⟩,⟨(R u27 Z1571 27),(R Z5760 u36 36),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2481,Z7405,Z2481,Z2481⟩,Z3195⟩,⟨⟨Z934,Z4680,Z934,Z934⟩,⟨(R u37 Z1880 37),(R Z6256 u98 98),(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2677,(R Z7691 u98 98),Z2677,Z2677⟩,Z3306⟩⟩,⟨⟨⟨(R u88 (R u72 Z396 72) 88),Z4092,(R u88 (R u72 Z396 72) 88),(R u88 (R u72 Z396 72) 88)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5127,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2207,Z6803,Z2207,Z2207⟩,(R Z2881 u24 24)⟩,⟨⟨Z666,Z4304,Z666,Z666⟩,⟨Z1500,(R (R Z5465 u22 22) u36 36),Z1500,Z1500⟩,⟨(R Z2404 u175 175),(R Z7136 u98 98),(R Z2404 u175 175),(R Z2404 u175 175)⟩,(R u57 (R u27 Z3003 27) 57)⟩,⟨⟨Z784,Z4544,Z784,Z784⟩,⟨(R Z1631 u24 24),(R Z5782 u36 36),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨Z2552,Z7453,Z2552,Z2552⟩,Z3211⟩,⟨⟨(R Z1011 u24 24),Z4724,(R Z1011 u24 24),(R Z1011 u24 24)⟩,⟨(R u101 Z1902 101),(R Z6493 u98 98),(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨Z2695,(R Z7740 u98 98),Z2695,Z2695⟩,Z3512⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28536 ok28536)
