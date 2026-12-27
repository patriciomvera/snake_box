import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1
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
private def s24019 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1026927928028200990) (lf 57349) (lf 57349)) (node (lf 1369129474381430824) (lf 1062952874139287612) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 16711852233) (lf 8781713136357328388164) (lf 16711852233) (lf 16711852233)) (lf 17114816731)) (node (node (lf 14295670941) (lf 131954280783936) (lf 14295670941) (lf 14295670941)) (node (lf 12953526441) (lf 7231970431693979353102) (lf 12953526441) (lf 12953526441)) (lf 9371954918371161194702) (lf 3244303)) (node (node (lf 1548445) (lf 1116991673299042356) (lf 1548445) (lf 1548445)) (node (lf 17114325167) (lf 891797397205205018) (lf 17114325167) (lf 17114325167)) (lf 16712081637) (lf 3227975)) (node (node (lf 123708011454609) (lf 720654009127665678) (lf 123708011454609) (lf 123708011454609)) (node (lf 15906480325) (lf 8117459201921619902512) (lf 15906480325) (lf 15906480325)) (lf 9372022478413690945710) (lf 3473785))) (node (node (node (lf 2617368583) (lf 1116999921246863400) (lf 2617368583) (lf 2617368583)) (node (lf 483379) (lf 1062957272185798724) (lf 483379) (lf 483379)) (node (lf 8255152219) (lf 1071978764487606352) (lf 8255152219) (lf 8255152219)) (lf 139105067180253)) (node (node (lf 14429708439) (lf 1008922877850550356) (lf 14429708439) (lf 14429708439)) (node (lf 9224227824150620029082) (lf 8117459183229922230286) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 70925010214945) (lf 3178785)) (node (node (lf 88521357615255) (lf 9297870667660967264284) (lf 88521357615255) (lf 88521357615255)) (node (lf 869298094524989600) (lf 8707655924293503942688) (lf 869298094524989600) (lf 869298094524989600)) (lf 1925227) (lf 3359063)) (node (node (lf 11745435815) (lf 1071955127135223822) (lf 11745435815) (lf 11745435815)) (node (lf 184724396580936) (lf 8781713125362212110384) (lf 184724396580936) (lf 184724396580936)) (lf 8389599349) (lf 13087408172))) (node (node (node (lf 1278096) (lf 878300895061114926) (lf 1278096) (lf 1278096)) (node (lf 16443220149) (lf 12013535312) (lf 16443220149) (lf 16443220149)) (lf 1810525) (lf 69827243663455)) (node (node (lf 85232590957989897477251082) (lf 131956429316192) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 95509714830349899516968988) (lf 1062927585975828494) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (lf 1603345246266892386) (lf 3375413)) (node (node (lf 7010483411371519295630) (lf 131954817695788) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 1026937276696404162) (lf 882793496485330976) (lf 1026937276696404162) (lf 1026937276696404162)) (lf 68726792478821) (lf 3342687)) (node (node (lf 15704998062) (lf 1071944680231256096) (lf 15704998062) (lf 15704998062)) (node (lf 1745107) (lf 990895278289190972) (lf 1745107) (lf 1745107)) (lf 16980549813) (lf 878287699444989976))) (node (node (node (lf 927837191354310790) (lf 1144021519816441908) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 9076653869361316282518) (lf 6936696425724523053070) (lf 9076653869361316282518) (lf 9076653869361316282518)) (lf 9298167940976811278492) (lf 70926889590849)) (node (node (lf 10478164998020239958042) (lf 139654084452478) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 4362592315) (lf 8781442897289941483546) (lf 4362592315) (lf 4362592315)) (lf 13208400242012121219110) (lf 3195197)) (node (node (lf 106113677910173) (lf 1135039060378615872) (lf 106113677910173) (lf 106113677910173)) (node (lf 1646791) (lf 1062937481580478496) (lf 1646791) (lf 1646791)) (lf 1135039063399366860) (lf 3342701)) (node (node (lf 131403519221903) (lf 1062947930162167856) (lf 131403519221903) (lf 131403519221903)) (node (lf 14967038103) (lf 8191246189211708604484) (lf 14967038103) (lf 14967038103)) (lf 1693419988264583224) (lf 878300893853155356)))) (node (node (node (node (lf 548871) (lf 1144021518340046878) (lf 548871) (lf 548871)) (node (lf 132503030849705) (lf 103362683920444) (lf 132503030849705) (lf 132503030849705)) (node (lf 15101141145) (lf 1062958370958999622) (lf 15101141145) (lf 15101141145)) (lf 2072701)) (node (node (lf 116560313417874) (lf 1144021520621748288) (lf 116560313417874) (lf 116560313417874)) (node (lf 9150449853405299277976) (lf 8191201123528620867598) (lf 9150449853405299277976) (lf 9150449853405299277976)) (lf 9371954918370892693662) (lf 3375385)) (node (node (lf 18144022454295) (lf 1008916277358231624) (lf 18144022454295) (lf 18144022454295)) (node (lf 70922862567473) (lf 1071941381092147226) (lf 70922862567473) (lf 70922862567473)) (lf 16711983273) (lf 3260747)) (node (node (lf 8265006124671490523280) (lf 792711603165724686) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 1941709) (lf 990888681219424304) (lf 1941709) (lf 1941709)) (lf 132507124990128) (lf 3219847))) (node (node (node (lf 13355835527) (lf 107215269134380) (lf 13355835527) (lf 13355835527)) (node (lf 1532083) (lf 135802974240838) (lf 1532083) (lf 1532083)) (node (lf 6107586587) (lf 130850474541136) (lf 6107586587) (lf 6107586587)) (lf 139104664527037)) (node (node (lf 2214797335) (lf 1135023667417153620) (lf 2214797335) (lf 2214797335)) (node (lf 68723839311931) (lf 891790800135438350) (lf 68723839311931) (lf 68723839311931)) (lf 15101304993) (lf 3326241)) (node (node (lf 88521357582479) (lf 8264925057125391384604) (lf 88521357582479) (lf 88521357582479)) (node (lf 811075) (lf 7305757417884556427296) (lf 811075) (lf 811075)) (lf 7449960547) (lf 3490135)) (node (node (lf 1035923583082487942) (lf 135800021450778) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 14698569875) (lf 882808886426894396) (lf 14698569875) (lf 14698569875)) (lf 8389566565) (lf 107215269789760))) (node (node (node (lf 1171471) (lf 1008913530592428078) (lf 1171471) (lf 1171471)) (node (lf 1515699) (lf 1071986465699643500) (lf 1515699) (lf 1515699)) (lf 68725718556701) (lf 1148555360443678942)) (node (node (lf 120409073885339) (lf 1035953271707844708) (lf 120409073885339) (lf 120409073885339)) (node (lf 103916399665309) (lf 7305631313796454940698) (lf 103916399665309) (lf 103916399665309)) (lf 15906676963) (lf 3522869)) (node (node (lf 8191210140627843072142) (lf 8264979113515059462196) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 12027736542807803314182) (lf 8781541979780278698016) (lf 12027736542807803314182) (lf 12027736542807803314182)) (lf 1639378441399517284) (lf 3457381)) (node (node (lf 1433647) (lf 846773494955343920) (lf 1433647) (lf 1433647)) (node (lf 1745093) (lf 103362683600956) (lf 1745093) (lf 1745093)) (lf 9298276040562678857908) (lf 878300893584719896))) (node (node (node (lf 96767761850510) (lf 1008913531397734458) (lf 96767761850510) (lf 96767761850510)) (node (lf 3825639449) (lf 8117288046444081840142) (lf 3825639449) (lf 3825639449)) (lf 53332690001951) (lf 3195139)) (node (node (lf 121506840682651) (lf 810731505474502680) (lf 121506840682651) (lf 121506840682651)) (node (lf 4228341807) (lf 846761397710192666) (lf 4228341807) (lf 4228341807)) (lf 15504007367) (lf 3350935)) (node (node (lf 123705863954585) (lf 1135039060915486792) (lf 123705863954585) (lf 123705863954585)) (node (lf 1695949) (lf 8117414165925346115632) (lf 1695949) (lf 1695949)) (lf 69826438291503) (lf 3309935)) (node (node (lf 16040583343) (lf 98418102894640) (lf 16040583343) (lf 16040583343)) (node (lf 9076798001593970114710) (lf 990899676335702084) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 8523849851) (lf 963877533110681628)))) (node (node (node (node (lf 1597575) (lf 900827139132686376) (lf 1597575) (lf 1597575)) (node (lf 106114751733905) (lf 891820486345408580) (lf 106114751733905) (lf 106114751733905)) (node (lf 1008923978503880856) (lf 8781641079862801956934) (lf 1008923978503880856) (lf 1008923978503880856)) (lf 70926889558125)) (node (node (lf 5838675991) (lf 1008916280780783688) (lf 5838675991) (lf 5838675991)) (node (lf 94905178124558541550665754) (lf 7305793436785970806798) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 70925010329693) (lf 3522841)) (node (node (lf 18144022421519) (lf 138554572406908) (lf 18144022421519) (lf 18144022421519)) (node (lf 96718788228421268288241712) (lf 8707863086577828479002) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (lf 16174882985) (lf 3244369)) (node (node (lf 1867944) (lf 846754803257671694) (lf 1867944) (lf 1867944)) (node (lf 16040845519) (lf 96765613834288) (lf 16040845519) (lf 16040845519)) (lf 111830139851395718072385586) (lf 3383707))) (node (node (node (lf 4899282969) (lf 123158389325868) (lf 4899282969) (lf 4899282969)) (node (lf 11363716799950966136882) (lf 120952453726259) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 16846135515) (lf 8781713149551467921500) (lf 16846135515) (lf 16846135515)) (lf 1139548161054703804)) (node (node (lf 1253527) (lf 131955758227542) (lf 1253527) (lf 1253527)) (node (lf 68723570860061) (lf 1071934784022380558) (lf 68723570860061) (lf 68723570860061)) (lf 6778806307) (lf 3424553)) (node (node (lf 122608365609119) (lf 8265042151815214858270) (lf 122608365609119) (lf 122608365609119)) (node (lf 1859779) (lf 8781496943784004911136) (lf 1859779) (lf 1859779)) (lf 16846266603) (lf 3244381)) (node (node (lf 1333096279248805926) (lf 882793492458659872) (lf 1333096279248805926) (lf 1333096279248805926)) (node (lf 64327672045637) (lf 8781532987974186729532) (lf 64327672045637) (lf 64327672045637)) (lf 7852564533) (lf 123158389719136))) (node (node (node (lf 9961448981879698046982) (lf 1144021519413788718) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 2023609) (lf 6936669404126758780942) (lf 2023609) (lf 2023609)) (lf 12839492372788973043740) (lf 9408965512754617893054)) (node (node (lf 981886983952629915) (lf 1144039662764933220) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 139101174472885) (lf 8781370839695903424538) (lf 139101174472885) (lf 139101174472885)) (lf 1941733) (lf 3473719)) (node (node (lf 53328528793625) (lf 8265006138411358617658) (lf 53328528793625) (lf 53328528793625)) (node (lf 8486466154191170060422) (lf 1062937480238071840) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 1639378441399468076) (lf 3457383)) (node (node (lf 61027123585039) (lf 891809487940640816) (lf 61027123585039) (lf 61027123585039)) (node (lf 52232641372183) (lf 8707863105269526151228) (lf 52232641372183) (lf 52232641372183)) (lf 974951) (lf 1008913529116033048))) (node (node (node (lf 1237139) (lf 1135014320964337722) (lf 1237139) (lf 1237139)) (node (lf 8120705081) (lf 7231916388498450808846) (lf 8120705081) (lf 8120705081)) (lf 12913288357932669026390) (lf 3547567)) (node (node (lf 14832345243) (lf 810734804009386014) (lf 14832345243) (lf 14832345243)) (node (lf 12953575611) (lf 7305793443383040573466) (lf 12953575611) (lf 12953575611)) (lf 9076870067985174806694) (lf 3178821)) (node (node (lf 88521223381137) (lf 1135039062526099552) (lf 88521223381137) (lf 88521223381137)) (node (lf 1695939) (lf 7305793455477668479024) (lf 1695939) (lf 1695939)) (lf 1648386740300070958) (lf 3473779)) (node (node (lf 8781505959783715618958) (lf 103359462211635) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14430150809) (lf 107760730112068) (lf 14430150809) (lf 14430150809)) (lf 8523833435) (lf 1116999920441557020)))) (node (node (node (node (lf 1105927) (lf 1026927928699289640) (lf 1105927) (lf 1105927)) (node (lf 1080961229026295952) (lf 1112510067393658948) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 1117015867118911640) (lf 1062970465587003472) (lf 1117015867118911640) (lf 1117015867118911640)) (lf 68727329366109)) (node (node (lf 10268893319) (lf 1117002671837872200) (lf 10268893319) (lf 10268893319)) (node (lf 138001394393243) (lf 8707745986390446866446) (lf 138001394393243) (lf 138001394393243)) (lf 70925010329633) (lf 3326235)) (node (node (lf 34636696870927) (lf 1080987066072563736) (lf 34636696870927) (lf 34636696870927)) (node (lf 869299194305118384) (lf 7231916398394055458848) (lf 869299194305118384) (lf 869299194305118384)) (lf 1080990369708572840) (lf 3375445)) (node (node (lf 1368103) (lf 135799216144398) (lf 1368103) (lf 1368103)) (node (lf 184724396580936) (lf 990888683635441712) (lf 184724396580936) (lf 184724396580936)) (lf 2056403) (lf 107212853870620))) (node (node (node (lf 1188989886728962052) (lf 16107724844) (lf 1188989886728962052) (lf 1188989886728962052)) (node (lf 1515701) (lf 129754385449040) (lf 1515701) (lf 1515701)) (lf 14967070875) (lf 1139544861982818492)) (node (node (lf 12416458905) (lf 1026943873429831776) (lf 12416458905) (lf 12416458905)) (node (lf 68723570810925) (lf 990869991937769486) (lf 68723570810925) (lf 68723570810925)) (lf 1876069) (lf 3178801)) (node (node (lf 122606218076303) (lf 1008905279020367916) (lf 122606218076303) (lf 122606218076303)) (node (lf 11953940559313576148996) (lf 8117450185926272122912) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 1958123) (lf 3162463)) (node (node (lf 1515689) (lf 135800424103968) (lf 1515689) (lf 1515689)) (node (lf 1531287650685304900) (lf 8191246184813662093372) (lf 1531287650685304900) (lf 1531287650685304900)) (lf 16712114389) (lf 16107724944))) (node (node (node (lf 113811198713999) (lf 1026927929504596020) (lf 113811198713999) (lf 113811198713999)) (node (lf 1564839) (lf 8117261024846317568014) (lf 1564839) (lf 1564839)) (lf 139103322218653) (lf 70927023808609)) (node (node (lf 33537319477275) (lf 1144040762276560998) (lf 33537319477275) (lf 33537319477275)) (node (lf 1135012671898730652) (lf 792718202181648410) (lf 1135012671898730652) (lf 1135012671898730652)) (lf 1892455) (lf 3391803)) (node (node (lf 10625756967207516225564) (lf 1080987068756918336) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 4899528773) (lf 8707854082677108604960) (lf 4899528773) (lf 4899528773)) (lf 1135039063399416036) (lf 3195245)) (node (node (lf 11879702671) (lf 135801497845808) (lf 11879702671) (lf 11879702671)) (node (lf 12618104422856248573974) (lf 1062952874743267388) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 2023655) (lf 1135014318682636312))) (node (node (node (lf 14161240211) (lf 963877535526600768) (lf 14161240211) (lf 14161240211)) (node (lf 12953526453) (lf 8191147080333092323342) (lf 12953526453) (lf 12953526453)) (lf 140202833862871) (lf 3227913)) (node (node (lf 14832378013) (lf 837768496401563700) (lf 14832378013) (lf 14832378013)) (node (lf 12819325103) (lf 8707745992987516633114) (lf 12819325103) (lf 12819325103)) (lf 16175128777) (lf 3293509)) (node (node (lf 123708011454621) (lf 1144052859924365436) (lf 123708011454621) (lf 123708011454621)) (node (lf 1925315) (lf 8707746005082144538672) (lf 1925315) (lf 1925315)) (lf 140203773452463) (lf 3375481)) (node (node (lf 35737416622121) (lf 999902483382517820) (lf 35737416622121) (lf 35737416622121)) (node (lf 16711868569) (lf 990899678751719492) (lf 16711868569) (lf 16711868569)) (lf 16980599019) (lf 878307491057238046))))) (node (node (node (node (node (lf 90117) (lf 131954482855966) (lf 90117) (lf 90117)) (node (lf 1369129474381414440) (lf 1112518862949941308) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 14295834777) (lf 1062957272789778500) (lf 14295834777) (lf 14295834777)) (lf 17114816699)) (node (node (lf 98966516727954) (lf 131954483134528) (lf 98966516727954) (lf 98966516727954)) (node (lf 12953526425) (lf 7305757407988951777294) (lf 12953526425) (lf 12953526425)) (lf 8265145767599913156766) (lf 3260687)) (node (node (lf 1810589) (lf 1144013271063314484) (lf 1810589) (lf 1810589)) (node (lf 17114325151) (lf 990876586591518746) (lf 17114325151) (lf 17114325151)) (lf 16175112393) (lf 3162443)) (node (node (lf 7084274890716363292816) (lf 806232303759261710) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 1679557) (lf 8707755012281399296048) (lf 1679557) (lf 1679557)) (lf 16175194349) (lf 3506553))) (node (node (node (lf 4764852231) (lf 1135014319756378152) (lf 4764852231) (lf 4764852231)) (node (lf 417827) (lf 1112518863486812228) (lf 417827) (lf 417827)) (node (lf 6241869851) (lf 122054381387856) (lf 6241869851) (lf 6241869851)) (lf 139105067180221)) (node (node (lf 14429642887) (lf 1035944475614822484) (lf 14429642887) (lf 14429642887)) (node (lf 1548349) (lf 8191246159524894654478) (lf 1548349) (lf 1548349)) (lf 15101321437) (lf 3211553)) (node (node (lf 88521357615247) (lf 1008892084880769052) (lf 88521357615247) (lf 88521357615247)) (node (lf 565315) (lf 8781442900588476366880) (lf 565315) (lf 565315)) (lf 7449976939) (lf 3408215)) (node (node (lf 15503532199) (lf 1112519959374577678) (lf 15503532199) (lf 15503532199)) (node (lf 1728595) (lf 1062946277673500720) (lf 1728595) (lf 1728595)) (lf 8121131109) (lf 107214061830190))) (node (node (node (lf 13691486352) (lf 878307492130979886) (lf 13691486352) (lf 13691486352)) (node (lf 2007221) (lf 16576938064) (lf 2007221) (lf 2007221)) (lf 68725718605909) (lf 115457138711704186634747966)) (node (node (lf 85232590957988797898440714) (lf 1117015865977405536) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 106115557187765) (lf 6493974574551758274586) (lf 106115557187765) (lf 106115557187765)) (lf 1603345245797105732) (lf 3391797)) (node (node (lf 8191075032088930599054) (lf 138554572242988) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 1630279) (lf 891800692518862880) (lf 1630279) (lf 1630279)) (lf 59930565189677) (lf 3514795)) (node (node (lf 1917114) (lf 1112519960582537248) (lf 1917114) (lf 1917114)) (node (lf 14832804051) (lf 999902477678149692) (lf 14832804051) (lf 14832804051)) (lf 16443547861) (lf 878294296514854936))) (node (node (node (lf 10805715087) (lf 878307492936286266) (lf 10805715087) (lf 10805715087)) (node (lf 1515577) (lf 7231844330904412749838) (lf 1515577) (lf 1515577)) (lf 9298154428528259072156) (lf 70926889394241)) (node (node (lf 10805813403) (lf 1135043458626453624) (lf 10805813403) (lf 10805813403)) (node (lf 4362592303) (lf 792718205402873882) (lf 4362592303) (lf 4362592303)) (lf 13208400238163494748198) (lf 3277117)) (node (node (lf 123705863954589) (lf 1144046259633373248) (lf 123705863954589) (lf 123705863954589)) (node (lf 1646789) (lf 7231970450385677025328) (lf 1646789) (lf 1646789)) (lf 1957999) (lf 3162479)) (node (node (lf 11745419407) (lf 1062946277069520944) (lf 11745419407) (lf 11745419407)) (node (lf 14430036119) (lf 8707755023276515573828) (lf 14430036119) (lf 14430036119)) (lf 2040053) (lf 878304192388087836)))) (node (node (node (node (lf 548883) (lf 878300894658461736) (lf 548883) (lf 548883)) (node (lf 106114751783057) (lf 135802303545404) (lf 106114751783057) (lf 106114751783057)) (node (lf 16711950489) (lf 1071965570347958342) (lf 16711950489) (lf 16711950489)) (lf 70926889607277)) (node (node (lf 116560313417880) (lf 954873085252239432) (lf 116560313417880) (lf 116560313417880)) (node (lf 1531963) (lf 8707709957593427836942) (lf 1531963) (lf 1531963)) (lf 9371950412022486253726) (lf 3408153)) (node (node (lf 18144022454287) (lf 131954818285640) (lf 18144022454287) (lf 18144022454287)) (node (lf 70922862567457) (lf 84670985928730) (lf 70922862567457) (lf 70922862567457)) (lf 15369576617) (lf 3342667)) (node (node (lf 1306097771362959395) (lf 806241099852414990) (lf 1306097771362959395) (lf 1306097771362959395)) (node (lf 14966972615) (lf 999895880608383024) (lf 14966972615) (lf 14966972615)) (lf 1007733) (lf 3375485))) (node (node (node (lf 13355901063) (lf 109955994976267) (lf 13355901063) (lf 13355901063)) (node (lf 1466515) (lf 1112510067527876678) (lf 1466515) (lf 1466515)) (node (lf 8255135771) (lf 8707863122861712195676) (lf 8255135771) (lf 8255135771)) (lf 139104664395965)) (node (node (lf 3825475609) (lf 1144030866671910996) (lf 3825475609) (lf 3825475609)) (node (lf 33539064504365) (lf 990869989521752078) (lf 33539064504365) (lf 33539064504365)) (lf 123709958095008) (lf 3391779)) (node (node (lf 122606352326807) (lf 9298023790048298139676) (lf 122606352326807) (lf 122606352326807)) (node (lf 1614019) (lf 846764696245076000) (lf 1614019) (lf 1614019)) (lf 8255299691) (lf 3539287)) (node (node (lf 1384489) (lf 84670985691162) (lf 1384489) (lf 1384489)) (node (lf 8043744303020015894674) (lf 8117450201319434911804) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 8389566549) (lf 109964250185800))) (node (node (node (lf 1215988393071165446) (lf 131954482987054) (lf 1215988393071165446) (lf 1215988393071165446)) (node (lf 1564857) (lf 129754385612908) (lf 1564857) (lf 1564857)) (lf 12839492374438441861204) (lf 1148555360443678910)) (node (node (lf 102815008776339) (lf 131956697751652) (lf 102815008776339) (lf 102815008776339)) (node (lf 139100906021045) (lf 720660608143589402) (lf 139100906021045) (lf 139100906021045)) (lf 15369789637) (lf 3359031)) (node (node (lf 1318945) (lf 8265006135112823734324) (lf 1318945) (lf 1318945)) (node (lf 8486466157489772093634) (lf 891800695740088352) (lf 8486466157489772093634) (lf 8486466157489772093634)) (lf 1639370194860933164) (lf 3539301)) (node (node (lf 61027123601455) (lf 1112492473865175088) (lf 61027123601455) (lf 61027123601455)) (node (lf 2007253) (lf 8191345264005464424508) (lf 2007253) (lf 2007253)) (lf 2023543) (lf 878307490654584856))) (node (node (node (lf 1204243) (lf 1026927929907249210) (lf 1204243) (lf 1204243)) (node (lf 8120639541) (lf 8707583856803861233678) (lf 8120639541) (lf 8120639541)) (lf 69825498701855) (lf 3326211)) (node (node (lf 1286299) (lf 864776900026302492) (lf 1286299) (lf 1286299)) (node (lf 4228341791) (lf 8191201130125690634266) (lf 4228341791) (lf 4228341791)) (lf 16040911047) (lf 3375425)) (node (node (lf 106113677910161) (lf 1080987070099095636) (lf 106113677910161) (lf 106113677910161)) (node (lf 1679555) (lf 8191201142220318539824) (lf 1679555) (lf 1679555)) (lf 1648386740300103782) (lf 3482023)) (node (node (lf 16040452239) (lf 96765614153776) (lf 16040452239) (lf 16040452239)) (node (lf 15101255893) (lf 999906875724660804) (lf 15101255893) (lf 15101255893)) (lf 8389615723) (lf 1008913529384468508)))) (node (node (node (node (lf 1597587) (lf 954870334661230632) (lf 1597587) (lf 1597587)) (node (lf 132504104607913) (lf 1112497972765573188) (lf 132504104607913) (lf 132504104607913)) (node (lf 1117015867253227672) (lf 990900778263347270) (lf 1117015867253227672) (lf 1117015867253227672)) (lf 70926889492573)) (node (node (lf 5838725143) (lf 1026930679290298440) (lf 5838725143) (lf 5838725143)) (node (lf 12819341499) (lf 882783597659455502) (lf 12819341499) (lf 12819341499)) (lf 53332690051105) (lf 3162395)) (node (node (lf 34636831121423) (lf 9297861658262689251352) (lf 34636831121423) (lf 34636831121423)) (node (lf 106115691323553) (lf 8781713113267584204826) (lf 106115691323553) (lf 106115691323553)) (lf 16711753897) (lf 3260753)) (node (node (lf 15302295720) (lf 882783596854009870) (lf 15302295720) (lf 15302295720)) (node (lf 14966972559) (lf 8191345257408394657840) (lf 14966972559) (lf 14966972559)) (lf 2056437) (lf 3441023))) (node (node (node (lf 1188989885655072772) (lf 125357412614188) (lf 1188989885655072772) (lf 1188989885655072772)) (node (lf 1387172460663054386) (lf 120958292295760) (lf 1387172460663054386) (lf 1387172460663054386)) (node (lf 14832853147) (lf 1062970466929311836) (lf 14832853147) (lf 14832853147)) (lf 1139548161054572732)) (node (node (lf 12416458905) (lf 1117010368419266646) (lf 12416458905) (lf 12416458905)) (node (lf 35738221977645) (lf 78073916162062) (lf 35738221977645) (lf 35738221977645)) (lf 7181492323) (lf 3457321)) (node (node (lf 87421577519247) (lf 1080987066475216926) (lf 87421577519247) (lf 87421577519247)) (node (lf 1613893) (lf 846764699466301472) (lf 1613893) (lf 1613893)) (lf 1941739) (lf 3277149)) (node (node (lf 1384615) (lf 882793495881351200) (lf 1384615) (lf 1384615)) (node (lf 12544308438262509879364) (lf 882808889648119868) (lf 12544308438262509879364) (lf 12544308438262509879364)) (lf 7852433461) (lf 126456924602470))) (node (node (node (lf 87420906365063) (lf 878307492533633076) (lf 87420906365063) (lf 87420906365063)) (node (lf 1564851) (lf 7231817309306648477710) (lf 1564851) (lf 1564851)) (lf 12839492374438441811996) (lf 70927023841401)) (node (node (lf 981886983818403986) (lf 131956831969382) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 139101174472861) (lf 6936768489915630878746) (lf 139101174472861) (lf 139101174472861)) (lf 2007269) (lf 3506487)) (node (node (lf 53328528777241) (lf 1080987068354265146) (lf 53328528777241) (lf 53328528777241)) (node (lf 8486466157489704943750) (lf 1071944679627030560) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 139104396091627) (lf 3506535)) (node (node (lf 91277957943850287122137102) (lf 891811144321777712) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 12618104422856248672326) (lf 8781650081564498575420) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 974935) (lf 1026927927625547800))) (node (node (node (lf 1269907) (lf 1144021520219095098) (lf 1269907) (lf 1269907)) (node (lf 3825541145) (lf 7305703364793423233038) (lf 3825541145) (lf 3825541145)) (lf 12913153249393756520478) (lf 3383707)) (node (node (lf 121508719730843) (lf 1008893187614048286) (lf 121508719730843) (lf 121508719730843)) (node (lf 12953575599) (lf 882790194729222170) (lf 12953575599) (lf 12953575599)) (lf 16175128805) (lf 3195205)) (node (node (lf 106113677893785) (lf 1144046261780856928) (lf 106113677893785) (lf 106113677893785)) (node (lf 1794255) (lf 882802289357127728) (lf 1794255) (lf 1794255)) (lf 140203907735783) (lf 3506547)) (node (node (lf 1450033) (lf 103366106153020) (lf 1450033) (lf 1450033)) (node (lf 15101255881) (lf 8191345268403510935620) (lf 15101255881) (lf 15101255881)) (lf 8523833403) (lf 1135014318951071772)))) (node (node (node (node (lf 122887) (lf 1035935127954047016) (lf 122887) (lf 122887)) (node (lf 1080969475564880016) (lf 1112511166905303108) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 1794139) (lf 1071977664975962192) (lf 1794139) (lf 1794139)) (lf 68726792364093)) (node (node (lf 10671546515) (lf 1135017070347386952) (lf 10671546515) (lf 10671546515)) (node (lf 12819325083) (lf 8781532962685419290638) (lf 12819325083) (lf 12819325083)) (lf 70925010313297) (lf 3490077)) (node (node (lf 52228882915343) (lf 1135039057694261272) (lf 52228882915343) (lf 52228882915343)) (node (lf 869299194305118368) (lf 792721500716531744) (lf 869299194305118368) (lf 869299194305118368)) (lf 1117019166727536808) (lf 3391829)) (node (node (lf 3154452519) (lf 1062927584633184270) (lf 3154452519) (lf 3154452519)) (node (lf 184724396580936) (lf 8707863098672456384560) (lf 184724396580936) (lf 184724396580936)) (lf 2056371) (lf 107212988088350))) (node (node (node (lf 122891) (lf 136352529055788) (lf 122891) (lf 122891)) (node (lf 16443187381) (lf 135805524607056) (lf 16443187381) (lf 16443187381)) (lf 14698569883) (lf 2089087)) (node (node (lf 1269787) (lf 1035951072684589152) (lf 1269787) (lf 1269787)) (node (lf 68723570810909) (lf 8707863079980758712334) (lf 68723570810909) (lf 68723570810909)) (lf 59930162520133) (lf 3211569)) (node (node (lf 122608365592731) (lf 1008908577555300396) (lf 122608365592731) (lf 122608365592731)) (node (lf 11953940565910645915652) (lf 8191237162221244547104) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 1925347) (lf 3211615)) (node (node (lf 12416589993) (lf 1062947929088426016) (lf 12416589993) (lf 12416589993)) (node (lf 1531287651155091524) (lf 8707755018878469062716) (lf 1531287651155091524) (lf 1531287651155091524)) (lf 16712114357) (lf 136352529252472))) (node (node (node (lf 927828394321764486) (lf 131954483036212) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 1564823) (lf 8707556835206096961550) (lf 1564823) (lf 1564823)) (lf 139103053717661) (lf 70927023808577)) (node (node (lf 51129505521691) (lf 136355549569144) (lf 51129505521691) (lf 51129505521691)) (node (lf 1135011022429913244) (lf 8117360110635189665818) (lf 1135011022429913244) (lf 1135011022429913244)) (lf 61029808365639) (lf 3440955)) (node (node (lf 10625756967207516225560) (lf 9298167925027583557696) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 5436416071) (lf 8781641058972081029152) (lf 5436416071) (lf 5436416071)) (lf 1080994218402152652) (lf 3244397)) (node (node (lf 16040468655) (lf 990890336124108848) (lf 16040468655) (lf 16040468655)) (node (lf 14967038163) (lf 1071960073998024764) (lf 14967038163) (lf 14967038163)) (lf 2023639) (lf 1144021517937393688))) (node (node (node (lf 12147990675) (lf 1008913531800387648) (lf 12147990675) (lf 12147990675)) (node (lf 12416622761) (lf 8707655914397899292686) (lf 12416622761) (lf 12416622761)) (lf 140202833862815) (lf 3326217)) (node (node (lf 12684894365) (lf 864790094165835828) (lf 12684894365) (lf 12684894365)) (node (lf 12819325087) (lf 8781532969282489057306) (lf 12819325087) (lf 12819325087)) (lf 16175128745) (lf 3342661)) (node (node (lf 106113677861009) (lf 98418102820912) (lf 106113677861009) (lf 106113677861009)) (node (lf 1925339) (lf 8781532981377116962864) (lf 1925339) (lf 1925339)) (lf 9372026984762366017742) (lf 3408249)) (node (node (lf 35737416605737) (lf 1112511166368432188) (lf 35737416605737) (lf 35737416605737)) (node (lf 15101239497) (lf 8707863109667572662340) (lf 15101239497) (lf 15101239497)) (lf 16980599003) (lf 954870333990141982))))) (node (node (node (node (node (lf 90119) (lf 1116999920575774750) (lf 90119) (lf 90119)) (node (lf 106114751783081) (lf 103362683437107) (lf 106114751783081) (lf 106114751783081)) (node (lf 16711852185) (lf 990900775847329862) (lf 16711852185) (lf 16711852185)) (lf 16846119099)) (node (node (lf 116558702772370) (lf 1116999922857476160) (lf 116558702772370) (lf 116558702772370)) (node (lf 16711688377) (lf 846754800640425998) (lf 16711688377) (lf 16711688377)) (lf 9371954918371161194654) (lf 3293455)) (node (node (lf 14832607389) (lf 1135012668878323776) (lf 14832607389) (lf 14832607389)) (node (lf 1581121) (lf 999883785980477466) (lf 1581121) (lf 1581121)) (lf 16175112361) (lf 3195211)) (node (node (lf 8264866511433774596240) (lf 720654013691068430) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 15906611405) (lf 8781541988576371720240) (lf 15906611405) (lf 15906611405)) (lf 16175194289) (lf 3539321))) (node (node (node (lf 10134610055) (lf 1144021519011135528) (lf 10134610055) (lf 10134610055)) (node (lf 417811) (lf 1112519962998456388) (lf 417811) (lf 417811)) (node (lf 8255168603) (lf 1071986461069115472) (lf 8255168603) (lf 8255168603)) (lf 139105067049149)) (node (node (lf 7895918115861830975622) (lf 131955624009812) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 35738222026805) (lf 8707754993589701623822) (lf 35738222026805) (lf 35738222026805)) (lf 123710025212065) (lf 3244321)) (node (node (lf 105014166282395) (lf 131951864676380) (lf 105014166282395) (lf 105014166282395)) (node (lf 581699) (lf 792721503937757216) (lf 581699) (lf 581699)) (lf 7315742819) (lf 3424599)) (node (node (lf 11745419399) (lf 806241100657721370) (lf 11745419399) (lf 11745419399)) (node (lf 5839167571) (lf 1071953476928258096) (lf 5839167571) (lf 5839167571)) (lf 8121131093) (lf 107214464483380))) (node (node (node (lf 1671312) (lf 900827139535339566) (lf 1671312) (lf 1671312)) (node (lf 466983) (lf 1062970470351863900) (lf 466983) (lf 466983)) (lf 51133398294557) (lf 115457138711704186634616894)) (node (node (lf 85232590957989897410068490) (lf 1135030264486920288) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 106115557187741) (lf 6936696432321592819738) (lf 106115557187741) (lf 106115557187741)) (lf 15906676963) (lf 3473717)) (node (node (lf 8191210140627843104918) (lf 1080969475362652206) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 56630687899719) (lf 8117459193125526880288) (lf 56630687899719) (lf 56630687899719)) (lf 68726792478765) (lf 3375461)) (node (node (lf 15704998062) (lf 846773490995847216) (lf 15704998062) (lf 15704998062)) (node (lf 14832804037) (lf 1062952873400860732) (lf 14832804037) (lf 14832804037)) (lf 16443547829) (lf 107212584615960))) (node (node (node (lf 11879456911) (lf 900827140340645946) (lf 11879456911) (lf 11879456911)) (node (lf 4362543157) (lf 7305631307199385174030) (lf 4362543157) (lf 4362543157)) (lf 1826911) (lf 70926620958785)) (node (node (lf 10805813403) (lf 1144050657881211000) (lf 10805813403) (lf 10805813403)) (node (lf 4362592287) (lf 7231970438291049119770) (lf 4362592287) (lf 4362592287)) (lf 13208400242012120989734) (lf 3309885)) (node (node (lf 88521357598865) (lf 8486511190180933402696) (lf 88521357598865) (lf 88521357598865)) (node (lf 876635) (lf 7305757426680649449520) (lf 876635) (lf 876635)) (lf 69826438324327) (lf 3260783)) (node (node (lf 16040452263) (lf 1112518862144634928) (lf 16040452263) (lf 16040452263)) (node (lf 122609976631495) (lf 8781541999571487998020) (lf 122609976631495) (lf 122609976631495)) (lf 2039993) (lf 878307490923020316)))) (node (node (node (node (lf 77978150488493595035746308) (lf 878304193193394216) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 132504104607919) (lf 891820483057057843) (lf 132504104607919) (lf 132504104607919)) (node (lf 16711753881) (lf 108860241739846) (lf 16711753881) (lf 16711753881)) (lf 68727732019293)) (node (node (lf 1237015) (lf 963880284506996808) (lf 1237015) (lf 1237015)) (node (lf 67624059232283) (lf 8781496933888400261134) (lf 67624059232283) (lf 67624059232283)) (lf 1843297) (lf 3473689)) (node (node (lf 34636831121435) (lf 1135017066924834888) (lf 34636831121435) (lf 34636831121435)) (node (lf 70922862469153) (lf 8707854079378573721626) (lf 70922862469153) (lf 70922862469153)) (lf 16712081609) (lf 3178833)) (node (node (lf 15369412777) (lf 792711607729127438) (lf 15369412777) (lf 15369412777)) (node (lf 16040714439) (lf 1062946276331094064) (lf 16040714439) (lf 16040714439)) (lf 958547) (lf 3416479))) (node (node (node (lf 13356032135) (lf 109964249595948) (lf 13356032135) (lf 13356032135)) (node (lf 1482805) (lf 1112518863621029958) (lf 1482805) (lf 1482805)) (node (lf 14967087323) (lf 8781650099156684619868) (lf 14967087323) (lf 14967087323)) (lf 139104127525053)) (node (node (lf 1261038684137005078) (lf 1008923977362178134) (lf 1261038684137005078) (lf 1261038684137005078)) (node (lf 68723570860085) (lf 999877188910710798) (lf 68723570860085) (lf 68723570860085)) (lf 6913040483) (lf 3375401)) (node (node (lf 105014166282383) (lf 1008893184392396830) (lf 105014166282383) (lf 105014166282383)) (node (lf 1630403) (lf 8191201133424225517600) (lf 1630403) (lf 1630403)) (lf 16040960235) (lf 3178845)) (node (node (lf 3288670247) (lf 84670986248218) (lf 3288670247) (lf 3288670247)) (node (lf 1744981) (lf 8191237177614407335996) (lf 1744981) (lf 1744981)) (lf 8389566517) (lf 116561319952468))) (node (node (node (lf 1215997189164187654) (lf 1116999921649516590) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 1515687) (lf 5903651735997144842254) (lf 1515687) (lf 1515687)) (lf 12839366271999406669852) (lf 1148555360443547838)) (node (node (lf 837756402579759250) (lf 1117018065000661092) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 139100906021021) (lf 8117288053041151606810) (lf 139100906021021) (lf 139100906021021)) (lf 16443613413) (lf 3408183)) (node (node (lf 18144022470681) (lf 9298023803242437673012) (lf 18144022470681) (lf 18144022470681)) (node (lf 7896134315035445444742) (lf 990879885126402080) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 1639378441399517228) (lf 3359079)) (node (node (lf 61026184060943) (lf 882803945067020336) (lf 61026184060943) (lf 61026184060943)) (node (lf 1761367) (lf 8707854098070271393852) (lf 1761367) (lf 1761367)) (lf 991351) (lf 900827138058944536))) (node (node (node (lf 1812127763) (lf 131954483085370) (lf 1812127763) (lf 1812127763)) (node (lf 4362543145) (lf 720654014295048206) (lf 4362543145) (lf 4362543145)) (lf 69825364451359) (lf 3416479)) (node (node (lf 12684861595) (lf 1008892088102420508) (lf 12684861595) (lf 12684861595)) (node (lf 8523341883) (lf 8707709964190497603610) (lf 8523341883) (lf 8523341883)) (lf 15503777959) (lf 3440961)) (node (node (lf 123705863954577) (lf 1080987070233313366) (lf 123705863954577) (lf 123705863954577)) (node (lf 1794253) (lf 8707709976285125509168) (lf 1794253) (lf 1794253)) (lf 1648378493627318318) (lf 3359091)) (node (node (lf 131403384938639) (lf 882808889044140092) (lf 131403384938639) (lf 131403384938639)) (node (lf 14430150857) (lf 1062957271447371844) (lf 14430150857) (lf 14430150857)) (lf 8389615675) (lf 131951864864796)))) (node (node (node (node (lf 13020315782) (lf 963877533915988008) (lf 13020315782) (lf 13020315782)) (node (lf 132503030800529) (lf 107764152664132) (lf 132503030800529) (lf 132503030800529)) (node (lf 1117010369560772760) (lf 999907977518104646) (lf 1117010369560772760) (lf 1117010369560772760)) (lf 70926889492541)) (node (node (lf 10268893331) (lf 1035937878545055816) (lf 10268893331) (lf 10268893331)) (node (lf 12685107355) (lf 8117450176030667472910) (lf 12685107355) (lf 12685107355)) (lf 70925010329681) (lf 3195163)) (node (node (lf 52229017165839) (lf 131951596240920) (lf 52229017165839) (lf 52229017165839)) (node (lf 106115557105825) (lf 1062934183045595162) (lf 106115557105825) (lf 106115557105825)) (lf 1117024664420122824) (lf 3293521)) (node (node (lf 1867956) (lf 1112496869630050318) (lf 1867956) (lf 1867956)) (node (lf 16040714383) (lf 8707854091473201627184) (lf 16040714383) (lf 16040714383)) (lf 2007219) (lf 3539327))) (node (node (node (lf 1188989886728814596) (lf 16106487819) (lf 1188989886728814596) (lf 1188989886728814596)) (node (lf 12685090997) (lf 120954265763920) (lf 12685090997) (lf 12685090997)) (node (lf 14967070931) (lf 8781713150650979549278) (lf 14967070931) (lf 14967070931)) (lf 1139548160517701820)) (node (node (lf 1319065) (lf 1135024766928781398) (lf 1319065) (lf 1319065)) (node (lf 68723839311925) (lf 8707854072781503954958) (lf 68723839311925) (lf 68723839311925)) (lf 15504023779) (lf 3522857)) (node (node (lf 122606218076311) (lf 9371954882630858309662) (lf 122606218076311) (lf 122606218076311)) (node (lf 55531042054213) (lf 7305793446681575456800) (lf 55531042054213) (lf 55531042054213)) (lf 16040943843) (lf 3293533)) (node (node (lf 11879653543) (lf 1112496870838009888) (lf 11879653543) (lf 11879653543)) (node (lf 1531274456545771588) (lf 891816085681651772) (lf 1531274456545771588) (lf 1531274456545771588)) (lf 16980582645) (lf 16107307019))) (node (node (node (lf 96216999387271) (lf 900827139937992756) (lf 96216999387271) (lf 96216999387271)) (node (lf 1466535) (lf 7305604285601620901902) (lf 1466535) (lf 1466535)) (lf 139103322218709) (lf 70927023841377)) (node (node (lf 981886983952621714) (lf 1117019164512288870) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 139100905971869) (lf 7231916395095520575514) (lf 139100905971869) (lf 139100905971869)) (lf 1876165) (lf 3522871)) (node (node (lf 53330676293657) (lf 9298167921729048674362) (lf 53330676293657) (lf 53330676293657)) (node (lf 1646665) (lf 87969520812064) (lf 1646665) (lf 1646665)) (lf 139104396091621) (lf 3539303)) (node (node (lf 11879702695) (lf 891809491229130800) (lf 11879702695) (lf 11879702695)) (node (lf 12618104422856248672278) (lf 999902479959965756) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 2040055) (lf 131954482806808))) (node (node (node (lf 1728659) (lf 900827140743299136) (lf 1728659) (lf 1728659)) (node (lf 8120639529) (lf 792711605111881742) (lf 8120639529) (lf 8120639529)) (lf 12913288357932669026334) (lf 3178761)) (node (node (lf 1319069) (lf 109960827043884) (lf 1319069) (lf 1319069)) (node (lf 12953575583) (lf 8117450182627737239578) (lf 12953575583) (lf 12953575583)) (lf 16711999717) (lf 3227973)) (node (node (lf 106113677893777) (lf 1135043461646352504) (lf 106113677893777) (lf 106113677893777)) (node (lf 1925327) (lf 8117450194722365145136) (lf 1925327) (lf 1925327)) (lf 132507192058031) (lf 3539315)) (node (node (lf 26941189365801) (lf 103362079621180) (lf 26941189365801) (lf 26941189365801)) (node (lf 16711950551) (lf 8707854102468317904964) (lf 16711950551) (lf 16711950551)) (lf 8255266875) (lf 1144021518205829148)))) (node (node (node (node (lf 581639) (lf 131952670171176) (lf 581639) (lf 581639)) (node (lf 1466419) (lf 1062957271447273523) (lf 1466419) (lf 1466419)) (node (lf 6376104027) (lf 120954869743696) (lf 6376104027) (lf 6376104027)) (lf 114852675792889672658419772)) (node (node (lf 14429642899) (lf 1144024269602144328) (lf 14429642899) (lf 14429642899)) (node (lf 16845889723) (lf 882783600880680974) (lf 16845889723) (lf 16845889723)) (lf 53332555735073) (lf 3440927)) (node (node (lf 86441664369572614550798358) (lf 711654505984540700) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 869299194305052832) (lf 8117360113933724549152) (lf 869299194305052832) (lf 869299194305052832)) (lf 1117024664419893416) (lf 3473749)) (node (node (lf 6912548903) (lf 1062947927880466446) (lf 6912548903) (lf 6912548903)) (node (lf 22549241928) (lf 8781650074967428808752) (lf 22549241928) (lf 22549241928)) (lf 9224480056518695862450) (lf 107213659177000))) (node (node (node (lf 221195) (lf 138551552344108) (lf 221195) (lf 221195)) (node (lf 1548469) (lf 130853897093200) (lf 1548469) (lf 1548469)) (lf 16846119067) (lf 70927023726687)) (node (node (lf 32437673631771) (lf 131956428505099) (lf 32437673631771) (lf 32437673631771)) (node (lf 68723570745373) (lf 999877191192526862) (lf 68723570745373) (lf 68723570745373)) (lf 64328745918533) (lf 3309873)) (node (node (lf 122606218043535) (lf 1008911876090232876) (lf 122606218043535) (lf 122606218043535)) (node (lf 954875284611965122) (lf 8707745996286051516448) (lf 954875284611965122) (lf 954875284611965122)) (lf 2056427) (lf 3277151)) (node (node (lf 1523886) (lf 1112518861070893088) (lf 1523886) (lf 1523886)) (node (lf 14832804051) (lf 8781541995173441486908) (lf 14832804051) (lf 14832804051)) (lf 16980549861) (lf 138551552508028))) (node (node (node (lf 927837190414786694) (lf 1116999922052169780) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 2023615) (lf 693632416530776078) (lf 2023615) (lf 2023615)) (lf 9298167940976811344076) (lf 70927023611969)) (node (node (lf 51131384569883) (lf 138554572824700) (lf 51131384569883) (lf 51131384569883)) (node (lf 1135012671898681500) (lf 8191147086930162090010) (lf 1135012671898681500) (lf 1135012671898681500)) (lf 56631493189671) (lf 3506491)) (node (node (lf 10625756967207516209176) (lf 9371954901322555981888) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 5436416069) (lf 990879887542419488) (lf 5436416069) (lf 5436416069)) (lf 1135039063399416012) (lf 3260781)) (node (node (lf 97318524477583) (lf 999897535378866224) (lf 97318524477583) (lf 97318524477583)) (node (lf 14430134471) (lf 891820483728162884) (lf 14430134471) (lf 14430134471)) (lf 2039929) (lf 878288799225069596))) (node (node (node (lf 12147990681) (lf 1026927930309902400) (lf 12147990681) (lf 12147990681)) (node (lf 12416622745) (lf 8781442890692871716878) (lf 12416622745) (lf 12416622745)) (lf 140202699612375) (lf 3162383)) (node (node (lf 14832378013) (lf 900818891184865332) (lf 14832378013) (lf 14832378013)) (node (lf 17114325179) (lf 882790197950447642) (lf 17114325179) (lf 17114325179)) (lf 16711999689) (lf 3162439)) (node (node (lf 123705863905425) (lf 135805524607027) (lf 123705863905425) (lf 123705863905425)) (node (lf 1053962173398220994) (lf 882802292578353200) (lf 1053962173398220994) (lf 1053962173398220994)) (lf 8855513644349823500462) (lf 3424633)) (node (node (lf 1369121227842879528) (lf 1062952873400696883) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 16711950549) (lf 8781650085962545086532) (lf 16711950549) (lf 16711950549)) (lf 16980598971) (lf 963877533244899358))))) (node (node (node (node (node (lf 155655) (lf 1135014319085289502) (lf 155655) (lf 155655)) (node (lf 97318524493969) (lf 103366106546236) (lf 97318524493969) (lf 97318524493969)) (node (lf 16711950537) (lf 999907975236288582) (lf 16711950537) (lf 16711950537)) (lf 9372081034554964132026)) (node (node (lf 116560313385106) (lf 1135014321366990912) (lf 116560313385106) (lf 116560313385106)) (node (lf 16711622825) (lf 8117414147233648443406) (lf 16711622825) (lf 16711622825)) (lf 9371954918371161129118) (lf 3326223)) (node (node (lf 1302559) (lf 963880281084444744) (lf 1302559) (lf 1302559)) (node (lf 35738221944865) (lf 1062934181703188506) (lf 35738221944865) (lf 35738221944865)) (lf 16711983305) (lf 3244363)) (node (node (lf 8265006124671624773784) (lf 1112477078420455438) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 1810637) (lf 891809491833110576) (lf 1810637) (lf 1810637)) (lf 16175177905) (lf 3187075))) (node (node (node (lf 11208351879) (lf 107214866432044) (lf 11208351879) (lf 11208351879)) (node (lf 1482931) (lf 108863664291910) (lf 1482931) (lf 1482931)) (node (lf 6376087579) (lf 129750962896976) (lf 6376087579) (lf 6376087579)) (lf 139104664527069)) (node (node (lf 1253401) (lf 1117009268907638868) (lf 1253401) (lf 1253401)) (node (lf 35738222026797) (lf 8781541969884674048014) (lf 35738222026797) (lf 35738222026797)) (lf 15101321377) (lf 3277089)) (node (node (lf 122606352326811) (lf 1134992876326191132) (lf 122606352326811) (lf 122606352326811)) (node (lf 680003) (lf 7231970441589584003104) (lf 680003) (lf 680003)) (lf 8255283307) (lf 3473751)) (node (node (lf 15503581351) (lf 1112496870435356698) (lf 15503581351) (lf 15503581351)) (node (lf 14698586323) (lf 7305793462074738245692) (lf 14698586323) (lf 14698586323)) (lf 8121131061) (lf 107214867136570))) (node (node (node (lf 1671324) (lf 954870335063883822) (lf 1671324) (lf 1671324)) (node (lf 93696104730989123072213014) (lf 1112518865097424988) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (lf 68725987057693) (lf 140203773386943)) (node (node (lf 102815008792731) (lf 1144037463741677664) (lf 102815008792731) (lf 102815008792731)) (node (lf 139101174472891) (lf 7231844337501482516506) (lf 139101174472891) (lf 139101174472891)) (lf 1876195) (lf 3506485)) (node (node (lf 8191210140627843104910) (lf 1080987067548958766) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 12027664485213765386246) (lf 8707755003485306273824) (lf 12027664485213765386246) (lf 12027664485213765386246)) (lf 68726792429613) (lf 3391845)) (node (node (lf 59927477755949) (lf 846775148047990832) (lf 59927477755949) (lf 59927477755949)) (node (lf 1810645) (lf 1071960072789819452) (lf 1810645) (lf 1810645)) (lf 16443416757) (lf 878297595049787416))) (node (node (node (lf 11879587985) (lf 954870335869190202) (lf 11879587985) (lf 11879587985)) (node (lf 3825639465) (lf 720654011073822734) (lf 3825639465) (lf 3825639465)) (lf 69825498701911) (lf 3162371)) (node (node (lf 103914654638235) (lf 1144052856904466556) (lf 103914654638235) (lf 103914654638235)) (node (lf 8523358271) (lf 7305757414586021543962) (lf 8523358271) (lf 8523358271)) (lf 16040911075) (lf 3326269)) (node (node (lf 106113677910169) (lf 1080987069293789256) (lf 106113677910169) (lf 106113677910169)) (node (lf 1486246157188874250) (lf 846773492338098224) (lf 1486246157188874250) (lf 1486246157188874250)) (lf 61030076833839) (lf 3285391)) (node (node (lf 12819226767) (lf 96765613596720) (lf 12819226767) (lf 12819226767)) (node (lf 122609976533143) (lf 891820486949388356) (lf 122609976533143) (lf 122609976533143)) (lf 2056315) (lf 954870333855924252)))) (node (node (node (node (lf 1204359) (lf 878307491728326696) (lf 1204359) (lf 1204359)) (node (lf 132503030849681) (lf 891820490371940420) (lf 132503030849681) (lf 132503030849681)) (node (lf 1117015867253227720) (lf 8707854103567829532742) (lf 1117015867253227720) (lf 1117015867253227720)) (lf 68727732019261)) (node (node (lf 2080579607) (lf 1008916274136809483) (lf 2080579607) (lf 2080579607)) (node (lf 11585104751533025091634) (lf 846754803861651470) (lf 11585104751533025091634) (lf 11585104751533025091634)) (lf 53332690051153) (lf 3490073)) (node (node (lf 52229017165851) (lf 131956428898400) (lf 52229017165851) (lf 52229017165851)) (node (lf 96716463925156082222497824) (lf 8781641055673546145818) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (lf 16712081577) (lf 3211601)) (node (node (lf 1474728) (lf 846754799298174990) (lf 1474728) (lf 1474728)) (node (lf 13893165199) (lf 1071953475720052784) (lf 13893165199) (lf 13893165199)) (lf 811091) (lf 3539325))) (node (node (node (lf 891803995751956615) (lf 116561319460908) (lf 891803995751956615) (lf 891803995751956615)) (node (lf 11363716799950966136882) (lf 135802974634054) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 14832853203) (lf 999920072146010204) (lf 14832853203) (lf 14832853203)) (lf 1139548161054703836)) (node (node (lf 10805780631) (lf 1026938375871692886) (lf 10805780631) (lf 10805780631)) (node (lf 68723570860077) (lf 1062927584633421838) (lf 68723570860077) (lf 68723570860077)) (lf 7181475939) (lf 3408169)) (node (node (lf 122606352326799) (lf 7379508364282998194206) (lf 122606352326799) (lf 122606352326799)) (node (lf 1728707) (lf 8707709967489032486944) (lf 1728707) (lf 1728707)) (lf 15906726115) (lf 3195229)) (node (node (lf 3825606697) (lf 806241101060374560) (lf 3825606697) (lf 3825606697)) (node (lf 51132995625029) (lf 8707746011679214305340) (lf 51132995625029) (lf 51132995625029)) (lf 7852564565) (lf 117660831580246))) (node (node (node (lf 1215997190170861578) (lf 1135014320159031342) (lf 1215997190170861578) (lf 1215997190170861578)) (node (lf 1515671) (lf 6493947546356924235790) (lf 1515671) (lf 1515671)) (lf 12839492374438441861148) (lf 1148553160883421374)) (node (node (lf 981871590655615122) (lf 1135032463510175844) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 106115557138589) (lf 8707583863400931000346) (lf 106115557138589) (lf 106115557138589)) (lf 15906676933) (lf 3424567)) (node (node (lf 35736342749209) (lf 9298167918430513791028) (lf 35736342749209) (lf 35736342749209)) (node (lf 8486430125394151096454) (lf 999887084515360800) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 13429788191944845590572) (lf 3408231)) (node (node (lf 61026049777679) (lf 1112496871911751728) (lf 61026049777679) (lf 61026049777679)) (node (lf 52232641470535) (lf 990895280705208380) (lf 52232641470535) (lf 52232641470535)) (lf 1040503) (lf 954870333587488792))) (node (node (node (lf 5570256915) (lf 1116999922454822970) (lf 5570256915) (lf 5570256915)) (node (lf 4362543129) (lf 6936768483318561112078) (lf 4362543129) (lf 4362543129)) (lf 69825364418591) (lf 3514795)) (node (node (lf 12684861595) (lf 86871082631198) (lf 12684861595) (lf 12684861595)) (node (lf 4228243487) (lf 846761400931418138) (lf 4228243487) (lf 4228243487)) (lf 131407143297191) (lf 3547567)) (node (node (lf 123708011454623) (lf 1117024664016584800) (lf 123708011454623) (lf 123708011454623)) (node (lf 1925325) (lf 8781496952580097933360) (lf 1925325) (lf 1925325)) (lf 1648386740300103726) (lf 3391859)) (node (node (lf 131404458745999) (lf 1112497972228702268) (lf 131404458745999) (lf 131404458745999)) (node (lf 16711868629) (lf 1071964470836330564) (lf 16711868629) (lf 16711868629)) (lf 8523833451) (lf 131954482839580)))) (node (node (node (node (lf 565253) (lf 1008913530189774888) (lf 565253) (lf 565253)) (node (lf 132504104607889) (lf 135802840023108) (lf 132504104607889) (lf 132504104607889)) (node (lf 1117015867253129368) (lf 999920069864292432) (lf 1117015867253129368) (lf 1117015867253129368)) (lf 70926889361469)) (node (node (lf 10671562903) (lf 131954818703432) (lf 10671562903) (lf 10671562903)) (node (lf 16845873339) (lf 8191237152325639897102) (lf 16845873339) (lf 16845873339)) (lf 53332689952801) (lf 3277083)) (node (node (lf 17044242358287) (lf 1080966175351324696) (lf 17044242358287) (lf 17044242358287)) (node (lf 7121298999747529801888) (lf 6936768493214165762080) (lf 7121298999747529801888) (lf 7121298999747529801888)) (lf 1117024664420122792) (lf 3342673)) (node (node (lf 15302295720) (lf 98415820800014) (lf 15302295720) (lf 15302295720)) (node (lf 1071978770998018190) (lf 8781641067768174051376) (lf 1071978770998018190) (lf 1071978770998018190)) (lf 2056439) (lf 107212585435160))) (node (node (node (lf 1188989886728962054) (lf 16106676268) (lf 1188989886728962054) (lf 1188989886728962054)) (node (lf 12685090997) (lf 135804450734160) (lf 12685090997) (lf 12685090997)) (node (lf 16846151899) (lf 1071978765695696990) (lf 16846151899) (lf 16846151899)) (lf 9335178535360133824700)) (node (node (lf 1515673) (lf 1144031966183538774) (lf 1515673) (lf 1515673)) (node (lf 68723839311917) (lf 8781641049076476379150) (lf 68723839311917) (lf 68723839311917)) (lf 1053968771944571074) (lf 3440943)) (node (node (lf 105014032031887) (lf 1135039058768003112) (lf 105014032031887) (lf 105014032031887)) (node (lf 11953868501719538221060) (lf 882793493264105504) (lf 11953868501719538221060) (lf 11953868501719538221060)) (lf 16846282987) (lf 3342685)) (node (node (lf 1450153) (lf 98417028759584) (lf 1450153) (lf 1450153)) (node (lf 1531287651155091538) (lf 8117459208518689669180) (lf 1531287651155091538) (lf 1531287651155091538)) (lf 16712114405) (lf 16107307075))) (node (node (node (lf 96217938927759) (lf 954870335466537012) (lf 96217938927759) (lf 96217938927759)) (node (lf 1466519) (lf 693632413309550606) (lf 1466519) (lf 1466519)) (lf 123709890928797) (lf 70927023841345)) (node (node (lf 1286173) (lf 1135033563021803622) (lf 1286173) (lf 1286173)) (node (lf 1135012671898730676) (lf 7305703371390492999706) (lf 1135012671898730676) (lf 1135012671898730676)) (lf 16443613413) (lf 3359035)) (node (node (lf 10625756950164884652056) (lf 8265042170506912530496) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 44535120453701) (lf 8191345248612301635616) (lf 44535120453701) (lf 44535120453701)) (lf 9298240007368016167116) (lf 3178861)) (node (node (lf 12819243183) (lf 98418102501424) (lf 12819243183) (lf 12819243183)) (node (lf 12618104419007622332438) (lf 8781713131959281877052) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 2089207) (lf 1116999920173121560))) (node (node (node (lf 10403111059) (lf 954870336271843392) (lf 10403111059) (lf 10403111059)) (node (lf 8120639513) (lf 8117360104038119899150) (lf 8120639513) (lf 8120639513)) (lf 12913288357932668993566) (lf 3211529)) (node (node (lf 12684894365) (lf 16107307052) (lf 12684894365) (lf 12684894365)) (node (lf 17114341567) (lf 8191237158922709663770) (lf 17114341567) (lf 17114341567)) (lf 16712081639) (lf 3260741)) (node (node (lf 123705863938193) (lf 1144050660901109880) (lf 123705863938193) (lf 123705863938193)) (node (lf 1794243) (lf 8191237171017337569328) (lf 1794243) (lf 1794243)) (lf 140203907735727) (lf 3252619)) (node (node (lf 35737416622125) (lf 135802303152188) (lf 35737416622125) (lf 35737416622125)) (node (lf 15101255833) (lf 8781641078763290329156) (lf 15101255833) (lf 15101255833)) (lf 17114833147) (lf 878294296917508126)))) (node (node (node (node (lf 1543626759) (lf 131954482937896) (lf 1543626759) (lf 1543626759)) (node (lf 434227) (lf 1062957276212330564) (lf 434227) (lf 434227)) (node (lf 6241869907) (lf 1062971565098647632) (lf 6241869907) (lf 6241869907)) (lf 114852565098911132447113276)) (node (node (lf 10671546503) (lf 963886881576763476) (lf 10671546503) (lf 10671546503)) (node (lf 16845856923) (lf 891790796914212878) (lf 16845856923) (lf 16845856923)) (lf 70925010313249) (lf 3490079)) (node (node (lf 86441664369572614550765582) (lf 8264852999531353325596) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 869299194036617376) (lf 8191147090228696973344) (lf 869299194036617376) (lf 869299194036617376)) (lf 1117024664285675688) (lf 3490133)) (node (node (lf 6912598055) (lf 1062927585371848718) (lf 6912598055) (lf 6912598055)) (node (lf 22549364817) (lf 999895882890199088) (lf 22549364817) (lf 22549364817)) (lf 2007157) (lf 9664225324))) (node (node (node (lf 13758603409) (lf 139651063988268) (lf 13758603409) (lf 13758603409)) (node (lf 16443220149) (lf 135805658841168) (lf 16443220149) (lf 16443220149)) (lf 9224371956933029675162) (lf 70927023726655)) (node (node (lf 85232590831888008332066826) (lf 131956428505155) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 95509714830349899919622172) (lf 8781713106670514438158) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (lf 13134604257418382426180) (lf 3326257)) (node (node (lf 122608365592719) (lf 1135012667535654956) (lf 122608365592719) (lf 122608365592719)) (node (lf 1026932878649893058) (lf 8781532972581023940640) (lf 1026932878649893058) (lf 1026932878649893058)) (lf 1941613) (lf 3318163)) (node (node (lf 1917102) (lf 1071944679626792992) (lf 1917102) (lf 1917102)) (node (lf 14295916741) (lf 891816088902877244) (lf 14295916741) (lf 14295916741)) (lf 16980549845) (lf 139651064135806))) (node (node (node (lf 927837191354318991) (lf 1135014320561684532) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 1368215) (lf 6493974567954688507918) (lf 1368215) (lf 1368215)) (lf 8265136760400524181660) (lf 70926889590881)) (node (node (lf 51131384602653) (lf 139654083887171) (lf 51131384602653) (lf 51131384602653)) (node (lf 1564735) (lf 8707655920994969059354) (lf 1564735) (lf 1564735)) (lf 61029808136231) (lf 3522875)) (node (node (lf 88521357631633) (lf 1117024661869101120) (lf 88521357631633) (lf 88521357631633)) (node (lf 13490512069) (lf 999887086797176864) (lf 13490512069) (lf 13490512069)) (lf 1135037413930598604) (lf 3309933)) (node (node (lf 105015240155279) (lf 1062946276330856496) (lf 105015240155279) (lf 105015240155279)) (node (lf 14967038151) (lf 8117459212916736180292) (lf 14967038151) (lf 14967038151)) (lf 13872528070710259515448) (lf 878294296783290396))) (node (node (node (lf 14295474329) (lf 1035935129564659776) (lf 14295474329) (lf 14295474329)) (node (lf 16711622837) (lf 792711608333107214) (lf 16711622837) (lf 16711622837)) (lf 140202699579551) (lf 3211535)) (node (node (lf 121508719763613) (lf 954862086713409588) (lf 121508719763613) (lf 121508719763613)) (node (lf 12819226783) (lf 891797393983979546) (lf 12819226783) (lf 12819226783)) (lf 16711999657) (lf 3211591)) (node (node (lf 123708011454617) (lf 693632411363393550) (lf 123708011454617) (lf 123708011454617)) (node (lf 14832738501) (lf 891809488611885104) (lf 14832738501) (lf 14832738501)) (lf 9372026984762365821102) (lf 3449251)) (node (node (lf 1369129474381430828) (lf 1062952878165819452) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 15101239449) (lf 999906878006476868) (lf 15101239449) (lf 15101239449)) (lf 17114816747) (lf 1008913529518686238))))))
set_option maxRecDepth 524288 in
private def p24019 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1a6a3a3c76b0e911cfe3c6876e83171e340c547398f1a1d1a36cc78d0db11b9639f86e48e031ddc38046cf8f0e1b3a333c7870ccd1c263c387628e0f1e1c39c45918eea1642382c7730b211c0e3b8859086cf1c241b346d38e0e0d9a368c70506cd1b3e3818366848f1b4c12346cd8da2091a355c6cf048d19a6366824683171aac0c5400d8cd20032335c66b0019199e333800c987b00ec62649778bae25da1a9c32d06a50d2e196834a8c93175c32446518bae1942325c5d70c950eae19783aa867b0cac19e464f8bae193a61dc5d9187513c62ec84f0837716c40dd4351865a0d421a6c32d069912de19884b686830cac1a043e98bb60fa2013c395004d1d9e1958c3c8ecb15bc23a87650e7b1d9c39e4d6d84c202cc11c80829ad71bcc33b4d69836e06426b3c38d06f935262188d489acb06ac6b1c4b9032135861c58cae86e70da41b9845e83bb077413047698e7e1da26afc63d0add0dfe195836306fd33761ca8cdc9abb17f40e14d5b807619dc33f80330096029c083818498ef31dc0d84d598eb6152a637c38718dd19ee374867a8c7303a431c4d5786b60e726aac1c9037d354e29c81db037d354630d844e98a7091c2c88c530d9907b60dc8260804f009c0f6805c9a9f0c5c13c8d4d8506020a6a5c13304c13526217859c8dab091c37786d48d2b1e2434a4d4787820f2c2ce4d458a760712647c15d0e5f323c39744b58a3e147425a84f09a8716d43184905861a184c4824d41865e0df219fc32b067d34fe5d58613176534f60e28c3f845230fa69dc87b1112196444247338e661d9c37b4d398c02193269bc61b0a9934d60f38260854308a417d82a0827304e46384d338d76080a698c49f089d34be11482a09a5b185430d8ab89a570c1c0ff4d298a7a167238dc0f50e351afe37486be9a4f08e40c74cff894633fa692c61317911dbe3b785909a4703ac03980889a4307ac6764d1f86122d5234fc7430d3d1d66681870e807304e467540378eb21e2438740018072000401b47258efe1c9268ec53d0a761672680c1eb1a011aa637486a88a6f14dc29a859c9a3700640194d19860e056238dc0b503091a2e345871a9a2f040c0234d15814e0212689c28b0385344621c80d08c8f191c2434d0f86621672684c0e51a12010a370c7890dc13436248844e9a170a0418c4d0986da033a683c43901a91b8e3b386e29a0b029c04146a78ece1a9a677c1eb19dd340e3c4872e9a0314e42bf4cff878e117a67ec06303d6017a67dc53906f933e60f58cf78a7206fa67ac0df089d33c6195838319e133ce0498c5099e3135419f4cef851633b629c81c499d701cc674c439019d339e1c3806318dd33962ed85d70915338e1b683690bb6175c2404ce186de078c0df4cdf827e0c040304c4f86d60da46274cdd83c2017266dc085059e021a34bc7670d2d3366039808499af08ac00a4c4f86c2313a66ac1ab0405334e0f5805c99a32ffc24d8bf28d7b1cfc35e43c58712011a1bfc37f0789333e094812d04c130e60ce8c38999b12741d0475f8e7e1d7a244c383008d121624483730909332e1ba837b0905320e2eb82fd190519362eb864c8cfb19f43c386748e171c2c1b34cc98de61c3a663c2f7063119e63bb8678998b1e243ac4291844202f41484cc384420a42660c24f0496050265fc427023602fa65ec25b063d32ee0bc831c997305d418e4cb78cfe1bce3c486f2878b0f1419e4cb58e021ddc34047918ba230e236bc7910dad321e64382308d8702d4042466d8cda1b0c1184cb3898a1672658c093074a0f5a649cc9304611db63b68230995f0f7c241422f8b9a09ac1174cad816a020a655c3010af932662de8c98994b0a0417b8213063131462e685a518861784390cca50e411b260d8824718a21ab2338c6710d9108c610f82309953175c2fb8648994f1e3438d46cb848e17843658ca58f221de2651c66d0db20a3a359c76b0d653286376877d8efe1df264fc5bd0c6532762fb863099371acc3b58780993315543184c9784ea32562e6821f0b4e08be2f0822f192732143bd4c91860605020a3c3c70111050e0a1825b028d323e3c486a2991b17043194c8b85ee0c7a644c7270ea31dac3a8476d990e02b2345c78d0d1519ce339876d0b21321e3458c858f1a1b0a641c6030c99320633986cb048d1ac63bf86b08e9b1e443a64c7f8b360982347c6eb061d19be337868e98fb08a42eb86030b3931ee1748c798bda0a3e110828e98ef1d343c886ac98eb1e4439049778bee192a4bac533037d18e621980ce8c6b18e42c98634864316fc31b431d8642092c18e495f92be25d432b897698e7049c638c073019d31be07e804298db03d40214c6b87be0d32634c38900891d6e3ad86f58eee1bd21ecc5d307b11ade1c381030085074e0e982470d6e1dfc367434f865a0d3a633c383008931961bd848098c7076c2be4c618ece1cca62fc4350b3931760118c5b839a013262cc43906f9013601d804c98af0a0c18f4c5587aa16443918c538f1a1dba37ec7870df931463c886ca989f13ac1a74c4d80460132625c3030bee3102624c7870cf91a4e3c38692988f1a543c4867e988b0b8411082a7051d310e1d283d49883175c23d864c987f0bf430182a0987b0e0c19f45798bae15e461dc1a709e106ee132821f056608ba0dac1bb036a098261cc4ad09c1) (q (ReplayFast.packedGroup 6 0x328e00b8337194600ca2fac389178a0e1c5e089f313ee0f7c7128361005a098405b85e5010a105c1d68d248843108420f801706b20d1c01980910be927d6719867f0d2a2a144fa84b3070e2f0421180c1051638de1b781c29c672a1462189f58a862cac08589f515d1328e1d68d1493eb03ac2a18b2b020e04546388439178527c636b828e8c3b19cc30e45f5866e0ce41a38349076212b462a44b39c6e2a1401d8da31752150c595801b1c662f0c08a8df10cfe1a0433c87010d061a9c213869501821d8c035806d00de12cc39e83230da217d468b8bc1092611cc0ac83d705c2328c39144b3802e150c5958359069200cc01a819d014e02ac37983230a862cac4f889f50da20cdc19c85f509660eb42d780850b22040c36a8bc105c2124c0ac4e339c6638de5748e3581d6011a719ca851b462ea42a18b2b021633fc5e08423064600ec621867f0d2a1b440608e318a42344a67fc42d020633fa6d1c3631b450cf61e4833c9c5f07340274e2d86f2070a715c3370e6636e2692c48d1a4a114a2fcc46108be16fc2fc859c9c530d843bf4e278052389619683610e850bf630182fd0c95380e06a8e030915388e17d80d29bf304542498df89c4336e46f886870e6d387e29e837c9c3b041c0274e1b8ada1da43424e1980ca011219ec35f0679385e1c2855a9c2b106c3674d97884610ac24986931b2d077602d81dd00b9384e19a887c9a6b041c03081e383c634d20eec2ff03b93846291870a9c1f0eb46dcc4931b710f9603980d2875701d41f283aa8f171074239461d8f1618726a5c5230a951b7e36f85908857043c21380be826f04dc6a54429885210ac382c3b70e3e1c1238ec7470e3938361b580149c170e941ea83b7194e1c8a704c10b1885381e3c680be9c0b108c0858d73017d0d0626a83409c070a6c14f864a9c0315fc27985809bff02dc05882609bfb02ac6fdc6d50e55359e1968d669bf337c46fbc1571beb1a9c3414df3805a09826f8c115009537be2c3855a87b70f6c1d54ded86b20ce26f5c3c3075537a600d803298b314e462c4de7837e070c0d08de585f207c26f1c491089537860318c6c8a87150c6efc0f507893776275851886a313b41a84415879a0eb420a4ddb83aa06fa6ecc0830b8e02126ebc2f30631334e1ca8cd29bab0f1c045452f8a6214bc2ce4dd39a921674298837c8e771b4439d4dd1887a0a7c0694381835600d219fc381067d373e03a83aa9acf14b46b34dcd887616726e5c1eb12e937263a78739098135063108d491a8216721d3c3a7086e16723bfc38d0efd32ce6aa8cb08ca30bf4301865096cf1334659470389821d1c38140c9838201840648b66867f133c19f4dc780b6009413043678d2e0d9a6e2c52d0b06156a6e1c06b018537062688dbf835606426dec1d912e936ee21180c29b73107422643e787ce02926dbc6fd0de136c626881909b37161c6c7c4d10ab533f617c8d2e989f0d546d045438a86366a5b3c6050541150e5e28c4f020e36440338b67188619fc01d8d8f19fa36c45d483230da2148c5e3815f0a86011a6dac2611b67026c04f80149b63313c6c8815f0911369e624804a9ae71a5c341804a99fb108c20e8ae9024e2f0a627cd7309960da46278cfd1509313e6c780f509960db46388ae9084635cc6a98b6700760dbc6d38323178a36c4368854386de36c4379801b13e627dc0df81c903d207940268cbf0d0a1af462784b90a8606440d581fc989f005c19d8339075a0d640428bb5001e313a6d8c01b0cfe36be6aa804c9b5b13ac1a54dab88461b3a6d4c0d7008d369e5d48383099703d402343bf867e0cf41df85c3099531661c88c589b4b1a1435e81fc9b470f2419e4da187be0d2a6cfcd6b067136761ac83369ae735cc6cdca851b33018c6c84d978e5a11326b9cbc71b262d9c6c7803b178a362c33f80f5178e148c023848906da2ea41918d730da136561c180429b27019c6c8c0f50081363e5e08d8d870e03f40234d8b8036316a6c4c73f0e9d32be2538cae9b0f038c6384773883a1dca6c2c41d0e15360e1c78029039201826c0c423018135fe03980148f2b1b7c3ca46c3875a1b0a6bec54d06ca113a66cc0e319b135d634984231aea02fa6bdc41d0da135e620e86ce9aef1a4c21180c31aeb002c3674d73884631c45744d7183d62f1a6b7c5391a030e34275857c997f02bc059826089cf131c27384b69963006c0264c6b871e00a40304c4d9892310e00d804a8997132c2ce4c3982361d8c3c6c00700951e2629181cd0add1e1e1b0834e8eff13ac1a74777871e00a402d4775989201323b9c3250d9d1dbe1c5876e8ee30cb400a476f885a32ba117c5a7045d191e1c886468ed7174c6584763807a32fa3a4c5d118711d0e1c58c6a89c7174427144e58ba21392270c5d109c10cde191833686770c8c19d433986460ce21e9c5d307a50f562e983d48ddf174c62145df8b9a177a2f0c5cd0bc10f5e2e983d68c8b173c32246438b9e190a062c03d0189030e01e80c2818300f40604349864a0d2205fc03d017d013e01d804e8467087c119405180760142025c03b00950d1e19283468dd30e5468046df8dde1b7a35ac6ef0d691a4637786908d571dfc355466b8dd219aa373c6e90dcd1a6637486988d0f1ba434346d18f121b42006c78900191ca63a187288e3f1d0c38f469b8e86) (ReplayFast.packedGroup 6 0x7c088804a9def006c6218df1020e042c7768bfb19d62be277ac6850ed215ba779c7410d0e012a778c01b073a3bbe57480349ddb042c775c0eb15f13ba6211810b01813b9e30b82be9dcb126c6014ee3821605643508c49009d3b8603b8121019d3b7e07d80409dbb037c68c4edb847a063a76ccaf917f603b401c476580b6017408381c90ec915c61c787150e1a1da4383847508e2041c1e6806106a6072426c85709daf123c1cf4ed584d608ca769c22105d61b52271c4ad09c51e4e0898c428e07148c29587028c8b1e4c3224dc589a20e246e24ed1860e080a767c42301b602fa6a8c0df092610746a84037806e152a766c01706ba0cda765c4ad0a4e36243c84e8d8dfa31240118e8300960f347464ec9803a0d22399c3370e66112a2c6c4d10ab10eee031812f0eed0ed61dd858d07693b1e04986ee86a300b41a84df3805637ca650c0f119413b163c285e09d8710b41c584809a1708446854ec1803631ce63980329d7f2ed41cf4ebd803a0d640194c9b8362326c2f043b7874a0eda75dc71307353ae610581be9d6f006c621867d1d45314e2568c529d6b00a41c7834c9d67024c7054dad871a36b2758c28306353abe2f087390ef53ab61ae839a9d57046c6214ea988f60c0c3274ea7870e04140234ea58b9a09dc04786aa8ceb006c33a8034828f089c11581469b3f2e9c0e38b708133005c6cf8ea2812b026404a80149d470d7400b80329d43089c11580889d3f07940f482609d3b1c341cf4c398d26312461c49f18bda0bac4f887789d37176c2ea8412813b027400a4e9999920e7274bc5d90bae15ea74ac01b00693a4e00d8e529d2301c40414a8583fe1af45424763988e1d8a1b3c08b010a089c1b34e8f8a461b3a23bc107079a11da746c10709053a2e01487429d13108c2274e8780460d22742c63d08e93a0e01183469d0314cc0e14e7f8dce1cda73ec389008539ee1ab8ccc9cf308dc0414e7786de39d614a81c29ce715042274e71803a0d1a737c0170646108c01e870f0e1a1c4437986d1189219e419b85250a4e012c019803507620ebc39f8117023209cc0cd86689cdb332419b4e6b81e2011a734c073052a034a2b0c501032115662ac836f0ac1399e1af833e83df07bc096805e9ccb0d5c1cd4e63870e03f422f4e618bee18ba72fc5a70bc139760bc82cf0635396e15a823092ef0c042bb89769cb317f469782f912e9395e2b9864e8bbf169432d85de9cab023c05640c7818e0a82729c39d176a0132728c5f70c99343620e8d0c8bf700ec08d84270bf6012a727c42d07220df226ac4d51ad1393624783989c971c046ab4e4989360e62722c6cf0eae153271ecccb09020c0c3254e238cf2328a210c01d083a10826fdc6b30d8936de7118c709b5312b405586af83621abc26040e981d23286219845e8d5f1ce435745df8bbe32841884da7887235c60758c7098e72ba41cd46759b4e19d2627c0e318e531362688d68978f0e4c097805a978b369c3864bc1893a042c5d4839a976b1a1c38b4ba9989a1c32595c10b00952ba633d87168e031c043884a858e2a0e724f9c4230da11cee38883988a8737ec1ea40c988720522028c0c90a862cac39d836b070e0e0c5e08ba901b62ba4039805106b22ed44f989f7805200524f9c0c901ae150c595873b070e2f0406d8ae900e637441c18ba900a20d645da835506da31c406982fb06d227cc4fb8a85005a00ac1308149016e313c0428dd909d20f042ce4a859c4a0d341f1814880a3032406b854316561cec1c38bc106da036c5748c71020e01cc1b7836b008206fc00a81c900ae0064542806900a232dc39d83831752005c5e1c339097235a204fc041037e005402b81a5013e00ba498c6f3066d1cee6d480c88bf71a1c38544b3802e0d646218cb706710d9e0388260827302dc04240c9819204e41e28bc48273368c5d48323019212cc2fd836b06da0dbc09c8041038635c40df828b00ae0154638801515d201ac01e8367018504e61c38bc106da03242598423083a2ba409c8bc28bf70324023443f80ca0102064c4b31c7a0e3c014832d1b6e040c075873b178a0e24299837d01920d541a6834f07ba10fc2fd855f09e61572064c4b30e762f141c480451c7a0e3c0148533065a0df406480570a862cac0818bc101d62ba46db8bc3021e124c1b084ab12611cee2a18b2b096638f41c78103178203ac57484231c8a2ea419180291b6e2f0c0878493007a0d843bf834d178e0f34291873b08e539161c1833d1c7b38f45e280eb1c89391e304855e9c8b0e2429984b312ea13440e181e70abe1d9e2fe8d2e899f133c1b187669b6f12cc7138db69c87005403d819483b301940ec4e4185d2074a6dbcbb51c7a2f141c48da317520d6400e801701d612cc022853307120e4c4ba81c300ae079c61f8d2f086e17f4245855f079a12e41a38db7067138f66d18e3d175107660ec80451c7f0dbc0df4e3d976a0d6400e801702062f0419180eb15d2108c01e84b31ae21b4436786771c771bc471cc0351c67359419c4d718a42148c6b881be9c3f10dc70f4da38706368a4fac43706f917d6011804a896712cc1c18ba906da0da45428543003638cc33f86810de6340c33c89f515d203ac0398c7101a60bec651835506b22ed42fa8149013e34961f1834c8beb0db403980eb01a631c417d81350be9))) (q (ReplayFast.packedGroup 6 0x15ea505c32d1afd282624d839e8cd70c8c01d82250446006c1ae8017073a19ac38b4a07803a3a8a502c35b1d911df6299829303811506007808487770e1c67f412d8efa1b6a094c38b06f9048e2a08b3302462f641c48f24824715046d18bb300a20d740918f2d179d048e2a08b3307762a3c03181231416281c50283ad1e4a03d405a8369030a06240458085025204b413c800f03ba0c62502c54116660eec54780630246368c5d9805106ba005c76686fb0dea19ec3888a051c9a2f540978bc71a360612502c54101ea2cca1ddcda3176601441ae854107762cca091cda3176601441ae85411666048c54783bb81ea3c8a091c123091a368c5d9805106ba1504599801706462814504806307761ddc5df839b0e1e1c3438886f30dfa19e476683391d920d1c01a85af033a0e947968043094e2f3c5778bd5083a00f43b98e8f1d950eee2a08b3300c6058e0b18040824712346d18bb300a20d742a08b33064600640028007003600745478bbf00c60e3c02d83bb020e048c5ea8aef084e0e6c387870d0d2a1c1c74780c50c87190c23a4e178a66385a79bc3df06c236b2797c0291c51343e00d8df097b710742274bc986fa17be1978d0e8a832f242a08923179d12be23a84af074a17bc3824541893a150406d8aef00e6150406b8da317660d7400b83231d5a1c3c38687111e6e1bcc33c8ecd0672328c1d883af088a006400e86cf177e12bc5028a091c521c0c5ed45419b462ecc1ae8017064628145048f2f07620ebc1cd870f0e1a1c4468186f30dfa19e419c8f370a821074211842117aa2bbc5df8f399c4a03ac039861d8032328a2a0c44f0d9e150425785eb0c393cde38886790e1e1bcc6d18bb306ba00f40028aef1e6b03ac799c07319453cc622785211c8d3cbe1ae8ecd0e771bd439d403981d600e2796cb3319ce03f47918a8e806f00dc6ab4f2b9db230f26a5c4b91a953ca629c858518c5313e21c8c4e9e4f18ec2bd4ebb889a318475d4f259e4a31b25d4cba919993c9603180f51e4a2a3a650c38719413c960288f2306ba368c5d94f23808e0dbc0df805103923a4a790c49707353c7e1ac8e829de70454249841d1de5035603980d48f2b0f7c208464385da17cc14787950c853c7603980cc9e370cb401680149e330f842414f17857208c278ac09101593c4e2d682309e23169c1184ee38bda330a355c3010c9d008606d8ee2803f007c01086aa9e1f0bd418d4d098c5a15723d8c7b10029331e1428cc68087048c0728d090086003c1b4805a9e1b069c0f84ef39de611ca3a0c6870e813c2e6d38bfa9e1307f413681fe8c5718ac2ce4f07846a3bee13081e3052606f205fc06d011e02fa734c0ed1cd13abe75784be9ddb1dec2f04da5832a14140c74d1b814e346a11ac2350372063a657c0eb008524a66c581cd1b49015e02b8a99195e2de44948d8b1802006c775c04d1db3072467b492992462fd4624870d17da3b941cf49238206332a0adc49d073d015e0ad805715f1056e075815a80af056c0808baf00ae040c5fa40579db22cf40ad80d700ae123421189230e1e340c4944ed981ea056e0ad8b3d1a0b018c020415b82b6332e1c3804685bb0de42c0415b995e2de402b848d17ea248c38787171a061a5435482dd1dba2ebc0ad823d01b63b3c0ab806b1a090b76023836d091a041c16e8ccb175e31c411e8af90846113c2268609075a0b6c0448dc38516370a665c107091a31c457c84231253113c30b8c0280af32bc5bc8f0900c62fb459e80571252041c6658bf5093a248c38b86a91dda011a665c0571a2d24a602b89291a2e2fd2494cf0900c62cf449187170d522fb424e8057195e2de40238eed12522fec0878eea92533c240318b3d1246015c0238bed1c4e2f8c38686fd06b639c41e6810101d6332c2428c3f0385248e5f68ccd1aae3b5c1aa8efa80af3c240318b3d17da0da41b6836f070e00fc5fa849d00ae0b7448f8b3d195e31c457c810f17f6121c0df85770b110b7606d8c7115f1015e7848063167a2fb41c38bf5093a00fc6578b79020e015c02982dd073a355c1aa8f0717c50b7638787171a061aa476e8baf02b6036c491892903ee05620adcaf91db2107411e80731a46020c1d680a70896056c304830505b93c26657804506de06fc0f585889dcf0c247734f07865a2fb476b874317f53bbe00e835b1dde355a776c0d71a3204045d74caf9dda2fb4657835b17c532be5f6832d1dda0d5465780290e862fec1c7834f09b23c1c2c28c01180618f41cf857180521c542b8876906ca15aa657ceed17da2a642c28f07195d36861c58da09deb3bd40264caf86b62f8c657839e9e0f3bb45f68c0306b62f8c1968355143e288c246849b094212545fa8b3d17f610b43a1838b07be00b41a5848309ee04c465f8416995f006c1aa870d1892012c02681c91e0e2cf408381bf06ea0dec6c38af9023632bc5fd4f07820e0cb46f8810b17f62be43a1838b1c070f7c21c800f1c053bfe14d81bc9def0f341a94eed97da0e745f68eff0e1a312459e81d915323bdc7768c429e03029c0ae4eff97da3c0c07e8bf501ca2be42118f01175e3bfc601849b0c2e3924782c759089d3c0e03380409e032fb40808ef69dff035c5f68ef78082019c1ce8ef716793bf61bc80149def019454c870d18923bda77dcbe317f63a2e1968e8a9df3) (q (ReplayFast.packedGroup 6 0xce425c8ee90a99183e19c84b91861153600b870f0de60ce425d84bd1d9a1c3437e8cc5138226fc5a48b310e9e3bbc7388ec9038e15341d287490c1e36224ddc1b312462d644dd83a109362d824ddc9ef002e1c3c379833909722d1c014832d137626f4065ce2501950f6e03a83da93df0e744bec01d002e172e38787110de619e471c41cb9aca00d20d9c1b30a76072c49185cb1aae333451545cb8a76005c3878d03198a1bcc19c84b90b9612747658ee9186227ba2e5c0170e1e1bcc19c84b9186228aa0e5ca2d12fa172c00b81cb176e291c73d870f0e1a1c4437986fd0cf23b3419c85af1f192ede4be85cb03963e0a573c101008d08063778c890e9106ce1008cf912460e7400b870f0e2a1c3438886f30d7a19e419c84b91776304400b833909720c8c77481911eb206540d5827b1dde00d40028e8f083634d45db8f6903662b9c09b8d709a6b071c7684d1581d601cc00e8ca29777005c38786f3067212e45dd8c11865a00a466b8191032a0054721827b00e22ef602381e31c7d2eee00b870f0de60ce425c8ee9186233146818c1117762ef2618cdbf1ddd2eee24e8eca8e9f00743a7420199f2248c1ce8f93002e1c3c379833909723b341d687170d521c4433c87150d7a34d46188bbb060e06447ab81ab040207240df837906de390c0234bbb93fa27fc50081cb17760cb401480cb8322065400a827b00e2078c0654c3197ae30d46188307092e1aec06f8d15162534d67c980170e1e1bcc19c84b90e2e1aa43888679072606447ab8f59032a06ac712827b1dde303c5dd849d1dba029469a4f93802e1c3c3798f729f23036c2154f8f9b7e000268ac0eb00e634540ae4f8d803a3b2401a8f8b835a37227c4c0d902b93df601e8f7c9f0f071c30d8f858a4615327b9cf7306713b2e0e3861b1afb037c6be43e581d60f926e4c4ad1b9213823a7c0170e1e1c3438886f30dfa19e476683391d9239c401a85af033a0e9476546418e7e1d3c3a4456f8e9a1de42f041cb802e0e7438786f306720cdc2d787110cf21c3437e87150ed2281c7648e7109b6137c26080ab01520e943a2874b0daa1c0c63a8673039615bc32083d49f07110400b8d571dde1c3c38681ad0de61bf419b83391d9239c42d78791076e1c7c3a94f818c7616027bfc6931d9d3df62118e8e9ef708ac11380869eeb12745c9490b8b12242a2b2c56508e93dc608080409edb1a547674f5381da034a695c1c71a5536ae00a807103c51aee08786ba9b07041c6c146bb81b2346216bc2d70a760d741ac8a288a770e3c7a942d786ba3dd41ae853b0de21be435d8f6d1ee21d7c1918cf905ae0d6460585231ef62bfc1dd803d1b5630127bdce771cd601446028d37838e34da16bc2d71ee13de620e849308953dbe2118f6e8a7714ec1ae8f7586b2289c7a2c32d0052335a29dc6bb06ba3dc47b683231e8a0d641dd8c0500722bfc01e84230a7601440e3861b1c8a33e4605453b87263dd41d680a5020208f4023808b01120db40078edb03da14ec09f8f7789160fdc2434f75802e0cec7b9c4b91dd139162918e448dcf0b042a686e70ec13dc61ac8c089e8b33e416bce0d06b20c8c5a18c0715fe302c01e810f084e148c36886cf0e161a8c39686991246301424980db1aa23d146c0815900a218241458305047a0b5a706c0eb008e01041b68d7100a638327b7c0db0899365e0458083075a01ac6cb4f6d86b22dfa706c0731c193dae186849902b13da601e842302b63d9e747870c88bf128c1c3842d020a117a0f6c1b303d935d60ad8d750e193d9614a81bc8d7700a471286ba9ec7043c21384728d770e3c1aa80290bf30d341f185f884071aec1014e7781de39dc02346bb998a1aea36cc6d90cd13d8603980eb01093d7e03980ed01053d2601e8f4881ab10e406a45f98bf2078c693c1b91a4d17e6014832d0196005217dc5f906f9032e63581bd05f6032c0a24f1d81d63c727aec0df092635443978d189eb7127c10dc30b02b1077e0ef805f05ea086a7acc22703293d5e00c8381870206427aac36d06f615727a9c5d90bb600a41a94f51862a048a7a7c5330ab53d3623d847f08250296012813d07c201c405880a49e97123c24d8b5e9ba70e146e94bc7978e3c827a4c4270d9d3d1e2c3858c9e8b113c7a1c423083a2c12060c427021e03027a0c22704520b6a79fc22b0452034a79ec09b012e020a0eec497094230ba099c05b0266077279dc35707393cb603980ed047a02226e6c43d1b9933f60e18cfd037d3c9611c81e29e47125c1cf4f178e760cda788c4a1073d3ba611e81948d8701cc07186c29b8f0e4c097805e999f333c6e343bd877a118a76ac5db0142098273cc2791e1d33266648e4c8bbf09c42ef43bf86c60efa702c0db1c0935de01e8d769aeb00f46ba4e6b870e39aa04cc35d013139561348e549b2f036c6cb4e5f8b523c5a72ec0db1dd139662d185e09bdf09e472e43e780560f9a0c5c223031508be10f822e9ab309ac788404380c6010a68dc5a71da934261658e5899ff09ac72f41ef872a07ba1edc43507b5337e6ac83388a770e4c66f45358a7612da273c53509cd32ae268855e988f311c0624bd9978e0e725eac3851a112f3e17c81f1036606425e3ccc906712efe04b8148976712e46f74b338a4615b2577c4911d0902de05b8e788e870cb43a14a8f9956) (ReplayFast.packedGroup 6 0xd942254b4780e635b25a2c3611bb92ca611c8df295b737cc3a14a33875a28ae736839c9417134c2e0819692630eb449849bf820e061a41ac38d09d63ca2415c6131a611e2e2e785d10ad51e1e11e8f5e8b93178c12183cb0b911dc60e28d451a511876007861c8ea730fc690474989262f6a0aec30d02b91cae1988014884b14ac21286ce8e4f14f40df468b835e0244056868b076d1c162f2841680df3664037470381ea020a068ce75052a039c1bd80d08dcb0f2c121808683130f34083878a830703d40c4405b80b6003c041827903051ae607a80848d4b08e4045428984720a22348c1c70c36154225dc70f1c990e6603181eb1b8d0b5e05a80f7047a022a160c61b01ba113a15fc7490ea619bc056428d8e56080634880ac8187007406140c5803a0e74387870d0e221bcc37e86791d9a0ce41a485af018a12b439387470981030e00b80c281970e3c3c340c59ce2281c04886ee81873bbc7388349140e024410040b18a521c0a04fc5d5082d01be16b80cb00de2e344ec89d71636005c04f8b8b12462e240618ad900e603ac73b805101be38ac1d680b081870c8c01e80db018601446a8872d0d26030414581c30a4235e2061c10f0926005c0808f73047a365c37d80a70cf61dc204fc06f07762e245c6803915b2108c01e8323013e19dc4f28cf9171d027e5c6803915b2108c01e8017064633e47138b8f16fe3a3c00e8e3a80df0afc0378b4f16a2005c1918923169a107404f8051038e186c67c8b530a46337c72284b9106a20ac2888190813f005c1918f7314561bc40028cf916a6148c6bc406f857e1a9400b80c300a2027c33b8d030d2a1bcc19b8339075a12f425d8923018a354451b8a35146228cc0378b0300e603ac058cd23010a08e40588bbc80df036421580c1051a01bc38240c5838e0e6204fc2bf0d4a030c0288307038e005c49189bf0d72282c053809f1aa2037c30d87350e621b9437a82c1067208b4062409f946e28cc581807301d627dc6e880471bb217bc1b6836f013e31c24fbc073065a27da505c3070066006400e8a2d1606282c6024a2d8926354406f8c8e8d73014418381c7002e0c8c0878f5d19f2306c2918cdf1e9212e435c8cd5032126fe0e380170733305c67c8c210a460e6466f80c589720652061c01702023dcc51580470de21bdc37d800706de1a4c630867b018603147068001075a3a9c5818f790c262c2a062c10f084e344c06240c39d4e305c7068b0501b6030a3b8c0db0066055c0038f6d0d451a9660f80171246306424989bf00a20c1c06f8e2b075a28b4583807301d60214053815d0d461a9437986791946006400e8771181128b600b86bb0d461a9434a86f30cf210ac19c8007039526fe00b8e0d1ee628ac58386f1000e043c7bf42bf857e26fc1dd8b4d00722b2c211803d0646389c5a1801d145601440e3861b1c8a33e45a94a2b802e3dcc6b589bb0069030e21180c28703358c19c42bf857e26fc1dd80391606389c00b8aff003a0e0437c86fb0dca19ec01a81ab1db601440e383070c36037c370c2c1045a063a1c0caff002e3dcc19c80510972071c183861b01be0e0433b86e1058208b40ca4381803a005c1c0442986461bf421086ce857f26fc2148a2b0df21bc437d86e50cf61a4c21180db007a005c19180c300a2071c183861b0d9e38c415f40c382023b6c02381ab06de00d40e180070516030a515ce27002e3dcc028861b060e071c19c84b90846036c01e83231c8a33e40c88c0b032a06ac00e822d006a0b043708676885326fc1dd801708521be437d875f0cf6389c602801d006a06ac76d8051038e33e40c88d4b183510a65188a35007a005c19183371ee60ce402884b9097a12ec0e38307085233e40c88c1b035634cc4f2c5230da126fe1dd8c1900722c1c211803d014a28ec51c8017064626fc37886fb0cf6389c604801d0d9e00d429081ab037e3c940c749c187620ebc62a49bf814a06cc51d8a39067212e40ca82390486078c4decd1d037d000611e81010116029c00089bb83563b6a485c1c70c363912373c2f70c9d17e61b0890a87b706ac0c94399845a08f402881c7060e186c06f86e683670f041ed40cb85ae06cc0658cf9064617e44dd8b1f1646148c4de8b1d091e0e64387870d0e221bcc6bd8f490cf2001479a8ac2937b0e74191870d1e9239ac56149bb8366032c67c85f9002e0c8c1ce870f0e1a1c444918d030de619e47668339075a12e44dd89bd00e603ac04280a71f1d26f62918ee9137a3df456e8d5115a526f65c98f4915b526ee5cb8b9d1aa23ba45b745f9877626ec5918b1d073a0c8c3868f7d0bf126ee1ce80170e1e1bcc19c84b91376389c3868017064600e40c881ab1dde2e047be8ad6937726ec7138b849377005c38786f306721c4433c870d0dfa00747648a07006a1d3e3a4819d015631da2fcc0391585032e0d98cf90195153629a859c81972e84590854d170600a40658f211c4a2e6a065cb21174215345c18029065a005c4f089e50e1e1bcc19c84b9019515362a68f211cf62e6c1dd8b948a9b007400b870f0e1a1c4437986fd0cf23b3419c8ec9140e00d42d784df1b5106ce0d989bb0a9a00a41968cd70a760e3c71283610bf115361ce80170e1e331437983390972248c67c854d0a46183c5a28ee91a6e2ca2307c0170c1d153600b870f0de6)))) (q (q (ReplayFast.packedGroup 6 0x32d4544853f00ca01bc65f4cb5996a32fe6d18bac996b0144656c35d002e31ce1ce8ef10e1e2bae0d58cd495d30e745748de883bf01140ef83831759077e0ef8a8906de2baa5e9c0eb00812bae028835d003610fe6aa8e5283bf10fc0ef8dcb17a5077e1c189af175904de66e802503c216140ef8136887f0e245e8805107060e1c5d68bcb06ba01bc1918051073a1c3421f8f7d01d62baa547c35b18e5292e186812294930a2c7404a45996a3a0a50fc2c50385285656a8b77023629c2507c5770602192a4f4c2f9038527764af897913b9278617f81f092f3196c4bc49dd8ca625824bcc66112f1276e10282811bad10f607583c4853310f414c49af83b201ba257c5af0e1a1c1c2138f631e92043c25749a59eaa1182094c439065a04a24cec69518921e3231cc1270c71256e24e815b0e1e340c6628eca92ab0564154874892a3042c2fa494d811e3b4c762494b84d208ca320c5d1095a1902143c4eb0efe145454782871be517ce2f9828e82bb127c0ae493d81e6285249cce4b14090e9e65f8131074e3582497c029071e0d3a488c0f9016a3752481c0f50457089c1158cac91fb06dc26881968e07089c115870291f30e246f0431786ba0e745da8d8a830b0d0447c89e1030a07644ce418581e623e44f08067062e287c00d89030de21bec37a8c490cf61c440258ea31d5a041c053848d030a03f447e490381e60c5c50f8ecd075a03d475048f9862e287c00b835d044e07cc037899d003623e4026867f0d021bcc33c83391d2a12e41ed48f98392073447c431781e602d418b490180c623fe1c18c6c91fb292c24d8a4491f708a469048f9845233b452448f18af2147228bc0170a2d0ad61148e2c81e7368c113822b032a063c282850b01e6005419682b5112d03ce11480f30bbf38dc02240f381e607cc11485de91d309541298229037a070c29c81f08bbf06f402a80688b3701a463340f3991e03ca2cac10b18861136624870d02b50d061148e80862f0f247bd42b586ba0d6c507414789561042079c0f3065a335c4d780f3056a277418b848d003200a44c58df118921c347568da3139903ce4e9835b01e6051c4ed40f3856a277407989af044e39342cd870f1316340c34a894b138e037c3a48db9055a0eb40608d2313490ad60798317091a26bc1a089db0b2a274c1ad85df199a1c3c38b8d030d52252c01c89c7134a037c211844d089e0eb415a8f011ef516564d7834113b623a4014898b00d216542cdc2291752041c0858f1d134916564f489db0b3616541aa835d1b422734275833f13c218bc2c4891091d30cb466b45df8682276c4d7898b199a1c5c114822b0d0e1a643c685f5134a041c683434189460c5a079c34113d2094c124831f062e26bc1148227125e23e447d88fd05c20c2c20483fb080e271c47488ff120203cc0a785df095623c47a68902925f094c124831f062e26bc034892f0946252c4ed89e90b36165411389c70c660c2c30b894c925f12ac0a3c103028d0d0618b835506b6274c49780691d6a389c1f58340925f0d6c4e989e904a6092418f8317135e0954114822711f60c2c4e380f30956389c79b81f1037903ce251893901e624f21a0c227068227341ae8d23125d253e00c8014925f27744d7825304ae089c4d28145021e24ba49cc9dd135e094c12b8227134a051408788f0862f24e44d7859b0b2a094c1248951062e271c35b89db093a253c634863692a33dc449cc93900d2252e0808ea1079227344a4c3c500dd24f62198f3e927704143168f40927326bc49c84a113d124e64e3825304920c5c11482271272252c4a882ab127924e6114822712722524159893a9273089c15282a71271253e114822712b63a144aa82a5129d3a16114822705520ad44a4495b8452089c4a58951055a256a6e9c4cd1ba539b61ae801717870e745e1870e9c8b093412c831a9aeb036c6ba4005800a00247474d8386ba2ffa14cc07305323d4a229c0df08a50d7e1af8cf088e72ccc6c184728e3312e42a443b98ce61c641dc4e438b8a167271dcc230926307203cc3dd00f108ee11d84d3032d38e672481229bd73df438640378a4600da2b2c10f0ac92f0e3798bc2991f06dc647452f86fa189c29744bb9af612ea03cc0791bd5145e00e83570e1e1c3438886f30dfa19e419c8a05006a12e426c81ab0a2d38ae2f3859c9057108c06d882a88a7186c2294ddd81d63652315c32b19ad1896312862a83bb12740ee4dc7893e305a63fc59718fd0f0e1e180750109032606480d29b53075c77f478d82161e347674d9780f2034a6c4c015034a09826b6cf37154126fe00d86f10df61bd4624867b0e2226fa6b5cd5d19f91e561b087949a1b185c6864795894e1e526a5c07301c6020a6a2c10b1d9d34ce1cd8d31894230ca39dc73b067134a624d8122937f37a41cd804b014e12344df42d9889e0a2c30482d899bf109c08d8e8499ab1bcc1c04c7181da31c264dc5d90baa1472647c227031d318e29c8c6284330b0c18d4137836a086205bc0b7026d3226162808298ef0d741ac8c0c968f038c5a34c558c2a3e12513c359144d304613a8c9a97b7049c6b04bbd89d638a41c68dad168a14741ee84d30bca14dc5478df2977704c42414535898e13a429a4bb78a4615225d0cf6707392d860db8eda969332fc20b85e51be5244630989108897) (q (ReplayFast.packedGroup 6 0x29c19b83391d9239c401a83ad07620ebc25683d1033a09cc0568cd90d122b4c3a68673007a109427045eb80a20d6400b801d1392271458b892316d239ec24e870f0e1a1c445478d030de61bf43838679014e02a419b83391d9239c42108035075a0ec41d784ad1ec22b4c01e80db0852113c2f586410aca2702501c5331d02156c2ae84d7099235ac2fe85ef0b3a10ec1be435186a22d22226c10b089a012a500c1151c5d27f637886f518921bf438885f51d0611a41cd49f98bfa342431849798bfe1922251c3890716128c216897893eb06840f849eb86ba3b3437a87111c71279e251842d07be1d0c6b08ec30056324204dcc830606050c0a48d390136034a4afc45905a618d248fc533038123b63028cfc8dd7025c23d81448ceb04041e2426f972209bc1aa835d0dd509be5c8826f0ce90eae080848884df23b453f83ab164a247c5cc849d04de2e7c01c8ae301b6108c4af8b871cf61c3c681844f0c1200f419186d10a4201bc1c4855f0972005c39d495f84de2e7c4768e2714fd247e13783bb173d23b61378b9f11da0eec5cc48ed923e23b4592491f84de2e7c24e8ccd0e1e1c3434a8c490f1a2b8c21c8d71020e2db2476c26f173e313c57189eb13ce377c5d1801b073a189e7378e528bcb0f7c1c580b5094e06cc1b08e250f2a368420b83cb09d217942ce8df3086e2eea2a9c5f5176a3992188c6210aa6189c5e4426f86222e1c4918b991722123c1378a7f11da2b8c08d8b6d13e923b603988ed164a03d41378a7f12462e645c8848f06222e1c48f836d00360cf45be8ead06ba1c3c388892d8de6388a48fc8ed164a09bc53f892317322e442478311170e361c083891f16da0cf45be491f91da2c946c3810704de29fc4918b991722123c1c18b6d16f923b64918b991722123c1378a7f08ca052c255891f15c623b406f895e91db248c5cc8b91091e09bc53f8465029612ac48f8ae301d601a4476491f822a052c23280bb01b630e40a186a10e5a247c0ac8749020224b415b812284df0c445c3826f13eb0d7c5be426f9722248c5cc83ab164a123c0378ead0e1e1c3438b8d030d2a1aa4137843d15c509be383841d01b609bc3a447739d1e3a72188c3110ceb368c5be431197220d5c188867514fe008c4fa467598d201ba188c9231732123c1ab867506222e94726870f0e1a1c5c68186950e0e1aa43b98a7f0756335c59283c501ae03ac3a4826f15c51dce37e8c49007630f474385670ee519d620e892317310c46188870f0dfe19fc5c8835b1ce23c841cd8b2508d20eac6218a7e86231bcc188835513f22df44fe8b2507562e4453f80171d9a02d419c83ad09723364571811b1b7e19d24ffc0230cd127f64fc8b7d06220d5400e8b910cd229fc6e2806e93f30d8c188c3110dd733c45be431186221bcc37549f58cd2364459246eb94fe2e44011834308ca0d5c3348b2501ea02d476683ad19b20214571807500e2046c1f48b6d091a1042188c6f307562c941888b91092e0d6c00e839b0e1a1c4437e8679069213646788b7d002e0ce466b8035097206ac2c1851886230eac59286950622035c0758ae319de0302188ce7d06210eae07a88f900c60c460378d9516f909be08780c108ea055c0ac82ed055209bc18886eb0dae0eaa4eec4a708722f6a4dbc01d151d25e61968d6707be0df42988e3c92bf39dc091494b865627d41df4947833607d40d84771853e1dc22e4c5c912be25e44b146699e422ed46f8461d81fa01a22f9cdf1176a3c8a2e4c63b13b916ce26985c8896312747a544a5894a2cb221ac0731b6d0f262d9894a87570bb42f9423b837208ea03cc43b00f109f621a83aa819700a4065418b81e626da0c1c1851471003600680508267251c35589728233113462e400d801a368c5d74117816a0f2466c400d82662bb401e835d002e0c8c50089fd04fa2cbc0c18ead0e1e1c3438886f31892280c33c8ecd06722a2c6f48e95075a006c5b6804d014e09cc0cd8119022e1874334800d0962062a0c1c27d165e280c5458a8903be27fc24689f900ce3b341d68b2d179a126c7a880b503052cb62168e62951312540914a0383b227e24ffc01b091a27e413e8b2f00ce0d7400b86f31ab603f4544461d80d61ae213ec9f902662bb413e8b2d02162db2099cbc5165e04cc13ec497093a2daa099c0eb178a2cbc4fc835d026601945458bcb073504ce1ae839b178a2cbc4fc835d140627fc38787110de619e476683ad17962a2c0398d23195e1874042836904fa04ca5e5c70d1892006c5b68df1020e33ac0ef4bc593f22ee603380e500812eb603980eb0872041c0674b6d80362f147564b6b979a0eec0ef4b2d83b22a2a544cd29179927e65b6805100de2a2c1ae89f9073927ee0e48d6e93f3006c3868c49009a362c0e48cf717ad267601d8c490d9e00246f8497d872a018c01381ef199d255e1928e8e899f04ec14d80d4867f1c3c4ce870c83bf32fc5e881df099e2eb20efc05112ae2ee419f81df196a2a240318b2d12462f2c4be8ccc92af27e44ab44c5898a374a4fcc32d196a2a241c78cbf17a20e245b5837d085e00a44fd89f9019613a46a48dd30c4e157a5b5ccbf0a662f424abc051196a2a240ef8063165a2f2c24e833f00ca2dac09184ab063a0c341b08956867f32fc5e8805106aa0d7419f8bac99af01940374cbf83be) (ReplayFast.packedGroup 6 0x248c53446298c5618a2567c35714cd18ae1bc836b008a06fc10788dc8c5329b45308a5f063a0c2444346238c4618a42f7454986ca1522214c41d0c26378a0f3c3890a66157c1e289751d02079c075862a81871bf4764801b1892013401d801708523b3419c856701852b361ad8ccc959706fc1038eda9593067c2b48790958f0bac661811d0d3f1a7c36e4ac5833607e40d8404b80962ed466649e79cd6279a1d3c3a7082d2b0e247841d1d752a3e1ae8e98951735ac2ae437d8a660e241be4a898bda0a42213c11b1d56109c62347638ec63aaa526c3570de21bd47468711091a399251cc0691ee10a5e29e82970385275e61c872c91eb17f464647198e32250447a836f070606fc5658ac703920d740378e93149923d638c8ac311ea250456781c715ce2b124a0c5331d0225d41c483c509a20be4315855e89df00b4277834e91eb23d46d18ac691eb1c644a08a4d00de23d4564801709a230c4565494191ea2b244a08c490e1a23d45648d571595250638c8ac3187a31740e48cf715a123d64a083610e322b2c6788ac700de0d7403488f492832b2c38c84d118d2399c0348ac706ba0d844a0892f13a713ec0c8467d8cfa01323c4cbb51e7507fe00d8e950cfa316a002c1cd0eae1d843af80050e121afc38a878903fe19741cf4137872a04da38ccacb16c21c646268ace8e33248c56681d9149a2b1430d8da3158e1c646a98ad08e330d7400b8523073a3bc438781ab198a1c640c849cd8e5616724d2c03b0d9d262e13885a5029e321c72a497b8b4a0e9439f42ff85fe36d247dc5ad1cb510de21b84808ecf0b5464640a3859e39e204ec0a3013919162d783c909861d1c362462b859a1d9a2f8c97919521572236c1050c5a269212bc01b0bf50876647821c84ab081c0c7422980363afc025421d8452275c079821d1316018c2ef421d88da275c4e9897b043a09544e6801714710956236825504ae0124017862a88db3d1447442e7991e0d0447d8588803f0d7477840058a461d5c384878b0ec21afc62481cd0f12316c02781ff1e120b9c002846d003e17c43224a7f861207fa537c7571892362a47dc8fb11d111fe23f8303014219342cc83e893d70d7400b801b073a394c5748ef10e1a066c1398c4913d6251a51cc35b13ff006c1ce8e5315d23bbc386819b04e631240d889eb80961ab44e5c2ef011e32024e4c35d15d1026600d8098877f0dbc29e83be825b04b42f0452f963e14bc58e49c78586070a4e2c6070bdd26fe2688588929f1de43bf48ff85e6082c18f478d85e6083418f477f84ea1782300c2e9051d163e3008c5e87671e043bd8747194e130c2c783b28edf01bc5bc46b98d7206940de46b99dfa070a066c23d019917ae1b583790abd0a46175829085bb0dc416e428784ea251a0fac1f5050d1536028835b174d14be249848f163514b659c849717d112be0bf831c894b129400680df01ba2b3a252c00d16b20364586447d99ae01a2219c47d08662ce406c8af488fb2eac57280db164d10ce06f80dd158d10961b4836d090d0f460ea8efd03890a1e0cd8c10819b02d40664141828234fc00641418c2e18545fa40cd9d620bcc14381bc8193050406480cc86c70de40e2428785e202d475840fd81fa0a1c58b836311fe2d8a1b1c36303be0f445b48051091e0d7400b8287162e109419b83ad016a03d41e28f6100de2b4c537811b16d910961b181df07a22da4028835d19910f461438b1701fa31ba1b1c43316c60a1c58b89cb138e0f442f28b64850f03f414386b716d10a1e028828714de10cc5b1806f01fa31a2143c28716c6006c07e8ddd089a2b4a143c0fd06c62d941ab8e7b17820a1c569836b195d0d8e24e832d1d5a0a1e07e870f0e1a1a54624878d15a601cc657836d1ae2041c4a7804a81fb014407e8b6908662d8c14383d116ca0d741b1847d1bbe2c5c034849d199a389c75a870d03be0f343838f63084911f607e8b69002e2dbc1e88b6506ba0c8c006806f073a148c537806915d21c3c01d89eb014e35ec1d6879503bd0a1e2198b6307a22d941b180fd16d20a1c037806913d60eb43bf800f016a1ae2143c43316c60f445b2838d06ba005c07e8b6906c6272c4e3852d08fa077c726870f0de60ce425c84eb0b060a1c28c447d88662d8c1e88b650712359c1b1852d071a13ac6d6858308fa15ea219c36319e103f607e837f16c510c61ab89fe81fb01442198b1700c629bc25480fd094a32842a681de81fb10cc58b84a900c629bc07e83d116ca005c028835d075a3b3437a89bf0e2205ac756876f086110ce1e88b6500a2052c0348cd7071e0cb400b835d06460e1c22089cb1392271c4e284a303be3c845e3870f0de63b341d684af15a610cc07880790a5e118a1b1c36106c62d941e88b6286a30f7c3a183511ac11536569811b15122db21a8c13106a1138600d8ef2895f125c2578f20884b10f456943d18bd601441ac842507360f4402883bb08632a240ef44258bd60f441ac8017003a272c4e3870f0e1a1c4437986fd0cf20cdc19c8ec91ce200cc25483ad097213641e680a71cc6104c218842f0bc615321e8c05116d2052c1e88d29051b005c1ac801d1cca2a3c387870d0e221bcc37e8679066e39c401a83af012209cc14683d487a3052c1ac8017003a0c944e489c51c9a123c387870d0e222a3c37986fd0cf2))) (q (ReplayFast.packedGroup 6 0x192c3278ea90bce180c23284790fee203440a80930fbe09e440582ad13e233fa3efc2f719160c640a58179054626143ef4b5f903e0de41b585010abd2d6640f828111052d2e330866311852c064118657104923ee2eb85f70bdd099613288fa8b030de41b88aed05021e342c042db994a2bb40ba82da959f226444d86531139210e567884295fb29b44114ad18a12063a50dca1b11ad29b640786611041286e46a866110fd26b643a88990cc2226a05fc0210b0e26b450d8341017d286e1bc836b0aba17542eb8a1b14bb238446d865b1105286e1638e2c935b161c010837906ee0cac1b889ad04a209742ea85d71d2e289447088db0c7a196432d8a1b1182220c672816f063511761bb836b080a102c22e4a4d91ba236c3308882945f28bc46049ad8b0e0de41b589ad0ab92906195832d17d20d6c5ef4a2f91ba197c46d49ad8656240c4d649fd91c2196c46d4903920624f24d6ce2d0b0e0dac19785fd16ce3d3a4d5c8e10cae2372496c0310fb118ae14082048347004400987b0815b068c278402186d6011c08080ad04de00844968c2716d218ac5aa40ad804202b44968b6519ae2acc1968c0d06f231dc00b81bf0392081c61e8cd50cfd24b65b2892d0b0e008433a8a4114860de41b5833106e2156c2ae85bd1a823574319492d8042290c1b8836b0cea048c1378b6916aa0c1c18e8a41140602b41968c7700d22d6443a42cd859a070a21fc2c9031d0e0633f892d0d01030e7098876815b00841958bf080432da4195832d004209bc0618c69078a01940568be716822a741ad892301d62fe45e08afc815b008413780c318d2019419680ad087e2aa400b83810dea1c4473d8923157110fe010826f018631a403280ad065a31dc00b83810de21bec37a8c490cf61c446218de902a23ab21c0c02104de030c1968c7706f20dac21f40ad865a31dc5b4837906d602b400b8381087f2ecc19c438196d20cb45a5837706e227f45268b5e81870084137836b065610fc51780470186040c0758a6c81872b44091802104de0dac0238a2f087e0cb45be838114ba03ac63b8ccd0e2219e438786f31a061c3419f8b15160226ac4d68d510185297624e80d715822aa46968e7b01d61c3c52e8d031d112df61b58d1687030cb463b837706e2304c55c8023002e19a461781b7149a0e02536ca9d17f2165457e4827904e0a9c154883c904f20a4157888685570aac41382b910e10aae15582ad107928be1b58e18887f00841378b69087e0764536443f96d20cb45a5802316fa0de421f40ef8392394a010cb6906560cb40f980ef00422d2c5a08b7d145e162403780ad170f008c5b7ced91ca528be5b4832d00422d2c1958b411e761c4433c8b7d002e00746e08034804303bc0f98b6906560cb40108be7145e19d4091831d060e1ea45b7835b10e92dbe0f98b6900d22d6628181e6945f2b440f9832b0042300c5b4862b82460c7418381c7105100861b58045004207cc0378b6900d100861e2802101de2da40f98675063a048c183862b06f203ac6b5462b86ae21d41bc836b0a06157a010cb6901de19d4079837706d60dc41968a2f00420c441bc836b195500861968a2f16d207cc18e8123060e03bc079837906d6304c24e80df038606fc0e4862b0bfa0a7c2af8b01137e00846e58aa88c570de41b5832f16ce391c31540ef96de07cc5b4837906560cb40778b5916962d0403780ad004610fa5accad1170d03be195832d16fa2e1c5ac8b7d03e60dac196835700de2aa4023810501de304c2ca8b00970f07cc5b48123063a0c1c4414b7d96d20cac1968b4b06ae2d025b7c37906d6363a5b5ceef1aca2f625b4c36b099502fe1bc836b017d2d961b5804496b30d6c5f34b498fca218c1588886849f093c65e4b2f824e3442596cdf51a312c9606f8d0c963f0ce465b8cb0962f17dc6a14aed8502084c6454ae985a209e41068dd695c717f431b4acf909e1984426462b865e1f944438b670c552b1e04782e519010bce1398e58840b0bcc102831e928f16b41188dfb128d287e17580bd143d1db613485ad05761db250fca1f1dc529a62e982470e520f6250fc6dd13971a6c070498784ee39624c2c0bd158d260e1348f128ebf02f43af49818ba2067c4e5496f82f6315a3afc08f158d1be66498cfe834f17640d382608d27362c0e68e1a813f176c04f468d92de25c433089588d13312429186cf0012316a339c53317a90bee6a482fa885b176c2ec834a86a312a421683508497093c12581488c530de41b58a1f008d02b656880ad06f20dac3148eb9008918a618e80ac8a9f0de426ec2f105e6071205fc6230ab902b657486290656298c1968a65159e0cbc1988983130e1344269859d0bce0cac5318a6b09720cb45328017003a0ce437d867b006a06ac136818f0656298c00b832d14ca00741b583390df619ec01980350dee318437886fd0d261be43af804701ae26044c28101124603ac5308a690e32186c2118451017e0ec41d780ad0d121a3433986b30692149426e854f15c606c2574cd6906d601a40224ae386f2071c53082c98592070a569c2970b3918a63148ad186d62b9a314ca610c5229ac1bc836b1052071c52f8045037e083c441462986f20ddc1b58371130e260c1e286750c52280c0e18555062217f4315c7670329155e26885568c53298453686290c2e) (q (ReplayFast.packedGroup 6 0x64c22c8b170769064e07f814101f2008425f819308ba1c7225fc021054a26ac1bc8331065e12fa07fc2a500420de4198832f0a1e03fc4d586b1097f16ec25f471d8af21f54362c031103d0b2616486b195a20652164c17d06f20b22318c02108b20b542e08c9d087d184646085b18cca236a21fc43f118e196c461443f8cca197447240ff817e03fc58b817d028211641528021076b238432e88c081ff17540a0817d06620cac19780ff127a1892166c8b90cca2332152c2a502fa0b341da82a301f221f405f832b00ae184442985b1087e1f8c442461185aa184444343b581f20b3443e80bf06560ed444382a500ae18462a38828887f21f442981931ab213ec362887f0e8e18a21dac2cd028211040be80f908b2116c43d8877110603e443e85af017e00841da88850cb222241d985f719fe18c42e08852876b21f42d784f710fe12b4261871d07690b360a0817d01f202fc01082cd087e11642de863110f617dc444865911061404442443f81f2220c07c8887017e0084198832b065e0cb402b86150c222e9c4f684d30a0e141428084f3101e221443f86530cbe09d40ce8345111221ec43c8c7d08fe0fdc3fa8862859b05f407c8379059a0b24443802106f2063c2848885149a194c3f08888859b0de4166414182fa05041bc80f9087e1ac4443443f804202fc21f832b0c1203e4198832f065a1f9c4428a4d0b9a194c2d0865f00ae222443d86130fd20644536850709a613cc13a8c7d10fe218c0ce834510f211fc1fb87f58ff225343e547e98a22290443a47e7854a1f8e280850f03210a9607c8882828305f40a082a4887f0cac1968be30c262f7a0a0c32b004202fc0a08379087e0cac01080bf02820de43f18509059206523f1c0210cc2182407c86ed86f229343f08b5e854b0de4152817d0d6302fc1668634854b0a94300c02111c6196c47380f9149a13361bc87e0861f20f401088e30cb6239c2eb82710b9a03e452682e7099a2314198832f104606440c781fb0b8a17bc63e84f30bce21c450d822105c2209c0ce81b10d5a1ac436b8c810dda330c300830f108604242bb8ea9100d1f860df87dd86f2283c30181c2854b0a943e081910a1e23723e0c50111b918a625684c2854b02fc1bc85b51aba18ba0bec0f9017e00843f282a502fa1fc431486630cba1fcc3fa85b51cc118a60be87f10fd6102c009846187fa02120bec2a501f21f9405f802104e21984332865b0fe61fac3fa86351cc2312c15185bf0b821f743f387e113161f040be84ab08ca11e467987e882fb1fac0be8798854b03e43f2802106ee0cc4195832f00220dc400984610c521fc4332865b0fd61fd43f784550bae25dc62585f705ce1f9c03080cf0fba18942f78c3f0b821f8c3f082a515ca2a044c5810b0f821e640be8b268c5303e43f28461017e0084198832f0baa18a43f5865d0fde1fd41738625162d18a607c87e508c2004c22a840b01091186010837706d611843f984630cc20ff43f844dd91b6238432988dc81f303e431489fd017e008419586350282237207cc4dd01f227f43dc862909ba27f405f802106f20ddc195801302d605ec6c38085010609e45a587ef10da200c05e8af915ca185446e83c70c692da632c88da96970bc475c831889bb0de40df89fd09ba082c3dc4b0186d6011a26ec3791602137418f4b01863a09e41418379002632240e149fd93fa0de40e182c31b4927f61bc874511aa276c6eb8279031d23561bc81be903711ec641480d8026020c1ff80888ebf0de43a2c20d037d191647f81be858f00841bc81bf038623fc2bb82c7050a160e2c18645118e194c46246458cb2197c473458391c6239432a88c28aeb1ffc3f588690ebe1f4205fcdc1017d153e198832d0aea30ea283c8750a9e141c52645798a9e293428388968a9f140c28089ac8a9b24b444d44e389c6239c32e88c489c7198c32b88c6899b198c33288e286232d2c4718665118902fe05f824589a220340c840bf848a206c4ba802106620cb426680bf12ee15e418085151ca2119446d82710cca23046258479100622c40498c5107f6229205fc4cd048a206c4ba80bf0a7e00841bb836b06620cac1b8832d09c60b9c2c18c3b0a9e2084466883b11aa239428884ad0cba226446187450622188c580834511660fdc1f587d7114e191442e8c8d0bfa1534437474586560cb42ed8a13068a22ca2a7c2710cb6234446c85a3095a3aba271c37906d6156a266c245103600842aa89fd099a0de4198832f097f31f40e14245903625d42a7802106f20dac197880f101a09142eb89770bee156c1a08b66848b221429f8889110619642aa851109f621ec43e887510fe168c25684bf0e8a1ce43a6877b0b461784122827709c61f2c1a283f710f12d7e472865711c5206e5af881a96030cac1968b7106122e9a40dc9750a9e14fc0108331065a203c4118afd1602198c2bc881f102e206c2c1850d0a023aa4355881110321fdc23284790b5212b440a84bf068a024c3a28c7507b12d8e0108887110a194c32f88891d5221ea3efc7df16c60c3459347df86120c2c58c454d854e15322a7c7df0a9e2d7e1bc836b0aba14142f5454f8fbe0a0405f83790a9e0c644f8c2c7038520361bc836b0a1e14242ad47df8fbe207c2aa81908fbf02fc0108823103e160c5af88210ca6197c412881705ee) (ReplayFast.packedGroup 6 0x1e0442786b3050e20f2134c18d115205f4471885f0b4e09ac10f80210c7613742c184f30a06235c567819d0b9e0ffc1f585e10fb222d43bc8091068a1d34640863f09c906360be88e310be169c13580e9110e008431d84dd0b0602fc0c688d70bc21de43a68269104606741478503159e0d642a687bd09ca0a0c0bf88ff0ad2213a147c8e304d6169c2f0877b190a146c20483c90fb109a6010817d0c76137405f85050a22233c19a8ace831b05f4010863b09ba02fc279818c8363060418f418d919e0cd427c889a82fb00840be818d07fa02fc203840b112e1f5415285090d89063646e8655118105f6286850102fa233c05f889b066a22a42878405031905f628082e702fa18ec0108655036222e41fe826908160ff4132c013010d06c628680210caa06c40fc8265114210143e8850f04cf00c440b426585ce05f431d83fd04d20ff428083db0a1e204a0fcc89107fa222a0d8c0210caa0b9c0be82850c7602fc1d68335112213dc2878895102209a442a81b107ea22320d8c267033a008432a80bf066a22442d485e9074a099433886b503f208c40d887cd054607cc25742698baa0de41bb8013081616ec2f7860705e237bc0424265895a173c3aa85911592087c110884510aa219410682c31bad07e613480bf066a19c472f882c82fb18ec07480bf004209941fe888310ee1404203887d066a21d2074c0bf00420c140be863b0cae099407489ab080e0ff428081f7913622a419a88ce82fb07dc473802102fa0c14471827103f2233c2d1828f0ade09b2147c1f711ce00840be8311060a238c13881f9119e0b244d683f3116a168c2e68ea905fa201c43882e50442024c3658021149a0a3c2888afc8593238c05f8021066a22a472c87790f0a1d3463a826d1d52201c17e887105920fac45a42c98b9a024c769819980420cc4196819909e2286c0cf834510860f6423286aa84db29342b185770ae6210c50d819f0f2107e61648021060a05f40fb88e7149a13cc50d831111c609c40fc826d15fa0a3c4d683010aee283c3278ea90c06119423c880710e222d41728221068a024c53442c980420c140be81f711ce238c1368afd108620f41388ac504e21ab435a86d70f0a1784198832f0b16167c6228c7d10e10a3e526819d0336286c2a7884284db00842828a4c83f305f401083050a0629320bec1f70f8207dc05f8021119e07e40be840711360cd41fe88a883f307dc46780bf0a1e1434411889b066a22a4202892c83ef0084331828f03f207dc14780bf07fa0b2417184070a9e0ed41fa83010aee283c754864f0bce180c232840b0a1e0b841d982e5061e204c45187cf113e09b4433430f866a206446487d3115e21ac136c26d033a02441a2822114d10b86408888b11261f344468865112a09b40ce85ab0122174c1d2822105c2314a171c2c9017e0a9421f42c980420c14198832f0a1216dc27a840b0a0226ac452881f0faa234c1fa8c7d04da17440ce88b110da0e94048822105c2091c39483d7068a15e20fbc28f004202fc0fb830f07fa0b2417189ab080e14041da42e3817e0de41b883f510363aa419585e70816101c17184f50a0215f2171c56305c6225c408888b1126223443285730b560e9411084578c822252171c457066a0b8c40c4457902600c43e742c9880e143c1648896876b2274468833511550c3e010866303f107de14780210cc607dc0fcc17d0a1e205c010817d0a1a2244187840500621f420fbc28f03f2143c14783fd03f20ed42808407017e13dc0fb88931032102c171c0310fa507de2d4854703ee0cd417141f7902221140fb889485c7211c40988a303ef07dc136819b095a1aba0fcc28f00420cc419789ab1096200c1fe83f505c6229445885d308ae232c28485b7103e102c63e826d033607e43ea886d029e08841548ac70d1d115e05f8335087f101c44b43b5851e101c41680bf0a020ff44198335105d0ece40083350ff50a3e0108661060a1bb2104c603141e235208fc11f0ae615dc50d819f1085047e0cc8021149a0cc419684f11436067c0ce884315fa0c04355820908ca07c4024811f0d3e0a3a0b4c30302d21baa195c30318810c3e05f802102fa228428082cd866a22e2164c0bf0a12143c152c8cb066a2292132c4e31112221c32a887a83270ed44414089802602242028082831b1f6444d8031104505f646e86631181050621f8d3a81ff180c50781be81f30ffc3e540d386ee004c069881b019d03a65af86610cb6239a05fc0bf01ae2c0205fc0f900420de41b5833106560cbc0be8141054a03fc05f818d08b2116c21f85d70bee064c46185b105ce25dc31285ef141606dc0744193804203e40be8141054a03fc05f818d08b210fc2fb85d708b61104198832f04e2199446088a105ce16943128c99059a0ecc2f0418d8622115c0c78a4d0a0a13ec50d818d0e961ce4338877b0326217413288e28327198467f885e831b063433088a9119e12b42d284c2831b233447185a90c5103a63ef80e91a7902fe05f81930b8a064205fc0bf0656008407f80f902fa05041528631149a015c0c686010cc223342a3883a832702fc195802101fe03e40be8141054a18c4526805706620cbc57e826d032213cc1878a1b0cc2182c0ce8b5f107631f40fd886f03621ab436b8c4481ff03fc2b082c9054a05040be80bf0042))))) (q (q (q (ReplayFast.packedGroup 6 0x218c15680e1082a21dc1e384aa81f3046c38c40e187e612ac43c844107f621dc11883b70e3e1b1a046c0e90042221432f887b00fa214c13585ad043e0174444846508f211ec43c87f90126038443182ad011a1f2c07c89ad028a1bbc095414581d22214135866d0e4504ae1fd887681f303a4442821f04d6038443180f90e521e0c67f40f981d2221404985cd0042293402e888907b20d1443f894d0ae60662070c09301d222142e68021149a01744448331065e180c63e82fd141e158c2b9884314360bbc0cf86cd048e1d4439487910dde21f42e18876811b03a402e88890042221432f887b08f221e423d87f90126119403e885304d60ffc628887680fb017407488890bae0084198832f044e03e444285a10cbe21ec03e87e5025617bc63e85e710c62d240b98879011a119423d87f901c20a44049814d0db61f2c39283ff0dde21da046c0e9065e0cc402e8889025631f44318221019203e444285a10042197c43d807d1692175c11385ef0bce034c2e68a4d017e05e43fc8b63060605a40a185630aee15cc0a287cb0092210c50d808d04ee0ba40cf86d50956074c3c7844103e6187c29f806e82f30cbc198805d01d222240958c7d019203e444285a10042197c43d807d0fca0ddc1b5810701c205343e583ff08c612aa0b9c32f066201740748889025631f407c88850b42008432f887b00fa1f94196847f07ee1fe4070814d0f9504ae07480c901f222142d080210cbe21ec03e87e500ba222405f837706d6164c2e385c5065621dc231887d0ff2112419a89ad07e612ac43c84651d6501f6074802100ba2224040887700fa26b41f988790256164c2e2832b10fa1fe404980e9110a0084526805d1112144457e82750bc231443bc84650e9a09b4324412b910a26b41f988790b9a293411385d706620cbc2f78c7d0bce218c11085070a2213e443e8afd143612b413a897b1dd901f6074808110ee03a405f833510fa04ac03e87ca82570084526850500622bf207cc0e91106143443a80e902de143c08f87ca819303a406480f9110604ac0b7c50110fa02fc2028877066a103443a412b9106140443e80bf0f9604ac43b83350a1a21d2095c4010a1e21d408fc031101d03e606480f902f2004c1fe817f010903e606480f906f2070c0b386b081f303e402e875f11c20c4c06482850022004c6a9864b0c9e047c1e88c7e823f0ddc1b8812b1e3103e6010805d0ebe238418a80c9017e0dc4009832d187e320c17e81db0c72318c4ba80f909fa225a07cc0f90c2e18541ac8c0e81f30d7402840c98042047c07c81730192197c02e816f034505ce10b8181145d03e608f802101d2293407c858516c503e607480c90042197c43d80f900ba03a40be8888823f0084064865f00ba03a40b9888910f6047c0bec4a71905047e01080c90cbe03a40b9887b023e05b43d4411f81d205cc01080c90cbe21ec07cc14b01c205dc3d440e181d21fe443185ed0042197c43d87e516920a4405e86db0dba1a6c070844910ee03e4175822100ba03a44448021149a023c08f8ea482e70084064865f02960174008801302e6035c0b78583145e1ec417b816b12de20c43ff87d1057a082443482210bda0bac54485750db6119475286e71cae15dc45d819f109105be010865f02e6052c0b7818102fe1ee43cd87bf0f2e05f410487a682fb023c17b87b9044217b415882eb0522261436d84651d4a1b9c72b85770f66067c3d1417382e605e40c0879882e7004400987eb02ea1ec20b3c2f104f20b0c18c40c980ba03a41bc888511ca0bdc064827902ce271c18c416781d22214010821904d228ba064c85d01d2221406482bb02e50326074888510ba09a4064816713061f5a0b9c7f102ea1eea0b3c021145e230c074888500ba23940a5816702e620143f884470412287c43740c9804203a4442805d11ca09a451783790d821b5c06487d702ce05cc40287f1151203fc43740c980ba239419680c9011e0244402847f11650326074888510ba052c3dd81750eda1fc202ec0e9004218ec0be858309ba017432988850192093c134c1810f75093e0108653043238b41788013063a0c7c1628d4c819305f4074802100ba194c442863b09ba160c1bc827901921e340c681c48433085c3dd418d84f20bc410c40c984f200843298379029605bc0bf8179100a1f5c3f8808f019221bc17882c30e8a0c62064c5e905620a4405e89850dba11bc34d88b301c211241f588a680bb00840be863b0b0603a4009888704d20b8c204805d02f2021202ec02102fa18ec26e858301d2221c0c6805d059e0b2465d405d849e00840be863b09ba03a4443818d04f21e342c182e304d20ddc1b5801106e2004c23184ab07e6122c17a8f0f063e0b0c10b805d0191093e010817d0c76137407488870592093a171c269115203a4443818d004205f431d84dd05ce160c05f8acf066a233c2e2828f1bde0334170c013010909a60be80e9110e008431d84dd04d20b2610b87bc84d318ec010817d09ba0b9c0748887031a171c147858304f209a418f428f86f20ddc12e82f1138909a60c087bc831b05f447180e9110e008431d84dd10be09ac2d3818d09f6235c28288cf1cb21de43bd874d190a2b2442789db054608c20c6c823031a22a40be885f004218ec26e858304d20fec41188cf11c609ac28d8e590a9e) (q (ReplayFast.packedGroup 6 0x30c0f08209045e215a104c19b03c209c42cf83350df208220f0c5c103c20cd442b82b3105d078610482b3106506ee2de88fa83430b9c0d0419b912e0b9c0dd819b042607840d0c1a101d107860cd81bb10ea22440f08898842721d4448889d0cba00820ddc19b16ca06ec0fc821305ee25bc44b82e711f616fc2da84188427066c448889d112e008432c87e3113107e65b2820b11a9066e0cd8896837701f444d419b837620440cd889904ea01f444d82131126168c2f087810d662264408882d050e21142a7851a833720445b282e7091a0cc419785d5081614041fa81f900fa1f34449888d0b5e226c13980910ba60e942da88fb0b3a22742f385fd10ca0884176821910ea087c1078845105a066c36c8c44843f01f444d85d505ce0cc419785b50b3a17f4432821f0c4620b40fd82a701f9087e03e889b0baa0b9c198832f0b6a16742fe88650442179c28088930b12158c27b845684332d941b5821703020c741698046837706ec2878898837713ec5b2821505ce01f444d8213112606ec43a818105020c742c0831f0b12097431141bb8b4601f444d802105ce09c432d85e1113a1dec47d8c850b8221540dd882c84270b9c1b585bd0aaa008447d889d0cb621d44af8046841b229c44c8335119908262de85c110b1081611385c10b390786332802083b7184444141d390f2119c444417f82fe20920d4c9f10639068e5b488c0834316d447d41998b7e23ea0bfc17f08d61fda0bfc46508ce028440a417d80de29f20bcc331065e089c72140ad86620cb405640a1865e0cb405083e882e706844f040e981d201f4443405d80fa0174473416f88d222da0b4c0171d7905862eb858e829b0e242af414584ee3c52096c2cb13f1028e0b080a281c30a1464540d3871a13ba03ec60900f9032664d8bbc80b702cc02d40bb885e0ef204dcc9b0969025e19289e4811b037c7ad407d80fa0084070808d145e026c10b809681370084070808d145e160c03e80c906f20c7404d82c705fa070a04dc02101c2023404bc01100261eec32f87b0811b0234204809700fa032402e8013013602ec18e8e2d031a322205dc2170f7d026e2668097811a01f4064805d0022238417b83f3028a173445880bb03e6025c42d818d1bde21b43f780d3044210243ea8277012204b44018ea908f6158c04d804919ba0784108884b103e066c720412d829a02f438c4097811a025c20487d4812f051402e88e100fa032417b812d06360a8c04b412d828a01f414182790faa216c67f877b190a260c15c8838811b0234096814581c2236a096c07d00ba038404688e105ee03240748331065a168444b812d06360a8c0a2881f04ea17843bc86d702d223c442541699072251c63d885b031a21b20a2c07d019203a444b812d06f208140df412d85062d6401887d4817701f402e88e105ee032418e831f05460a0c13c87d510b6025e0b98cfe811b038403e80c900ba02fc173808d0502084c57684fb040a0c7c47288d910a20bd4178828f0b9a16840cf880910e614141da85c710c209ac4a68168811b038403e80c9028a04b404b8821011a1684645831d04c60a0c13c82a30f8605e44054097812e226413a87ab042e322c18e87dd105a09e41518845128e215204bc4f305ee175c17380bf002202ec14183f70f1a322c0d4821704c2025c3dd85a107fe05bc63a894e82df0d643d7879b0ed61eb205dc0bb0fae09cc10c8c8b063a1f7413c82a3109a21744a3883a817700441b885a104ea05bc0e4817d19160c7413c80bb0bc21dec642817f00d23a9c030847b095505fe15189830f4902ee151827901761f220bec21700621e5a0b7c16f041a00c43e3416f84ea1684645831d04f20a8c3ee884102f21f1a096c0e100fa032402e802111ca2b3c41285a104ea05bc430812d10a208343c6831d05060a8c3ed81798bc205ce3bd8c85130504b602e802101c22b3c412816f10c2239413a85a100fa03240cd812d050605cc18d82a3128e20fa0b9c2750b9a0bd4178880910e60fdc45b877f01263b4c3c2416f80ba01f4066811e828b038402e80bf004205141da8acf104a00c40b4c3ff0fb505160b4807d0192038405f81450bd611f20a2c31d0546051413c87bb045e1e920b4c75f00f905163c68c8b042e1eec3ce87a10f4616840fa412d904a047e01887da81c3038402e88e1023e0cbc19885b918fa38b208fc0e1023e225c064807d050a017447082f7063604b42848eda825b0a9405f412b859a228208fc40d00fa0a1420080c900ba038447082f70636004c08f885b059e021208fc22d04c9038603e828500fa03243c688d48177251c3e2408d842e1e7203ec0e9011a220c0b787cb00fa143c08f407d81d20234441816f00fa004c43a8401010d0236074807d10a616b410f805d11120084197832d149a221432f826b10f602346418863055a02ec43c847f07d20fdc3fc825b0f96193c72b82310aee286c3608981108502ee01080e900ba222403e88530b5a2934442826b0cbe21ec0468c8310c60ab42f6812b01c22d8c0b485770176210c174812d1985038609580e9110a0084064805d111201f442985ad149a09ac32f887b011a320c43182ad01c226b405f87f907fe21dc19a887d09e6286c1a2876b0e421782095c02101d2032402e888900fa214c2d6888504d6197c43d808d1906) (ReplayFast.packedGroup 6 0x31600b80c4819f1d9c0cb40c586b63cec7778bd9145624e438687110b5e12b437e8679098239c40b4874b012209cc10040c386b6031205fc4d103cd02f61ae8bd88147368c59a801706ba028c5e18da3166a0d7400b806f18e62992056cd6317b1028e2688d6918d2079c03440a1802235fa04dc223044a199a044c0170675021e0088073019e10d46d9814881030d641ae8b7e80ff148c349407d9cee294a002c523000a152a008c011017d008601185f28023008400880e880c33994380834880bb145c1cd4013802e2722008c07d0026008400888e30802008404440118042017446280130bba004403085110806208c3ec8503119e0bcc3bd8783190a19bc03f80810fe60fb40a98145116901fe0108823119e168c13a823310bd01862ee808700bb004c1fe83fb0021004e182802116ca017417b8061002607e403f818103620c7403e827916b20a8c4718c9710bd021e010816680ff004c010806102cd004e02e8b6506f23ae417b8b65198e25bc009406180ba00845b2821700fa0184280850d03ed018603e802106f20dac00888e30a22140c2af85890aee208c454884f107a16940fa405d80420172009c01319b50086030807f010e028404d802081432c041698b6502ea07e418e409b832614340a040878026021c030840907f60212043c07f0042018422c8b6502ee101c043837706e20fcc255848b0146297416a86350a2236c2043c0610812004c1fd808680ff175c2fb819900c201fc285819480ff175c2fb8199031d0186056801100c2102c009809b08c20042030c013002216d42ea80bd0bde0cb40cd809b18ee01fc5b28061013e02840c9817b02d605bc1f780848143066c196809f18ee026c03f801116ca143c28080a102d605bc1f783b3076a11ac09540a18142061c1fc816e81432d940b280a10186099c3e840c382fe074c32e811e80c300440cd8b6506ee0dc421b848707de05ac0c9850100c102f60cd832d041102b600880890b6a066c19680ac8137004404485b500fe066c5b2832d02ea05dc010809b0a02064c056c20911f5026e010807f16ca05dc0af8175002202242da819b06ee0dc4196820911f6121c04f816f07de0186095806101850226074837700fe2d940ba816b030205ec008819b06e20cb403e88c5100e0b841f788b5090611a404f407f80222d9403e807f00ba03a4070821711b901fe0088b6506f201fc142864480ff01fc00885b506f20dac056809b0bee06842ad808908b618ba04dc011004202b404d850f0179026e04d8010817b0644056c07f0022140405e80ad0b6a23ec1a08b16817b0b5456840ad8042064c22c82450c69027e1ae8359180d022600885d5033603a40d0819915a20a9203fc07f0111026e0c983fd03750226044801080ff00445b2837904fe01fc32280e880ff00442ea822706620cbc2dd859d0bfa38b2030c65d0769004605e8b6500220dc401080ad14ba068c0c0807f042218ac14081b105ea0184034407f817a02b403f802103462d9452e818100ba0de41b8832d013e0c741058e011c8a026a056c07f017a01741b585550a0a02b431a804705aa063a056c0bd00ba02b422c8b00815b01fc05e805d0a0a00845b2837906e2050410b89bf1c022ba40c7409f85a2063a03fc0bd00fe078407f81790b7e2d941bc8377013e05dc0b6880d1b0e04b40e1409f817a01fc0108a5d05ce03fc0bc85bf065e11540cd83eb066212ac04f851b0bb2153c2ce85fd06c5027e1bb837109162974173832d16ca0854034835d06b204fc09e8a2903d901fe0bc80bd16ca0de41b8807f0302086428f80ad0c5615fa03fc0ff017a2d9404f807f02f62d9401081a3042e2524034409f833606a407f81790b7e02f4198832f013e00840d182e70b3a17f410687d7040a00c4410420596ca085c173836b050213ec10282dd0b12188c65c8046841b00840d1820d0cb21f444c387790e9a099c14084fb040a22ec5648848841b00840d187db10e609dc4c382210ef208340188824841b1f6c5b2821705ce0a0427d88d9040a0b7442885891302188c40482f51a1508165b280130f1a2ba40ba80828347068c47041e1828200820d4c179017a233401088d10cb6196443e88b90432232a0b7c1a9118e05bc40441a983521ffc23387fc835311ac23788ac82f302f402e40ff817a01740cd81bb017a0ed41068b6506f203fc0618217004219640958181035103fe32d8020815b147c0568514817b081407f80bd02f2147c5b280e903c20bdc10881b084130d745134205817a05e40b341e181d20a0428f41db86b20d7460441bb854a066a0ccc331065e08120bcc0ff017a066c15a8199054903fe05e85d701fe17dc0dd81790492094c10e81f303c2216c13581db11060c641518c9483b703fc05e83050376087412985f7004219340ed830d094e062a0f0c0bd11b5059e517802081ff01f446e80bd8bae2d9417381e105ee085c4b7802100fa08240dd87d911c603fc42f827902ce05e4645831910e2179c0a5818102d605d415188c5100e1fcc04780bd0522261436e8491139503fe17381bb06f203fc1168b6500fa0aac16d8c97104508260f0807d16ca085c17b896f04121f6447188cf130e1dec64282131a36217a109cb65042e0de40b381c284130de44bb81be83c30b9c0cd80e911f606640dd85c1041a))) (q (ReplayFast.packedGroup 6 0xc941ab8e7b0e1a312437e812d0076008c5e0804b0cd230f47438b11020e159c70a8d70825b39ec388867915760d5c00e814d002e072a084c05d014600dc6158ab508622fd2067c227157d017623280a306b6007402e80c3006e019610f8a9880bb0d6c0518037156a0854699403798d2033c0344003806e000a012ce8112ea065417c819104f607b401281a88007028c084805d1b4614fc1928acd0e1e340c032852303b23da44d7812d1aa235ec0018eef03563b6c7068ae4825b2ddc57b895b0449019656687110cf21c3437e870f0de614fc24e806517fa07645bd8e0d045a2bea032c15100dd01766d1810901460174051849d159a1c3c38686fd140a0194096414d802e2f1a096c707064a26bc5fd841d1c1a2be42b280b080cb0d6c0518acd0e1a1bf473883cd0e1e340c24e8325078a134406b824700ca2b0c3a483ad0c1216340a685210976000c4db80a70259019606180eb15ed017624e8acd0e1e1c3438886f30dfa19e402e81f300ca08446348c0080bb017410640ef802e0d6c777819d01dd0176268805c841b01bc600405d959a1c3c24e8325078a091c075805d15f504266d1820d0a7e0c9405181090a4626bc5f98f230e1a3d247068af4821330b45fb849700de0424732420d9b4602fc1068bf482131c3c386871103e61bcc37e8679042100de01b8383021214fc0518213093a2b343878d03048a256c10c842303b201bc01c8ad4848b03cc0ec853f00de2b3438886790e1e340c24e835b070600e41228001075a3dbc4d380a519c23c1a122c32515ca3da45d8421386b60e0c1b780a30426076429f806f16ea0c1c0e38d551509084e1ad80f303b20e0c29f806f14322eac1ce81b30e2219e400083cb1dd2131c5694037821200dc05142058c36152410c40379b46386401b853f040a0c94573803904263da4572895b15a9084e5bd895b176100de1ad853f040a07645fb8b75073a1c5435e8ae7175634d40e381ab1ac600da102ccd700890426122810883c30e241c18bf48213028c08484a1093a368c5fc4109864a028c1ad810907120e0c1cd8a1d144230045fa870f0e1a340c37e89391ce2136c01c8af901b60782084cda306b6119405180bf143a28846008bf503b233345bc870f0e1a1c5c49c8d030dfa1aa426f8e7115ce00e4252800d15f234641098f6f0212043410242479a060f1406b80b108461484227860902990836024820d00dd091623280c282a307cc10840a9892e0d5c6f48151015217d47058a4483330e1c29c81988187005c061415382a6148c1ab839d0e2a1da43c580170cd627fa119c0690d6d07d60fa826f061603f2118c24d036108be30d849d02b61c3c6818cc51af908b6192849d073e1c3c20e87170d521c34383869512b6036c7be810f01823dac321421f9782012c083821e844f008c24e8c0106ae154c3348bc1020e30d46d38b12844b39dc0ef42239b4e2c32110c61b0c6a250a10fcf0b15f1086630d8cf4842f368c5fa421580461c346248df112a217d46158bad1619084e1838f8884230d5c00e8017136e281401a874f067102662598151013108360ec8ab484130c9400b89b71d9a026c102cdfd1d8d080605383ad1ec107e61c48f4e83ef0d5c55b80230aa619a40a08c2c83eb0c1c5254147875a029c0a341e1884602c47b7844f0a5616ac1d283b883a7282413741ad9502294c21181691539017600b8e7b0e1e1c3424e805c8283041c0858da7161d02c601e89f280bb0d5c3798337075e0ec41d6833909721bf429f8325003a05047778939136e39c40d581ad018613642e880a7079a03bc232841d025a017428c8407117a026c05886d0825b12ac09640ad8a46008c01d8325073a05fc72984bb0e1e1c340e8809718921bf420f85f5068e024c056401180220bea0ddc01105fd06c60088d88813b004404e4095802202520d4c0111b55068e00884c48343004467d419b802231620ccc0111c9d065e0088e1e802b004400a41938e1a3b5a0c3c4b116b905fe6f5839c82f7073472941798e1a3124795417586ae2e1a0b7c0fd084609bc0b4ca090c2e126c782416791da070a0b2cd731b01054e3c48c5c82930eb45614145883a123c2274059802225d474081e700b201541be80150c0a0ea45b3413d8a662a2a08ec03b064a1c3c38687110de6312437e8679187a281421085670d9d03a624d8b408147028c26a80e8815b051408e40a39246028c074813d06b6355c38686fd1ce2312400e8325036e02b459c8b3d1aa62cfc0ec85231efa298c01d8e530bea12ec36781d10126047420f81458d3a1c941ea40ad86b6005c056413d924604f20a0c35b17b228ac79d89391dde12b42d78711033a19e4357827302d104f607480cf878a0e246cd81b71e8e134429880ce825b1044286841281d3248c07440ef97b228ac2d78dc881d3028c0748da301dd047e67c859a81df03bc58c801706b62daa077c11f003a0d6c096801701dd04b62b1801d06b63bbc6ab8939035e1c3438886fd0cf239c40198091025603be67c8cf701de298a095c2bf17b1047e08f83251aae1c3c3868cc50256000c00b8b3d167e255c7be8f8708361c647348b268257047c1ad83251dde355c0d5870f0e1a3314379819109720ce459e8b3f1efa3e1c38c8e77164d047e1ad89ef167103fe24d826e81d302fc070c06918d1) (q (ReplayFast.packedGroup 6 0x59a0abc38f02ad07861c381e0841b00ec344420986c20d420fece8b13cd07de2cb877081930d8406441ef807638420eece8111ea06520e5c3890ab506be0518b42835312ac0ba890883433bdc238417582ea06840d48dc7169d06760ce8a971676042c57b419d81f2298c0878a5281a70e34069842d033905d60ba8e3b16a906a624c84911699068625084b1092a2d5a0cfc52f092e3dd20cecdf31a4a098203dc07b031d061e0398f1b168d05e6184895880cb0194137417583ba061a0b0c01b0cfa3a520a2c7590289055e014892f07e60d4a0a9c3cd08e105461e683551b5905365048be68293046c2478b6c82831a8c35086951892381a09bc24b1e1d03de5c08bc115ad02be11e80f7015e3a42096c389027904ae24c821a8223008c088411f9a1a39fc77340f9822a03e208ec1310c8d0466186849f02b1044e08d81648223042c0b2410980a207d468f8b1a81ff134470b4083847a03dc04140ef88460b02067c4d112ea2f3c74040c58ea61ba2060c70d03a502ce6bc81928133120c20b85e302c1019624a8b768043008455a406181ca250202ec41d091e3c1476b405b8ede29ea025c391034214e40b34037893a028a001c9230005009e1e280f501c100763528366800703041ad8003004e05d403040038686000c07a83c5006e009c6d1801d00c23cac624870d1dca0e6a01bc05d003a085a013c35b004e00740308563006d009e00e818500c20d0c00180f500960e540218063120223e401081ef004e2be463680571446333c211836f00b6041c0978bfb091e393438686fd0e0e281423a84d91e4d012e00e80611b46371454c401d80c2354c1ad809900960d0c00180f51b4608ac030806506b614fc00e80b3002e01bc0628a790b963932062c14b08ca03fc14640b381ea29c44e7804300c625f41cc8ad519a63b7c0598b77001e03f404280dd029101961ad806481873b845a34091838e037449340658686000c0a580610ac6012c032839d0e1a1bf473883cd12721c4433c80f51b4608ac2738cf90a72011c67b81c3132626541b4836d039207940488a97091e0f3c0618a8100020a5c6a340c38e2a1af43878cc51a06186c0e38d37018615440fe85270b5e1902048c9950456313c2538481090630fc11a81ba80cb0e7438686fd1ce224e43888679002e281c7778091035e04aa025cda300c2019402540c38c36112c69b40c18686364c001409980460d0c00180f50181024e1b7804680c30d0c00180f51e060d0c00180f51a0a01846d180930686000c07a801d06b6355c38786f30132030672980ad839202a671f804681330d6c3078a9a81270d0c00180f51a0a0d6c1ce87110cf21c3c379801d0686000c07a814b064a024c0bf80b5015a02645278f3314e10266192835b02fe0e7438886790e1e1bcc6628523003a34dc04c801719463bbc03981ab1db6294204cca530f0e2a02049c35b073a1c3437e8e710e2219e438786f3012629dc54a8017066e0ce45038eef0b5e1a2a049c35b073a1c346248d8b02a62dd2030c05d0686000c07a8da300c234141a1800301ea052c0498f0306b62e545bc89e313be29ec08e839c81270d6c1ce870d189231740628a9880c301746d18037180101761a18ddf000500de07789388007000c03080a3006e12740bc839e806f354c08f835b00c2028c01b8ccd00ba1c4433c870d0dfa1c3c3798d03093a256c10c842319f22634067405d999a1c4433c870d0dfa1c3c37986951a06127467c8539038601a4020828b1ee2017406b8d7701822644540898f1b023dbc29285271ce2024c4e0406180c201961ad8b8680c3368c025c35b13de33e454a4037814600dc025806119e20d5403240619b8a028c01b8061009501960bc8ccc80c30d6c01180490cd2030c032404b9b463714698802317ea0d5c3348c2b0aa6041c0858222806f368c67c80a301e600dc2b18dc5153239ec38886790e1a1bf438786f306ae127400e8211002e3b345028339006a0ec47c54037806e371455a40379b4637145fa8a470042335c09b402180de2fd2001c0030042028c6d180370076008c025849d089a018408c839f0e1e1c346818cc5012e312420d85f5020e054c6b88ad5036e064476d84b9040a2b92030c0370046012c226802300c22bec1ad8ba90cd2041c6d38bfc80c31274011803b06ae39ec03085530cd21c3c38685d10222044c3798c490dfa30f4741819f0411012e01b804b0046054c1ad8d571ca61c340e48c49037e25441b78e3515e9012e5fb802306ae19a4616801703ee050404c85f5097a19fc34086f30cf202a47664037806e012c291849d073e1c543b4878b0e2e1aa438886790e1a1bf438786f31a060c947b480cf0212294c075804706da35c40838b61025a2a02084c523093a0e7c38a87690f161c4433c870d0dfa1c3c3798d03064a3da4084412d81be114c100815682130d5c24e801d1d9a3a8c1d680a700023d844bf8a5108420862067c49d00d201744ad821914e22624210405d80ba3dc4540405d86ae3dc468a8a5080972a6c73d87110cf21c3437e870f0de60d5c24e8ecd04220eb44ad8001151900de54a8ab706ae0e7438886790e1a1bf438786f30a460c9400e80171d9a39c47518339075a024405384bd1ec2382c7a48a588043000c6d1805d0212028c01b80cf00962fec0108a988097) (ReplayFast.packedGroup 6 0x2a440a28be0824707640e58d93028e371454c8bfb167a006c091414788822ff459f8a9b18020f1427081150036035c1e68ba91c4237e41aa8146839707640e58d5317fa2cfc0a28a9a84332cec54b859515ed083659f8a9b0b2a2bea0e5c1d91aa6019c5fe8a9b1dbe01045dc848f0396035c4eb8afa83f7380c71241f987160d8421685e4813f027c63841f79f0e07343b086bf1a5507d606f849303e9035617882f501a907d608a8b2d1401065e1c5819683d7000c5ef41a19dae1074106870c83371d6c3484181950203bc52941779d3e33da0b1c5211bcd05863968f6e8167125c0598a7682af09bc03ec92300f9054629d8a12803f005c00f4145803617ca04fc435177e1e1a03ecda300fa027c601412389c2054433440f3873e1c3462487071b160684600409f80fa027c61940b3822a2db204fc09f016601bc03e8ac1091e005c1ae8149151e3b0419b8201162903167078f608167309c03ecda302462fe409181611b46027c03e8ed70e1e1a54662870d016601a467c80c500520054035814501e62ec473b8b3f1f222bea0a2c1c7045e3e1c59f40c58006028c5f2895b0a462e9c73b8af1021e35d203ec09f02c2048c6d18ed70e1a107424780c502ae107476b870d018a123c474807d0f6e22fc41b818102ee220402381fb06de20740cd8de680fb107476b870d018a1c3c662814503362a6c7c38f7d00fa2a02062cc490006031400d820d009a3b645f2415780c61ddc0b1890e828b3b5c3868c49083a26942908cb281671edc05940f3883a123c0a2836102ae03cc75a41cb95f603bc5d840c580062a440218063018a2bc43db8f7d17c9068620e848f0a723404275838d039215ec026863b00320682091c12300de05846568ab881671ed4059804111ee035c2a2805c8247058404f8ed70e1e1bcc09180170445048e09181b9838e08820d1c53903d63402062c06300863b7c06241619b462fc460e806f1566058404f841d00de02ec474819b1851067602380a906de070c6f382f91e1a14720cdc361019206e40694161813e107405d8c2918ee33dc0e4816081770c8c05d8d8a82c3006c00b804d02c22bac33f40d399ee07a406941898cfe013a0bcc36f1bcd03ce26c83cd01e5051645e88bf1d1d04de75a818918d5030e21a80c282670514726412d9a3a379a095c1151eb904161838a2c81e71c1c3848472813f09bc08280f31846027c55e8bff062e30da04fc09f1c52006455e8d8313f6394a04fc00315462f8400d809f16dd041608280f381e6308a082c06f17fd03ce1c1833d0006305205dc68703dd01e610f8079025603cc05d8b4f02ea04ca079c0f30256087c09684a1026e0412096c0f30256087c25584a1045903ce095821f01e602ee05d80f1025904de1c4819c8257248c09540bd802e02f2095c079043e05d425580f30cea077c634830b12b2082c0fc40f3843e12ac0ba8079169e07dc59d4079924601e2078c0f1078902ee316893b01761754128825d0bae0c7c2e4407980f2126410f84ab0cea07d403c80f30cea0144185821f095612646e283890be204ac60d863d12ba07645558115026e24d2095cdc500a20c2c24c817901be371409581d9156104ae08a8d0f1bea04aa0bcc63d043101e6079821f1b8a2d4c31e817900f219cc18e8109034501e610f80f302f219cc1c289b90316371470b8a030336135c6de813d09920e5c31080790b3905e625581751b8a2d4c31e821912e6193c3288ca90d56254c4b882a90efa0142079c92301e5041611381f481e7041407981f3092a087c099c4ab045903ce24a821f014605e411581790c7a087c082849501e6371409981cb09563a9c1228309062e2982122c1f3063a068e1c485f112c504ce0f9821f1b8a298c4da81cd026612ac05d831d0fbe258c355894482f3087c0828dc513860e240f9849501e605e405d831d16620c244ac819d8a660f1422c855c82f337140f984ab0cea0c740bc8b30820b248c0ce40bb870a2f54316810506ea02ec0d18558844f0e14236419d892a087c6e284ab033a0764113822d8cea07d618e81f512b1089e6e282271645072e1c485f112e5067624a819d039618f44b982190c9e1944373864919520b7c18189530bce25c43468933055207dc087814f1986000c48c86db07f21014392896d0ed625aa0fbc0a306c20d744b341cb892a22fc45e81cb0cea09120e5cb5b002e0d740598bd90a4212e40e5419d892a03cc116863d12e6193c32486ab0606164c49981f70339091624a8ead0e1e1c346818c491a1e2adc5928a8c845b2a6c5fb8b3f022a310c34186a7011a19d45d8422b873e054e1c780290c7a12540a942278c7a12540518029071e0e7c0a9c70d02a615c438381c909b231ac23b835282a70e3c01484950c7a1c5438685710ed21c1c26c8d5f06a60d940a941c58ca225e435581c4844b000c5b8422386ba3dca10fc8f901fd086e75f8d8a83f30e2429981f90aba247c2fe8c9e843325cc3738958842b3aac3a08cde83bb2ff454d8eab15f503fe10a8dc50b1a3a044ba82f913ea03fc74085fd03ba3b6c64f40e781ce365a10bc3dd0695077677481dc842b03fc0db858d141623f474085fd059618ca109c32304ad084624d849517e5066e29985568223036c088404b8336012a02cc34100b107f61b081fc83ef16640fb416786f6)))) (q (q (ReplayFast.packedGroup 6 0x1c41ae839d0e2219e438786f306ba3cd403980b880e30d7400b8a2b075a0e7438886790e1e331418b832300e2000454381c718aa2ae2038c17f1f0e0004528400d83e601bc1998183154a0034007cd8d004100361d68695064602d407a8f610116021452d800f00d601c4058852101c2003411b81bf008e070c1b4829306c2069c1a740e181ba344c6dd402d86aa1d0c299802d038637944ba40b98032005204cc0990167004c0f9802680c301840344099817a12e40f3408f86c206a2043c4a702be05c404c848480cb02e456d405b81d6021c023401392460524032805d0006023c037847d00b62c745c08b9514ee02cc009813d1725016e03780e1033e3ab438780f706ba005c3798339066601bc1918cad14be016c52740f781d632bc043c36d010d0386037800301c203f407b81d314e63cdc53e40f780de000c1ae81231e6e03dc539405b9a0612742118bc101b602c4739805a8247056c0be40fd81463cdc59140e197a6158c1ae81eb038a004c5e08b20811f000c0a4806500ba371407e8b1d17022e5c0478b93024602ca047c06501fa052404780e081fb0174032814902de067c33a80fd087a06041ae80171d5a1c3c379833909720e2429981cb0abe2b74304813282df052403280e102de00e40018e2715ad05be33a80fd007206040b741498292019402e81d100de32b453b4149832a019402e81d1002e0d7407a8149195a01bc0018a73016a28ac1d681e18a8238a20a4c01706ba02d40fd814903c2071656f81c515c1052601d835d064605242118b9d17422e6a0fdc1eb03c328cc7b0419580ca017400181d100de065479b8b8314e6000c00d89d113aa0d7462781e115ad06560378003032a2e0c53981c5170906561ae89dd032a07ae03783330646016c0be817f149d078613786271c91074603288f9004d023e001808e827b3cdc5cb406d80da0f5a047ce271701007e4ba820f0279004e291835d073a1c543b4878b0e1a312400d801f002619ac7298c43011e09cc0e881cf0d91074e00b835d1b4e041c75b8c43014e19fc4988f6083970c8c756870f1a06108c79880b0838b00ec00b835d0646148c1ce8ba1145619ac3878715088633143b48f850f1627aa0d6c3df0915065600b835d1456004c078c3ad014e1e52032ce6d00bb06546d1800316e203c47978da3032a01745ba822514e2273c10e81cb00ca0e7c3868e6b18922854621405980b231a2078cda3032a08940ca8da3035a03c2091c19304dd03c60ca805d1b462dd4112812316f2128c5bd8a7116f22ddc1378065042a03c456a412394e2006c4e7821d0396048c58c84a904de2ddc29f8b7b0c7a12542c481c512e5072e10481fc83830a5c0e58efa835b2dec7138b7704de0194115419580ba06b441a81d900ba06540d6cda3124607aa0cac05d032a078468b819503c20d7c5fa843d0b0e0f14080813c832b0d7c4918a951b262ce45fb801b0be62fcc1ef838b06c2368426c819518863824083809515e90656291868518921da4386856b0ada0e7c31d81c9091a31940df40ff8b0e03fa086c3611c4a129c1ef8da1005a064427a84d3074e103a060c763001617ea02ec0c100ba368c112407981b601e2060c10d1e5e0302086c0c11b4601747138b77091e043458c89f715aa0d8475a83cd1ec61cf438981fa8327054c788410d96ee10742478b7b071e00a403188f916f2148c3b2863d04dd03066d1805d018229c400d838d09d60d8479b8dad16ee0f3429c810c8183368c02e8a7101822c6424e8193032a041c1144195812a2b5419f81d283272c64538801b024717cc5bb40c180ba368c06089cf043a1792060c05d14e2030402e8b77091e29c40c9812315a9064e07a8d7106da011a060c107188631240604169922e05a448a418181be037438c4169855e246a0adc59515c10436247841d03263124383804d08e207247c040799aea043403c41299b9a361a02ec4d500b9048e75f8eaa817302e438240e9954e37145524077877e0e2c4a5405d9b26076410e812300ba11040948719084601dc2198b2702d22d0203bc05d00ee19d459e40778546298c01d8719136226cc03b81c903a203a403c80d7015101e62918423073e1dcc387870d06520c9c6818d77089e31e430c807882530874091805d0252056c0c0859515f20e242c3813c8303110421981ac82b70174094849d0cea040454c8af900363824211810b01b619fc0a0815902ca340c18282d8825312741cf870f1a0604a40c0859515ca114c1d68cc5040a12e4291870d028e08644d3800315e201dc0e481bf032a09f41218d1c825304047b8804706de04a46aa8076825312741cf870d0a46294c7b480db1aee1fb4145820f038101e630686de80bb076402e815b01462cf42c383890a6604a403c8b4082b7083400d805d02b617cc3868c491886041c21e8f0a841b017421e8a9880bb076402e41fb82b63b5c0518e27167502561c581fa80bb39dc02e80eb015a01de00d820c80bb000c4ca8a6315222a0424e815b01be186c387805d1a06331454b8205097236a40c881b5026a01dc04a83e6841b394c02683550d0a31243b4870d1666056c76b84d90146368459d4147883a2672091c21d03b2364c0918d53028d072e11d859c828f000c512820d17ca06dc712818f028b36a4594412383b2048c6c980a30006) (q (ReplayFast.packedGroup 6 0x1cc26781f104be08c2084c10b021107766fb8c42828b063c0a280a083a739dc02840ed816219fc59540e7839212e458f409f81da027a04acf370129038e21d80e68187038c06140f981f204f2084c11501310006000810883a300047a141cb800230920e2c001135107060008a3a8373000451b4051800201420d4c0011469069e0008a30834700045a941a1800228f20cfc001148506760008a3e832b00044dc4193800226620c2c001181105fe0008c1e82fb0004613417b80022d420b8c001171905be0008b7282c700045c7415f80022e220adc00113b1054e0008c1882a3000460e414d8002305a0a4c001184504f60008b4e826f00045f6413380022f72091c00117d104360008bea81fb00045f840fb80022cda079c001152503be0008a1681d300045f740e180023082069c0011835032e0008b8a817b000458d40b980022d32059c00115e502b60008a5681470004583409b80022c2204cc0011609023e0008b02810f0004585408580022bfa03ec00115b101e60008c0a80e30004602406f80022dfa036c001156101760008a6680af0004556404380022aaa01bc001132d00860008a9e80270004557400f80022aca006c00114e900160e18dc30029000e2e08ae2800300840008003001e368c0098be11522006c0028be7092a0e7c3868c491dd50016000805d00062a440068be5034200145ef4013801e000402e81f306c2004c4748d2701a500d607d80468027003c000805d03e6004c000805d001e00846d180350036003401b85f30086086c0d08056808700040368b3f0e1a31240ee804d01ca02b201bc00100ba003c0108da3006a2ff45f9806f043500d6000805d03e600d40098a94806b000454d8a97001a01740f9853f1dae1c3c3868cc51f0e2a0414b8e7714a63df454d8a970b122a74324863d11bd003e010800100ba000c6d1800f17c200d45ef8ea719ce2e9c0d784971e461c5c35486bb1cd62bc201acda30002000c007803719f22f92007c9231b323d141b08eb507c60f7406584e909da3cbc6d180210002010c00780350a59003e26c8001001a0e7c38a870d0ed21c1c0388b3f1672003c5994071801a000402e84e909da000c0a881f30a7e01c40c9815709e6274a038cf45000201740068bf712b607045d840438002008402e800302a200345f98b3b12b607040ef402180423cdc01080430716000402e81f3001a14fc1b083df1b4210b4274858911d201c40348087021a13fc0ce40718bbe01141b781bf05f23c32021ce270043010c03880010006008403c8a9117ca0016000805d0006283400681f31d4e367c0028d65125101e61bf8021808601c4000805d0006368c5488bdf00422f92021c3bb00e200040018da317be2f9401bc00100ba000c0f9800d006e018c0218edf15e22e9c6cf803d08461e7c4854037801a148c000805d0006284450681af006e256c5d38e7715e200f403c4071833233e400080031b462a445ef801b1db20004001804d18921c340a6406d97ee3b5c5fe40618b12055a02bc21117f100360008003001a015c6d18be280af0f14634800100ba07cc05f80608043086c24d8be680330d846d0400f839204da006cda3001a000402e81f3001e004e1c38ccb0c3a0112007c00d00da000454c805700ba2fd40098bfb001e03ca009cf37000201740368bf50a6a003454c801b144606140f98c0102f6086c1aa849d1b422cf426c810d02c61a4a006c92306be0124036800100ba07cc0108013180200345fd80191dad00360368049001901b603680b280df123c668406d8a76016201ac48f093a2cea00cc05703e62fec0a9807c8027015c0d18a98801f07cc02b8bfb092a01f2006c0011c4e2a62000ccad001a004c0f98099000211f435b400d802607cc04c800108fa0d74006808f03e60d74007400d802600340f98099000211f4037800301462a847b8895b1505003e79b85f8801b004c0f98099000211f400686b703e601bc55f800301d22ad400c81f300de01c2000cd8d002602640f9806f0006005c1ae800d00022adc550839d17b21c4425c8e290cf23d5a000c013001e02640f9806f0006005c1ae803514560eb455480b51ec2000452a4035813200341ae80170026003c036808503e600661c6806f002e0d74191836109d638a46d6842d042e006405c83a11e2e1cec3868711075e0ec425c8679006a06ac5a2851b05ce0fd42f1888f12ca14dc04d8641096e38aa05cc48f09362af2042c1f300de2f6425c8ee90b1206e4546406d802602640f9806f00060034042800d0132004c007806d1e6e07cc0378003189e295455480018846000c00b835d1c92184c24d870f0e221ccc6818679075a03bc0008a8280db07cc037806c810b35b455b406d80062a9c4d089a30bc9003e04c801303e60034199806d001d01c600180e91e6e2afa036c1f300de2afc00180e906ba3cdc55d8e4d0e1e1bcc76680b5075a03d40f0400d802607cc04c800d08fa01bc03686b700e101b6006835d073a1c4433c870d0e0e1c3c0f98317066601b435b802080db01bc5358003154a02f41ae8017145616bc3798323093a0ebc0368a5b1e7203da036c99f13362a9434a80b101b614a4295873f0e46021455d842b00da3d8a042c46507be0f4c1b08906801b0d7400b8a2b073a1c3c0f9806f00060c5c0068d8d00e3) (ReplayFast.packedGroup 6 0x331404180930146148c7c3820d00a20eac0594093806a020c232800300fa362c341873d0236030c0304083949201f4001867500a207d400d80831bbe1c6203ec003012619d473b83ab02e201f40b78523064602c4003867f017a000475580ca812701240288093004e05c2049c09302b6087400180350092148c04a807d01d6026c05e807903c2032a04dc0eb00e6000c291815b043a00ec62780b5022e032c66c8dd9003605bc1e08d1d041a1a1c6d740958006148c06e80950002006c06080ca812b01240344093800631a40b8804101d603d403e80bd00130024003c4230a4603b40f780070d32351203ccd51028e1cb2035c01d02fd019e0018a6f1f0d00ce01980098012002e0058e04800700d4035809b000601e40704003806a01ac04d804908ca000c06b80671772011c0d1836d01be027c028406781ae00d4035809b0092011c054836f13d207c40d280a08007000c01a806b17a6026a001c093006a01ac04d800300ce068c08a8493003607741008e20800714fc01a806b013606740d084410092058c04a81a301ca0344023805106de186c0e381c31bce249c001818e812b00d4035809b0256074a049c03500d6026c21e81ca8103070c2ef81bd1a3a01a4121825480d700d403581a30216036c00d8e0502ca002c10b406b806a000405a80f501c2024c0354079806a06740d0804900f201de6d48da7014201dc09a81d5036a05140174079806a06740d0804903cd008e00e8e7700a207dc10e80df0c3610e429f84411b4e0f9403980eb086a01dc09a829f008207240ea820b0362008c6ff81390cfe0eb41908d031256244c0aa845280ef10e40d9807301d610d402389bd06de37646ed8dfe804738746d3401f832a062c1ac81af0e860254015813b03da064200ec01f038200040bd8183003a006c0118137064601dc05180db021603b4718816480ef007400f800102f639dc04a8051020e310c34186a7011a05f2011c38300ed007600f8185003e00040bd801d1b4604da00ec023064a007408880a2803b369c03980eb003900b6379802c80df005c6f6401f8cea31a41c48001009210f400f80688067042c0588188805b0d6400b801b0cee19fc37f80331df230f43c98f1f0156073c2a140019bbe00b46c98001189e01f2000c02d1b2605c4000803b00f2148c19184230da61bd405886ff002e087425380b503f201bc0408f1f066e0ce41e683ad097210442098513032101e601a802d1b26058a016c035005a06840fc8078805b01e40f98035009203c41aa8da109b201fc01680ae81e3362c34086790cfe1bcc0008017003601e419b80f1006502be03c818303f101e601a800100f202bc1ac8c4f01ea021421180bb078a0612057c0791b1619fc3798017012f38cc0ff407980f2313c1ac809b01ea07cc024802703f6072c02881c701ba186c023892706de35aa000cda30001019600d80968003132c253836906da00d403284871ac2000407282fd165d025e0e68ef4800304cc1928001071204dc29180b3016219fc05780670e3501962658389026e240c2538ce30262049c059809702660f7c1b08064812f108c000803b012e19fc6c980ae81c70e2c0d640d181a23d9414a8e7502e6038c68e823f031d03e600a81a503e1030e20e8aee815f00046c5816e80030004074409180a2037c09b80e9038e021e7c3861b060e021c3ae81ab0dc61b82043cf87060e080a041c0dd022500d66d18000803b041c07c40119b8a04da000c0010022020c05a870301ea129c62783910a7200d40208cf703860db467181e903ca30fc2408487003a0f8476a83ef02d607b41444083816a03d438184a7008e02bc76d836d19c604740f64011800202d46a98087021a00440918539018602cc035c01b03860a2c213811300d603740418050810f02d40618119002201441918dc5010e05fc0a980a3003603742fd8e310225021e02880f502da186c29c8cf71ad607240f281e919fa165c00e83ad010e026404880ca810f006c0e8861b009a19fc681845108520374043416d82be05340478eab0d0a1af467b820f02a1004605a870301ea244425483c7070e0f0c12183731d36139c008411999ee3ba416b81c909720eb400d80890eea1bc2061c0b501ea1c0c0248cf7008e01040f280a106da030c6c38ee10bb617540b6802f06c2105a025c17700a100066e28d53000204dc07d816f00960eec102804b0776048c0b780fb026e39dc059810b01ab046407e404b82de03ec09b810d022a012c028804f9eba248c091404b809228e2000cdc50096354c23e83bb1ee20144000817102a605ec06f830701aa028c08582151cba1a5c341804e81ab03ac06a88ea800311f41918000809f3b6402740019ee201441dd8f3717a608640e38000843302f403e806f02be008c088c111042f38c407640018002042210ac28b0bbd084666081ba841f072410440f980360d641c085f481ef0f2c79686350b65012e6a9804900d2012c07b80f8809701a435b80f70286012a106c3231b0905d6024805a809712ac0ba88f2806b00d40254205840a0142104c1c714fd08160e383070213014431a831d03d624fa07cc10901f107f66b5892683f7005c7b986fb0cf626ec74a41eb8c2a186c0a84177815e08d40bb40d580e603540758d4e8233036c415872f0231079e07581e18152))) (q (ReplayFast.packedGroup 6 0x92003c011000e009c0094011800e31340094007800e002e4918002800f001c0db80111416002a008c5b300171104003801100a2186c6c9802301be0064075802d084600f403d8da3005e005c00f8001031e06440058cfd002a08e425c81c31bb60a7463f802b003a255c3788dec8033364c011801f0002011c020836f003206fc6ed818f0416075c11c892b1bfe06ec489814f1241006600f80010a7e282c31b8ae30b320202008cb61000f158c0038ae702f23b6a003c563003202d407a800d003e0004028800701ba00b4039811719b2376401783ad0782004425c812d0321001e028861b001a071c00c80f50ac6011c054836f124e070c6b58073000d0066006806900463dc402881c701be021a008c19b0111001600c8ae7006a006407d8033024603a41b78389026e3dc401f801b02660c940088523005e00e4059803d01b6108c0024011803604cc19280fb00220eb401a80e90066048c00c8f71071204dc291836d01de240c017810d09260f2c1e0802901663d240b0402980e635c414c80531399006e07d8011075a00d401981230032006c7b8803f07120db41b4802f01de240c713810d092600a47b780b300e635c478d80b680530434017802901d204dc29187350e5a1da43838031079a0fc47b18787016500660178019006a00cc07d812301de00bc02c8090806b33e40174033878e0046008810d01f6006c01a80b3021e05bc01b803301aa048a019c0fb0022006c01b803302de043401a80b3021e013a01bc02f017e04da01ac0eb006a0f1409b40359ec2029c491812302de043408281d2802300bc0088018803707640174011805e00e400d8101002100660ec816e8023006c07d8011003202440818122803702cc00d80350023014400881c71b8a03ec18381f30332042201ac0fb006a07cc01b83c50b1100de02883c5026e071c492401b81f602cc00d80fc800b1c2c34c804101520154002401b803619d409b401b806a117c09180ef120600bc41587370d52057405381b3014a006a01ac0db01b2048c019cea700a100c62328353069a136427c856b0c7a055a00cc0ef1206006401740018002064a017c00101e500b600080ac804b0004036402380020172010c00100ad007e0008036803b000401040138002004a007c001001d0036000800c8037022c1208d1d046e078c0df401989a20092001c0430003007c0018023006a0004069807f09b2006c0a6801d003201c200ec023000200d4069801f1b16007400b867f0de60d6404b40238776007c00d80031d4e077c01181cd1b161a1435e82090291008e00d803501c1007e49180350002034c011801f000208740af80010372069c0d4801b005e01c46d18123036e005c1ac8191006212e42698d1d06720e8c0164031802e064407381be805f000c000801b029a01440a5853f02a207ac31a830b036e0d840c88da1031e13cc49b896112d200c4066818d02d1008e000815f1b2602e200fc00116c2057a00dc0350002006c49180d28037000c29f8035003607cc232852300ca18f4030401b8002248c0af801b011e2ee4000801b011e11940ba401b8002006c00180350002034c2918212803b000400dcda30245000e00180011246054a005cd1d0a7a059c1e080751b9e3bf404e83dd005e096469786b8801310f44a04007853603e2001c04901fe00d402480ce800300046c9800300a20404000804706de2b2c7b840038006019c00380df02f6148c0c0807301ae00ec023848906da03ec6b8801b0646041c621867f0d021a1c37986d10cf208342228ca3027a02241aa84b9003d001e0338001000600ec003817b0a46186c00487190846368c07d83230d9e1d5c0db819109722eda004c19503e60874024807700b5001e00380030016148c0048079003a02641518001008e0dbc6ed804106da06cc0e281f3043a012405480810422013461f80e301090076003804900e6016c674810718861a0c353808d033e000401180028017019c00e817f092604540038d0f03ba19fc0538d03018a00740bf81150926343c34186a702b2006c02480a302860594153891c800f03ac1518067000207cc10e80030092001c00581c50146148c30d804500f20dbc04c8ddb037e0844022836f06da0da463380b30bbe35ac61f84870916038c1f9808506b22432005c0670006012421180090216050400e817f0286124c61c88ef02b21cb4019400781d6019c00d800701460074211810b1c1205fc0a081650cfe124c6818954800f006c07582a30006148c03c8007013203ac0d981c5007e00040f9821d009202040b38c3f001602140718197018d002e0e281f3043a013400581b700f5013600d81c9040e01340c8867f09721bcc26a806f0165002e61f8167036606fc4de872706ea1b941508f76800f002c0034067989a0002019c2b70e910006019800100fa39dc03380508067000401980eb00e601f40018dd1087a060c0e080b5022e362c66c8d4b1bb204dc33f83ad0782167400b86f3015208e419b8d1d0e5627a46f981da8067000400e807d000639dc21e805102fe07d40bd400180fa00040288067003a020c024802702fd0006041867500d60eac041800300fa0734291809300660254086800101f5025603e8003084602ea049c3ab1ee219d404c80b3000211f2041c07d000600ec6c5867f0d0e) (q (ReplayFast.packedGroup 3 0x371400980170dee31843618428802f001c6e284e7002e00540118441003e000405a80f719b204a41d68121024a36740c3801c802b052c00a83ab005e005c08080071b8a004c00f800115ce3dc41b68069003200b441587310dea3dcc1ac8585036e032400e4019847a31c421a8f3d036a3b6a00ac011000e371422086350296004c0068069063a2412008cd53000f001c012400b8016005400880130032014430d8007004a14e46c9800d038e313c07a802d01ba07f200cc015000e009400f800102ed002e005801587320e4c00c82fd00c600542ff81c2803304bc25384251bc10056325813f0602017a008c0071b8a) (ReplayFast.packedGroup 2 0xda30006001400480008007000c6c84001935e0002001c0630003001c00080030016354c119400b800236340014001801e005c01680150046002c01080071b8a004c00f80010022003429c81c30516012c06e81c7023d005e00a8023002e045c0174017802a008c0058021000e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24019 : (runProg 6 (evenMask 217) (s24019,get4 s24019 0) p24019).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1.H4 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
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
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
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
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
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
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z852 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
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
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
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
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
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
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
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
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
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
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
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
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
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
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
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
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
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
  have Z2999 := (m.sepC 58 (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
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
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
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
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4033 := (m.poolC true [7, 55] [4] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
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
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4329 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4353 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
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
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4561 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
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
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5907 := (m.poolC false [23] [24, 58] 1 0 (by decide))
  have Z5942 := (m.poolC false [53] [24, 58] 0 1 (by decide))
  have Z6105 := (m.poolC false [6, 12] [24] 0 0 (by decide))
  have Z6109 := (m.poolC false [6, 15] [24] 0 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6111 := (m.poolC false [6, 15] [58] 0 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [58] 0 1 (by decide))
  have Z6121 := (m.poolC false [6, 23] [24] 0 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6123 := (m.poolC false [6, 23] [58] 0 0 (by decide))
  have Z6125 := (m.poolC false [6, 29] [24] 0 0 (by decide))
  have Z6127 := (m.poolC false [6, 29] [58] 0 0 (by decide))
  have Z6129 := (m.poolC false [6, 33] [24] 0 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [58] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6157 := (m.poolC false [6, 53] [24] 0 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6159 := (m.poolC false [6, 53] [58] 0 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 54] [58] 0 1 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 33] [58] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6289 := (m.poolC false [12, 63] [24] 0 0 (by decide))
  have Z6291 := (m.poolC false [12, 63] [58] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [24] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 33] [24] 0 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [58] 0 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 54] [24] 0 0 (by decide))
  have Z6343 := (m.poolC false [15, 54] [58] 0 0 (by decide))
  have Z6344 := (m.poolC false [15, 54] [58] 0 1 (by decide))
  have Z6449 := (m.poolC false [23, 29] [24] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6451 := (m.poolC false [23, 29] [58] 0 0 (by decide))
  have Z6452 := (m.poolC false [23, 29] [58] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6457 := (m.poolC false [23, 34] [24] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6459 := (m.poolC false [23, 34] [58] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6481 := (m.poolC false [23, 53] [24] 0 0 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6483 := (m.poolC false [23, 53] [58] 0 0 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6489 := (m.poolC false [23, 63] [24] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [24] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [58] 0 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [58] 0 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [58] 0 1 (by decide))
  have Z6501 := (m.poolC false [29, 39] [24] 0 0 (by decide))
  have Z6502 := (m.poolC false [29, 39] [24] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 39] [58] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 39] [58] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 46] [24] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 46] [58] 0 1 (by decide))
  have Z6521 := (m.poolC false [29, 53] [24] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6523 := (m.poolC false [29, 53] [58] 0 0 (by decide))
  have Z6524 := (m.poolC false [29, 53] [58] 0 1 (by decide))
  have Z6529 := (m.poolC false [29, 63] [24] 0 0 (by decide))
  have Z6530 := (m.poolC false [29, 63] [24] 1 0 (by decide))
  have Z6531 := (m.poolC false [29, 63] [58] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 63] [58] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [24] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [58] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 45] [58] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 53] [24] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 53] [58] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6607 := (m.poolC false [39, 45] [58] 0 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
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
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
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
  have Z7718 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 46, 54] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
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
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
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
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  intro h4 h8 h18 h38 h39 h56 h70 h74 h82 h85 h104 h108 h116 h128
  have u4 := posOk (f:=f) (i:=4) ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mpr h4)
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u18 := negOk (f:=f) (i:=18) (fun eq => h18 ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u74 (R u70 (R u65 Z66 65) 70) 74)
  have u68 := (R u4 Z141 4)
  have u10 := (R u74 Z459 74)
  have u81 := (R u85 (R u82 (R u65 Z862 65) 82) 85)
  have u21 := (R u85 Z1042 85)
  have u86 := (R u85 (R u82 (R u70 Z1127 70) 82) 85)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u52 := (R u116 Z2647 116)
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u70 (R u65 Z227 65) 70) 101)
  have good : Claims4 f s24019 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4232,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R (R Z1226 u8 8) u56 56),Z6523,(R (R Z1226 u8 8) u56 56),(R (R Z1226 u8 8) u56 56)⟩,⟨(R u108 Z2263 108),Z7766,(R u108 Z2263 108),(R u108 Z2263 108)⟩,(R u121 Z3143 121)⟩,⟨⟨(R u74 Z504 74),(R Z4539 u56 56),(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R u91 Z1425 91),Z7118,(R u91 Z1425 91),(R u91 Z1425 91)⟩,Z2429,Z3385⟩,⟨⟨(R u74 (R u70 Z714 70) 74),(R Z4835 u8 8),(R u74 (R u70 Z714 70) 74),(R u74 (R u70 Z714 70) 74)⟩,⟨(R u91 Z1597 91),(R Z7369 u128 128),(R u91 Z1597 91),(R u91 Z1597 91)⟩,(R u116 Z2684 116),Z3645⟩,⟨⟨Z823,Z6109,Z823,Z823⟩,⟨(R u101 Z1937 101),Z7654,(R u101 Z1937 101),(R u101 Z1937 101)⟩,Z2858,Z3862⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4304,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z6559,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u37 Z2284 37),(R Z7810 u104 104),(R u37 Z2284 37),(R u37 Z2284 37)⟩,Z3192⟩,⟨⟨(R u91 Z557 91),Z4596,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1496,Z7139,Z1496,Z1496⟩,Z2455,Z3469⟩,⟨⟨Z751,Z5071,Z751,Z751⟩,⟨(R Z1658 u128 128),Z7431,(R Z1658 u128 128),(R Z1658 u128 128)⟩,Z2700,Z3716⟩,⟨⟨(R u91 Z967 91),Z6162,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R (R (R Z2037 u8 8) u38 38) u56 56),Z7685,(R (R (R Z2037 u8 8) u38 38) u56 56),(R (R (R Z2037 u8 8) u38 38) u56 56)⟩,(R u57 Z2947 57),(R (R Z3992 u8 8) u86 86)⟩⟩,⟨⟨⟨(R (R u70 (R (R Z294 u66 66) u69 69) 70) u86 86),Z4372,(R (R u70 (R (R Z294 u66 66) u69 69) 70) u86 86),(R (R u70 (R (R Z294 u66 66) u69 69) 70) u86 86)⟩,⟨(R u74 Z1352 74),(R (R Z6626 u104 104) u128 128),(R u74 Z1352 74),(R u74 Z1352 74)⟩,Z2329,Z3225⟩,⟨⟨Z642,(R Z4660 u56 56),Z642,Z642⟩,⟨Z1526,(R Z7171 u128 128),Z1526,Z1526⟩,(R (R Z2563 u18 18) u52 52),Z3563⟩,⟨⟨Z771,(R (R Z5469 u56 56) u86 86),Z771,Z771⟩,⟨(R Z1762 u66 66),(R Z7452 u128 128),(R Z1762 u66 66),(R Z1762 u66 66)⟩,Z2758,Z3757⟩,⟨⟨(R (R u85 (R Z1092 u69 69) 85) u86 86),Z6343,(R (R u85 (R Z1092 u69 69) 85) u86 86),(R (R u85 (R Z1092 u69 69) 85) u86 86)⟩,⟨(R u108 (R u74 Z2147 74) 108),(R Z7706 u104 104),(R u108 (R u74 Z2147 74) 108),(R u108 (R u74 Z2147 74) 108)⟩,(R u121 Z2979 121),Z4052⟩⟩,⟨⟨⟨(R Z352 u69 69),Z4468,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨(R u91 Z1393 91),Z7071,(R u91 Z1393 91),(R u91 Z1393 91)⟩,Z2379,Z3277⟩,⟨⟨(R Z694 u10 10),(R Z4720 u56 56),(R Z694 u10 10),(R Z694 u10 10)⟩,⟨(R u27 Z1554 27),Z7341,(R u27 Z1554 27),(R u27 Z1554 27)⟩,(R Z2616 u52 52),Z3599⟩,⟨⟨Z806,(R Z5748 u56 56),Z806,Z806⟩,⟨(R u116 (R u108 Z1852 108) 116),(R Z7487 u128 128),(R u116 (R u108 Z1852 108) 116),(R u116 (R u108 Z1852 108) 116)⟩,(R Z2805 u86 86),Z3817⟩,⟨⟨Z1184,Z6482,Z1184,Z1184⟩,⟨(R u108 Z2203 108),Z7736,(R u108 Z2203 108),(R u108 Z2203 108)⟩,(R (R Z3076 u44 44) u52 52),Z4140⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4252,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1234,(R Z6531 u128 128),Z1234,Z1234⟩,⟨(R u108 Z2267 108),(R Z7773 u104 104),(R u108 Z2267 108),(R u108 Z2267 108)⟩,Z3158⟩,⟨⟨(R u74 (R Z510 u66 66) 74),Z4552,(R u74 (R Z510 u66 66) 74),(R u74 (R Z510 u66 66) 74)⟩,⟨Z1446,Z7123,Z1446,Z1446⟩,Z2433,Z3432⟩,⟨⟨Z725,(R Z4861 u8 8),Z725,Z725⟩,⟨Z1621,(R Z7375 u104 104),Z1621,Z1621⟩,(R u116 Z2688 116),Z3666⟩,⟨⟨Z829,Z6121,Z829,Z829⟩,⟨(R u101 (R u70 Z1941 70) 101),(R Z7661 u104 104),(R u101 (R u70 Z1941 70) 101),(R u101 (R u70 Z1941 70) 101)⟩,(R (R Z2909 u104 104) u128 128),Z3868⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4328 u86 86),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R Z6572 u104 104),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u37 Z2294 37),(R (R Z7817 u104 104) u128 128),(R u37 Z2294 37),(R u37 Z2294 37)⟩,Z3202⟩,⟨⟨(R u4 Z570 4),Z4616,(R u4 Z570 4),(R u4 Z570 4)⟩,⟨Z1504,(R Z7144 u128 128),Z1504,Z1504⟩,(R u108 Z2474 108),Z3475⟩,⟨⟨Z755,Z5108,Z755,Z755⟩,⟨(R u37 (R u1 Z1678 1) 37),Z7435,(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,(R u37 Z2712 37),Z3722⟩,⟨⟨(R Z985 u81 81),(R Z6264 u104 104),(R Z985 u81 81),(R Z985 u81 81)⟩,⟨(R u121 Z2109 121),(R Z7689 u104 104),(R u121 Z2109 121),(R u121 Z2109 121)⟩,(R u57 Z2951 57),(R Z4008 u8 8)⟩⟩,⟨⟨⟨Z300,Z4396,Z300,Z300⟩,⟨(R u91 Z1378 91),Z6702,(R u91 Z1378 91),(R u91 Z1378 91)⟩,Z2348,(R Z3258 u128 128)⟩,⟨⟨Z654,Z4676,Z654,Z654⟩,⟨Z1532,Z7298,Z1532,Z1532⟩,(R u82 Z2574 82),Z3570⟩,⟨⟨Z775,Z5591,Z775,Z775⟩,⟨(R Z1788 u39 39),Z7459,(R Z1788 u39 39),(R Z1788 u39 39)⟩,(R (R Z2774 u38 38) u56 56),Z3780⟩,⟨⟨Z1148,Z6451,Z1148,Z1148⟩,⟨(R u108 (R u74 Z2158 74) 108),(R (R Z7711 u104 104) u128 128),(R u108 (R u74 Z2158 74) 108),(R u108 (R u74 Z2158 74) 108)⟩,Z2998,Z4072⟩⟩,⟨⟨⟨(R (R Z404 u68 68) u104 104),Z4488,(R (R Z404 u68 68) u104 104),(R (R Z404 u68 68) u104 104)⟩,⟨(R u27 Z1397 27),Z7076,(R u27 Z1397 27),(R u27 Z1397 27)⟩,Z2389,Z3319⟩,⟨⟨Z701,(R Z4738 u8 8),Z701,Z701⟩,⟨(R u27 Z1564 27),(R Z7345 u104 104),(R u27 Z1564 27),(R u27 Z1564 27)⟩,(R u116 Z2623 116),Z3613⟩,⟨⟨Z810,(R Z5784 u56 56),Z810,Z810⟩,⟨(R u101 Z1889 101),Z7637,(R u101 Z1889 101),(R u101 Z1889 101)⟩,Z2824,Z3824⟩,⟨⟨(R u85 Z1189 85),(R Z6490 u128 128),(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨Z2222,(R Z7742 u104 104),Z2222,Z2222⟩,(R u57 Z3106 57),Z4160⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4276,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1244,Z6535,Z1244,Z1244⟩,⟨(R u108 Z2271 108),Z7785,(R u108 Z2271 108),(R u108 Z2271 108)⟩,Z3169⟩,⟨⟨(R u27 Z522 27),Z4564,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1470,Z7128,Z1470,Z1470⟩,Z2438,Z3439⟩,⟨⟨Z729,(R (R Z4899 u8 8) u56 56),Z729,Z729⟩,⟨Z1628,Z7389,Z1628,Z1628⟩,(R u116 Z2692 116),Z3691⟩,⟨⟨(R (R u82 (R (R Z932 u66 66) u81 81) 82) u86 86),Z6127,(R (R u82 (R (R Z932 u66 66) u81 81) 82) u86 86),(R (R u82 (R (R Z932 u66 66) u81 81) 82) u86 86)⟩,⟨(R u101 Z1998 101),(R (R Z7666 u104 104) u128 128),(R u101 Z1998 101),(R u101 Z1998 101)⟩,(R u57 Z2929 57),Z3881⟩⟩,⟨⟨⟨(R u4 Z161 4),(R Z4344 u86 86),(R u4 Z161 4),(R u4 Z161 4)⟩,⟨(R Z1330 u10 10),(R Z6605 u104 104),(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨(R u101 Z2310 101),Z7840,(R u101 Z2310 101),(R u101 Z2310 101)⟩,(R Z3206 u128 128)⟩,⟨⟨(R u108 (R u74 Z595 74) 108),(R Z4636 u56 56),(R u108 (R u74 Z595 74) 108),(R u108 (R u74 Z595 74) 108)⟩,⟨Z1510,(R Z7150 u104 104),Z1510,Z1510⟩,(R u57 Z2497 57),Z3510⟩,⟨⟨Z760,Z5270,Z760,Z760⟩,⟨(R u101 (R u65 Z1704 65) 101),Z7442,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,(R u101 Z2734 101),Z3745⟩,⟨⟨(R (R Z1011 u18 18) u52 52),Z6309,(R (R Z1011 u18 18) u52 52),(R (R Z1011 u18 18) u52 52)⟩,⟨Z2134,Z7695,Z2134,Z2134⟩,(R u57 Z2955 57),(R Z4024 u8 8)⟩⟩,⟨⟨⟨(R Z326 u39 39),Z4420,(R Z326 u39 39),(R Z326 u39 39)⟩,⟨(R u91 Z1382 91),Z7057,(R u91 Z1382 91),(R u91 Z1382 91)⟩,(R Z2354 u38 38),Z3263⟩,⟨⟨(R Z668 u69 69),Z4692,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨Z1539,Z7305,Z1539,Z1539⟩,(R u116 (R u82 Z2580 82) 116),Z3577⟩,⟨⟨Z784,Z5656,Z784,Z784⟩,⟨Z1815,(R Z7465 u104 104),Z1815,Z1815⟩,(R (R Z2779 u38 38) u56 56),Z3789⟩,⟨⟨Z1168,Z6457,Z1168,Z1168⟩,⟨Z2188,Z7724,Z2188,Z2188⟩,(R u57 (R u27 Z3014 27) 57),Z4096⟩⟩,⟨⟨⟨(R u74 (R u65 Z434 65) 74),Z4508,(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,⟨(R u27 Z1401 27),Z7108,(R u27 Z1401 27),(R u27 Z1401 27)⟩,(R Z2403 u39 39),Z3339⟩,⟨⟨(R u70 Z706 70),(R Z4771 u8 8),(R u70 Z706 70),(R u70 Z706 70)⟩,⟨(R u91 Z1580 91),Z7353,(R u91 Z1580 91),(R u91 Z1580 91)⟩,Z2646,Z3632⟩,⟨⟨Z814,(R Z5848 u56 56),Z814,Z814⟩,⟨(R u101 Z1894 101),Z7643,(R u101 Z1894 101),(R u101 Z1894 101)⟩,(R (R Z2831 u39 39) u56 56),Z3839⟩,⟨⟨Z1199,(R Z6501 u104 104),Z1199,Z1199⟩,⟨(R u108 Z2253 108),(R (R Z7747 u104 104) u128 128),(R u108 Z2253 108),(R u108 Z2253 108)⟩,(R u57 Z3117 57),Z4180⟩⟩⟩,⟨⟨⟨⟨Z88,Z4292,Z88,Z88⟩,⟨(R Z1250 u86 86),Z6548,(R Z1250 u86 86),(R Z1250 u86 86)⟩,⟨(R u108 Z2275 108),(R Z7805 u104 104),(R u108 Z2275 108),(R u108 Z2275 108)⟩,Z3175⟩,⟨⟨(R u91 Z546 91),Z4580,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨Z1483,Z7134,Z1483,Z1483⟩,Z2445,Z3449⟩,⟨⟨Z738,(R Z5038 u56 56),Z738,Z738⟩,⟨(R Z1654 u128 128),Z7424,(R Z1654 u128 128),(R Z1654 u128 128)⟩,(R u116 Z2696 116),Z3707⟩,⟨⟨Z936,(R Z6140 u104 104),Z936,Z936⟩,⟨(R (R (R Z2032 u38 38) u39 39) u56 56),(R Z7677 u128 128),(R (R (R Z2032 u38 38) u39 39) u56 56),(R (R (R Z2032 u38 38) u39 39) u56 56)⟩,(R u121 Z2940 121),(R Z3980 u8 8)⟩⟩,⟨⟨⟨(R (R u4 Z167 4) u8 8),(R (R Z4356 u56 56) u86 86),(R (R u4 Z167 4) u8 8),(R (R u4 Z167 4) u8 8)⟩,⟨(R u82 (R u74 Z1347 74) 82),(R Z6618 u104 104),(R u82 (R u74 Z1347 74) 82),(R u82 (R u74 Z1347 74) 82)⟩,(R u101 Z2317 101),(R Z3210 u128 128)⟩,⟨⟨(R u108 Z610 108),Z4652,(R u108 Z610 108),(R u108 Z610 108)⟩,⟨Z1518,(R Z7162 u128 128),Z1518,Z1518⟩,Z2541,Z3545⟩,⟨⟨Z765,(R Z5436 u86 86),Z765,Z765⟩,⟨(R Z1735 u38 38),Z7447,(R Z1735 u38 38),(R Z1735 u38 38)⟩,(R u101 (R u85 Z2742 85) 101),Z3750⟩,⟨⟨(R u116 (R u82 Z1030 82) 116),(R Z6320 u104 104),(R u116 (R u82 Z1030 82) 116),(R u116 (R u82 Z1030 82) 116)⟩,⟨(R (R Z2141 u10 10) u44 44),Z7700,(R (R Z2141 u10 10) u44 44),(R (R Z2141 u10 10) u44 44)⟩,(R u121 Z2975 121),(R (R Z4036 u8 8) u56 56)⟩⟩,⟨⟨⟨Z336,Z4448,Z336,Z336⟩,⟨(R u91 Z1387 91),Z7062,(R u91 Z1387 91),(R u91 Z1387 91)⟩,Z2371,Z3270⟩,⟨⟨Z674,Z4708,Z674,Z674⟩,⟨(R Z1550 u86 86),(R Z7335 u104 104),(R Z1550 u86 86),(R Z1550 u86 86)⟩,Z2594,Z3591⟩,⟨⟨(R Z801 u8 8),(R Z5734 u56 56),(R Z801 u8 8),(R Z801 u8 8)⟩,⟨(R u4 Z1822 4),Z7476,(R u4 Z1822 4),(R u4 Z1822 4)⟩,(R Z2801 u86 86),Z3811⟩,⟨⟨(R u85 Z1177 85),(R Z6464 u104 104),(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R Z2195 u44 44),(R Z7731 u128 128),(R Z2195 u44 44),(R Z2195 u44 44)⟩,(R u121 (R u91 Z3040 91) 121),Z4116⟩⟩,⟨⟨⟨(R u65 Z450 65),Z4524,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u91 Z1421 91),Z7113,(R u91 Z1421 91),(R u91 Z1421 91)⟩,Z2414,Z3353⟩,⟨⟨(R u74 Z710 74),(R Z4826 u8 8),(R u74 Z710 74),(R u74 Z710 74)⟩,⟨(R u91 Z1590 91),Z7359,(R u91 Z1590 91),(R u91 Z1590 91)⟩,(R u116 Z2679 116),Z3639⟩,⟨⟨Z819,(R Z5871 u56 56),Z819,Z819⟩,⟨(R u101 Z1899 101),Z7649,(R u101 Z1899 101),(R u101 Z1899 101)⟩,Z2850,Z3858⟩,⟨⟨Z1206,Z6514,Z1206,Z1206⟩,⟨(R u108 Z2259 108),(R Z7758 u128 128),(R u108 Z2259 108),(R u108 Z2259 108)⟩,(R u121 Z3136 121),Z4212⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4240 u56 56),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R (R Z1227 u8 8) u56 56),Z6524,(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,⟨(R u108 Z2264 108),(R Z7767 u128 128),(R u108 Z2264 108),(R u108 Z2264 108)⟩,(R u121 Z3144 121)⟩,⟨⟨(R u74 (R Z506 u66 66) 74),(R Z4540 u56 56),(R u74 (R Z506 u66 66) 74),(R u74 (R Z506 u66 66) 74)⟩,⟨(R u91 Z1426 91),Z7119,(R u91 Z1426 91),(R u91 Z1426 91)⟩,Z2430,Z3386⟩,⟨⟨(R u74 (R u70 Z715 70) 74),(R Z4837 u8 8),(R u74 (R u70 Z715 70) 74),(R u74 (R u70 Z715 70) 74)⟩,⟨(R u91 Z1598 91),(R Z7371 u104 104),(R u91 Z1598 91),(R u91 Z1598 91)⟩,(R u116 Z2685 116),Z3661⟩,⟨⟨Z824,Z6110,Z824,Z824⟩,⟨(R u101 (R u70 Z1938 70) 101),Z7657,(R u101 (R u70 Z1938 70) 101),(R u101 (R u70 Z1938 70) 101)⟩,(R u116 Z2886 116),Z3863⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4308,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u57 (R u27 Z1269 27) 57),Z6560,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u37 Z2285 37),(R (R Z7811 u104 104) u128 128),(R u37 Z2285 37),(R u37 Z2285 37)⟩,Z3193⟩,⟨⟨(R u91 Z558 91),Z4604,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1500,Z7140,Z1500,Z1500⟩,(R u108 Z2462 108),Z3470⟩,⟨⟨Z752,(R Z5095 u86 86),Z752,Z752⟩,⟨(R u37 (R u1 Z1666 1) 37),Z7432,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,(R u37 Z2703 37),Z3718⟩,⟨⟨(R u91 Z971 91),Z6164,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z2064,(R Z7686 u128 128),Z2064,Z2064⟩,(R u57 Z2948 57),(R Z3996 u8 8)⟩⟩,⟨⟨⟨(R u70 (R (R Z295 u66 66) u69 69) 70),Z4380,(R u70 (R (R Z295 u66 66) u69 69) 70),(R u70 (R (R Z295 u66 66) u69 69) 70)⟩,⟨(R u82 (R u74 Z1353 74) 82),(R (R Z6628 u104 104) u128 128),(R u82 (R u74 Z1353 74) 82),(R u82 (R u74 Z1353 74) 82)⟩,Z2335,Z3233⟩,⟨⟨Z643,Z4664,Z643,Z643⟩,⟨Z1527,Z7295,Z1527,Z1527⟩,(R (R Z2565 u18 18) u52 52),Z3564⟩,⟨⟨Z772,(R (R Z5504 u56 56) u86 86),Z772,Z772⟩,⟨Z1765,(R Z7453 u104 104),Z1765,Z1765⟩,Z2760,Z3763⟩,⟨⟨(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u86 86),Z6344,(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u86 86),(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u86 86)⟩,⟨(R u74 Z2150 74),(R Z7707 u104 104),(R u74 Z2150 74),(R u74 Z2150 74)⟩,(R u121 Z2980 121),Z4060⟩⟩,⟨⟨⟨(R u70 Z381 70),Z4472,(R u70 Z381 70),(R u70 Z381 70)⟩,⟨Z1394,Z7072,Z1394,Z1394⟩,Z2380,Z3280⟩,⟨⟨(R u74 Z698 74),Z4724,(R u74 Z698 74),(R u74 Z698 74)⟩,⟨(R u27 Z1558 27),(R Z7342 u128 128),(R u27 Z1558 27),(R u27 Z1558 27)⟩,(R Z2618 u52 52),Z3602⟩,⟨⟨Z807,(R Z5749 u56 56),Z807,Z807⟩,⟨(R u116 (R u108 Z1858 108) 116),Z7633,(R u116 (R u108 Z1858 108) 116),(R u116 (R u108 Z1858 108) 116)⟩,Z2806,Z3818⟩,⟨⟨(R u85 Z1186 85),Z6483,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R u108 Z2205 108),Z7738,(R u108 Z2205 108),(R u108 Z2205 108)⟩,(R u116 (R u108 Z3092 108) 116),Z4144⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4264,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1235,(R Z6532 u128 128),Z1235,Z1235⟩,⟨(R u108 Z2268 108),(R Z7774 u104 104),(R u108 Z2268 108),(R u108 Z2268 108)⟩,Z3160⟩,⟨⟨(R u74 (R Z511 u66 66) 74),Z4556,(R u74 (R Z511 u66 66) 74),(R u74 (R Z511 u66 66) 74)⟩,⟨Z1447,Z7125,Z1447,Z1447⟩,Z2434,Z3433⟩,⟨⟨Z726,(R (R Z4864 u8 8) u56 56),Z726,Z726⟩,⟨Z1622,(R (R Z7376 u104 104) u128 128),Z1622,Z1622⟩,(R u116 Z2689 116),Z3670⟩,⟨⟨(R (R Z852 u18 18) u21 21),Z6122,(R (R Z852 u18 18) u21 21),(R (R Z852 u18 18) u21 21)⟩,⟨(R u101 Z1995 101),(R Z7662 u104 104),(R u101 Z1995 101),(R u101 Z1995 101)⟩,(R u57 Z2915 57),Z3873⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4329 u86 86),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z6580,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u37 Z2296 37),Z7834,(R u37 Z2296 37),(R u37 Z2296 37)⟩,Z3203⟩,⟨⟨(R u4 Z582 4),Z4620,(R u4 Z582 4),(R u4 Z582 4)⟩,⟨Z1505,(R Z7146 u104 104),Z1505,Z1505⟩,(R (R Z2485 u104 104) u128 128),Z3479⟩,⟨⟨Z757,Z5146,Z757,Z757⟩,⟨(R u101 (R u65 Z1692 65) 101),(R Z7436 u104 104),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,(R u37 Z2714 37),Z3724⟩,⟨⟨Z989,(R Z6289 u128 128),Z989,Z989⟩,⟨Z2112,Z7691,Z2112,Z2112⟩,(R u57 Z2952 57),(R Z4012 u8 8)⟩⟩,⟨⟨⟨(R (R Z322 u8 8) u39 39),(R Z4408 u56 56),(R (R Z322 u8 8) u39 39),(R (R Z322 u8 8) u39 39)⟩,⟨(R u91 Z1379 91),(R Z6706 u128 128),(R u91 Z1379 91),(R u91 Z1379 91)⟩,(R Z2350 u38 38),(R Z3259 u128 128)⟩,⟨⟨Z656,(R Z4680 u56 56),Z656,Z656⟩,⟨Z1533,(R Z7299 u104 104),Z1533,Z1533⟩,(R u82 Z2577 82),Z3572⟩,⟨⟨Z777,Z5601,Z777,Z777⟩,⟨Z1812,(R Z7460 u128 128),Z1812,Z1812⟩,(R (R Z2776 u38 38) u56 56),Z3783⟩,⟨⟨Z1157,Z6452,Z1157,Z1157⟩,⟨(R u108 (R u74 Z2159 74) 108),Z7718,(R u108 (R u74 Z2159 74) 108),(R u108 (R u74 Z2159 74) 108)⟩,Z2999,Z4080⟩⟩,⟨⟨⟨Z406,Z4492,Z406,Z406⟩,⟨(R u27 Z1398 27),Z7079,(R u27 Z1398 27),(R u27 Z1398 27)⟩,Z2392,Z3327⟩,⟨⟨(R u74 (R u70 Z702 70) 74),(R Z4757 u8 8),(R u74 (R u70 Z702 70) 74),(R u74 (R u70 Z702 70) 74)⟩,⟨(R u27 Z1565 27),Z7348,(R u27 Z1565 27),(R u27 Z1565 27)⟩,(R u116 Z2626 116),Z3614⟩,⟨⟨Z811,(R Z5798 u56 56),Z811,Z811⟩,⟨(R u101 Z1890 101),Z7638,(R u101 Z1890 101),(R u101 Z1890 101)⟩,(R (R Z2827 u39 39) u56 56),Z3830⟩,⟨⟨(R u85 Z1190 85),(R Z6491 u128 128),(R u85 Z1190 85),(R u85 Z1190 85)⟩,⟨(R u108 Z2250 108),(R Z7743 u104 104),(R u108 Z2250 108),(R u108 Z2250 108)⟩,(R u57 Z3110 57),Z4164⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4280,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1245,Z6536,Z1245,Z1245⟩,⟨(R u108 Z2272 108),(R Z7786 u128 128),(R u108 Z2272 108),(R u108 Z2272 108)⟩,Z3172⟩,⟨⟨(R u27 Z531 27),Z4568,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u85 Z1475 85),(R Z7129 u104 104),(R u85 Z1475 85),(R u85 Z1475 85)⟩,Z2439,Z3441⟩,⟨⟨Z732,Z4919,Z732,Z732⟩,⟨Z1640,Z7395,Z1640,Z1640⟩,(R u116 Z2693 116),Z3692⟩,⟨⟨(R u82 (R (R Z933 u66 66) u81 81) 82),Z6129,(R u82 (R (R Z933 u66 66) u81 81) 82),(R u82 (R (R Z933 u66 66) u81 81) 82)⟩,⟨(R u101 Z1999 101),Z7673,(R u101 Z1999 101),(R u101 Z1999 101)⟩,(R u121 Z2931 121),Z3883⟩⟩,⟨⟨⟨(R (R u4 Z163 4) u8 8),(R Z4348 u86 86),(R (R u4 Z163 4) u8 8),(R (R u4 Z163 4) u8 8)⟩,⟨(R (R Z1331 u10 10) u18 18),(R Z6606 u104 104),(R (R Z1331 u10 10) u18 18),(R (R Z1331 u10 10) u18 18)⟩,⟨(R u101 Z2311 101),(R Z7841 u128 128),(R u101 Z2311 101),(R u101 Z2311 101)⟩,(R Z3207 u128 128)⟩,⟨⟨(R u74 Z603 74),Z4640,(R u74 Z603 74),(R u74 Z603 74)⟩,⟨Z1511,(R (R Z7151 u104 104) u128 128),Z1511,Z1511⟩,(R u57 Z2499 57),Z3512⟩,⟨⟨Z761,(R Z5294 u56 56),Z761,Z761⟩,⟨Z1712,(R Z7443 u128 128),Z1712,Z1712⟩,(R u101 (R u85 Z2736 85) 101),Z3746⟩,⟨⟨(R u116 (R u82 Z1019 82) 116),Z6311,(R u116 (R u82 Z1019 82) 116),(R u116 (R u82 Z1019 82) 116)⟩,⟨(R Z2138 u44 44),(R Z7696 u128 128),(R Z2138 u44 44),(R Z2138 u44 44)⟩,(R u57 Z2956 57),(R Z4032 u8 8)⟩⟩,⟨⟨⟨Z331,Z4428,Z331,Z331⟩,⟨(R u91 Z1383 91),Z7058,(R u91 Z1383 91),(R u91 Z1383 91)⟩,(R Z2355 u38 38),Z3265⟩,⟨⟨(R Z669 u69 69),(R Z4696 u56 56),(R Z669 u69 69),(R Z669 u69 69)⟩,⟨Z1542,Z7332,Z1542,Z1542⟩,(R u116 (R u82 Z2582 82) 116),Z3578⟩,⟨⟨Z790,(R Z5689 u56 56),Z790,Z790⟩,⟨Z1817,(R Z7466 u104 104),Z1817,Z1817⟩,Z2781,Z3791⟩,⟨⟨Z1173,Z6458,Z1173,Z1173⟩,⟨(R Z2191 u44 44),Z7725,(R Z2191 u44 44),(R Z2191 u44 44)⟩,(R u57 (R u27 Z3015 27) 57),Z4100⟩⟩,⟨⟨⟨(R u74 (R u65 Z437 65) 74),Z4512,(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,⟨(R u27 Z1402 27),Z7109,(R u27 Z1402 27),(R u27 Z1402 27)⟩,(R Z2404 u39 39),Z3341⟩,⟨⟨Z707,(R Z4777 u8 8),Z707,Z707⟩,⟨(R u91 Z1584 91),(R Z7354 u104 104),(R u91 Z1584 91),(R u91 Z1584 91)⟩,(R u116 Z2674 116),Z3633⟩,⟨⟨Z815,(R Z5849 u56 56),Z815,Z815⟩,⟨(R u101 Z1895 101),(R Z7644 u104 104),(R u101 Z1895 101),(R u101 Z1895 101)⟩,Z2837,Z3840⟩,⟨⟨Z1201,(R Z6502 u104 104),Z1201,Z1201⟩,⟨(R u108 Z2254 108),Z7754,(R u108 Z2254 108),(R u108 Z2254 108)⟩,(R u57 Z3118 57),Z4184⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z4296,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R Z1251 u86 86),Z6552,(R Z1251 u86 86),(R Z1251 u86 86)⟩,⟨Z2276,(R Z7806 u104 104),Z2276,Z2276⟩,Z3178⟩,⟨⟨(R u91 Z550 91),Z4584,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u85 Z1487 85),Z7135,(R u85 Z1487 85),(R u85 Z1487 85)⟩,Z2449,Z3456⟩,⟨⟨Z739,(R Z5052 u56 56),Z739,Z739⟩,⟨(R Z1655 u128 128),(R Z7426 u104 104),(R Z1655 u128 128),(R Z1655 u128 128)⟩,(R u116 Z2697 116),Z3708⟩,⟨⟨(R u27 Z941 27),Z6157,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R (R (R Z2033 u8 8) u38 38) u39 39),Z7679,(R (R (R Z2033 u8 8) u38 38) u39 39),(R (R (R Z2033 u8 8) u38 38) u39 39)⟩,(R u121 Z2941 121),(R Z3984 u8 8)⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),(R Z4360 u86 86),(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨(R u82 Z1348 82),(R Z6620 u104 104),(R u82 Z1348 82),(R u82 Z1348 82)⟩,(R u101 Z2320 101),Z3211⟩,⟨⟨Z618,Z4656,Z618,Z618⟩,⟨Z1519,Z7164,Z1519,Z1519⟩,Z2547,Z3546⟩,⟨⟨Z766,(R Z5447 u86 86),Z766,Z766⟩,⟨(R Z1737 u38 38),Z7448,(R Z1737 u38 38),(R Z1737 u38 38)⟩,(R u101 (R u85 Z2745 85) 101),Z3752⟩,⟨⟨(R u116 Z1033 116),Z6338,(R u116 Z1033 116),(R u116 Z1033 116)⟩,⟨(R (R Z2143 u10 10) u44 44),Z7702,(R (R Z2143 u10 10) u44 44),(R (R Z2143 u10 10) u44 44)⟩,(R u121 Z2976 121),(R Z4040 u8 8)⟩⟩,⟨⟨⟨(R Z348 u69 69),(R Z4456 u56 56),(R Z348 u69 69),(R Z348 u69 69)⟩,⟨(R u91 Z1388 91),Z7065,(R u91 Z1388 91),(R u91 Z1388 91)⟩,Z2374,Z3271⟩,⟨⟨Z675,(R Z4712 u56 56),Z675,Z675⟩,⟨(R Z1551 u86 86),Z7337,(R Z1551 u86 86),(R Z1551 u86 86)⟩,Z2606,Z3593⟩,⟨⟨(R Z802 u8 8),Z5736,(R Z802 u8 8),(R Z802 u8 8)⟩,⟨(R u4 Z1825 4),Z7477,(R u4 Z1825 4),(R u4 Z1825 4)⟩,(R Z2802 u86 86),Z3813⟩,⟨⟨(R u85 Z1178 85),Z6470,(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨(R u108 Z2197 108),(R Z7732 u128 128),(R u108 Z2197 108),(R u108 Z2197 108)⟩,(R u121 (R u91 Z3041 91) 121),Z4120⟩⟩,⟨⟨⟨(R u74 Z491 74),Z4528,(R u74 Z491 74),(R u74 Z491 74)⟩,⟨(R u91 Z1422 91),Z7115,(R u91 Z1422 91),(R u91 Z1422 91)⟩,Z2418,Z3359⟩,⟨⟨(R u70 Z711 70),(R Z4827 u8 8),(R u70 Z711 70),(R u70 Z711 70)⟩,⟨(R u91 Z1591 91),Z7360,(R u91 Z1591 91),(R u91 Z1591 91)⟩,(R u116 Z2680 116),Z3641⟩,⟨⟨Z820,Z5907,Z820,Z820⟩,⟨(R u101 Z1901 101),Z7650,(R u101 Z1901 101),(R u101 Z1901 101)⟩,Z2853,Z3859⟩,⟨⟨Z1212,Z6516,Z1212,Z1212⟩,⟨(R u108 Z2260 108),Z7760,(R u108 Z2260 108),(R u108 Z2260 108)⟩,(R u121 Z3137 121),Z4220⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4244,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1232,(R Z6529 u128 128),Z1232,Z1232⟩,⟨(R u108 Z2265 108),(R Z7770 u104 104),(R u108 Z2265 108),(R u108 Z2265 108)⟩,(R u121 Z3150 121)⟩,⟨⟨(R u74 (R Z507 u66 66) 74),Z4544,(R u74 (R Z507 u66 66) 74),(R u74 (R Z507 u66 66) 74)⟩,⟨(R u91 Z1427 91),(R Z7120 u104 104),(R u91 Z1427 91),(R u91 Z1427 91)⟩,Z2431,Z3388⟩,⟨⟨(R u70 Z717 70),(R Z4857 u8 8),(R u70 Z717 70),(R u70 Z717 70)⟩,⟨Z1606,(R Z7372 u104 104),Z1606,Z1606⟩,(R u116 Z2686 116),Z3663⟩,⟨⟨Z825,Z6111,Z825,Z825⟩,⟨(R u101 Z1939 101),Z7658,(R u101 Z1939 101),(R u101 Z1939 101)⟩,(R u116 Z2892 116),Z3864⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4312,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z6564,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u37 Z2290 37),(R Z7815 u104 104),(R u37 Z2290 37),(R u37 Z2290 37)⟩,Z3194⟩,⟨⟨Z560,(R Z4608 u56 56),Z560,Z560⟩,⟨Z1501,Z7142,Z1501,Z1501⟩,Z2465,Z3471⟩,⟨⟨Z753,(R (R Z5098 u56 56) u86 86),Z753,Z753⟩,⟨(R u37 (R u1 Z1672 1) 37),(R Z7433 u128 128),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,(R u37 Z2706 37),Z3719⟩,⟨⟨(R u91 Z979 91),Z6246,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u57 Z2067 57),(R Z7687 u128 128),(R u57 Z2067 57),(R u57 Z2067 57)⟩,(R u57 Z2949 57),(R Z4000 u8 8)⟩⟩,⟨⟨⟨(R (R u70 (R (R Z296 u66 66) u69 69) 70) u86 86),Z4384,(R (R u70 (R (R Z296 u66 66) u69 69) 70) u86 86),(R (R u70 (R (R Z296 u66 66) u69 69) 70) u86 86)⟩,⟨(R u27 Z1364 27),Z6662,(R u27 Z1364 27),(R u27 Z1364 27)⟩,Z2336,Z3234⟩,⟨⟨Z644,Z4668,Z644,Z644⟩,⟨Z1529,Z7296,Z1529,Z1529⟩,(R u116 Z2568 116),Z3568⟩,⟨⟨Z773,(R Z5538 u56 56),Z773,Z773⟩,⟨Z1773,Z7455,Z1773,Z1773⟩,Z2762,Z3775⟩,⟨⟨(R u85 (R (R Z1094 u69 69) u81 81) 85),Z6449,(R u85 (R (R Z1094 u69 69) u81 81) 85),(R u85 (R (R Z1094 u69 69) u81 81) 85)⟩,⟨(R u108 Z2154 108),(R Z7709 u104 104),(R u108 Z2154 108),(R u108 Z2154 108)⟩,(R u121 Z2981 121),(R Z4064 u86 86)⟩⟩,⟨⟨⟨(R u70 Z382 70),Z4476,(R u70 Z382 70),(R u70 Z382 70)⟩,⟨(R u27 Z1395 27),Z7073,(R u27 Z1395 27),(R u27 Z1395 27)⟩,Z2382,Z3283⟩,⟨⟨(R u70 Z699 70),Z4728,(R u70 Z699 70),(R u70 Z699 70)⟩,⟨(R u27 Z1559 27),Z7343,(R u27 Z1559 27),(R u27 Z1559 27)⟩,(R Z2619 u52 52),Z3603⟩,⟨⟨Z808,Z5769,Z808,Z808⟩,⟨(R u37 Z1885 37),Z7634,(R u37 Z1885 37),(R u37 Z1885 37)⟩,Z2817,Z3822⟩,⟨⟨(R u85 Z1187 85),Z6484,(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨Z2207,Z7739,Z2207,Z2207⟩,(R u116 (R u108 Z3098 108) 116),Z4148⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4268,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1236,Z6533,Z1236,Z1236⟩,⟨(R u108 Z2269 108),(R (R Z7775 u104 104) u128 128),(R u108 Z2269 108),(R u108 Z2269 108)⟩,Z3166⟩,⟨⟨Z512,Z4560,Z512,Z512⟩,⟨Z1457,Z7126,Z1457,Z1457⟩,Z2435,Z3436⟩,⟨⟨Z727,(R Z4866 u8 8),Z727,Z727⟩,⟨Z1626,Z7385,Z1626,Z1626⟩,(R u116 Z2690 116),Z3689⟩,⟨⟨(R u82 Z924 82),Z6123,(R u82 Z924 82),(R u82 Z924 82)⟩,⟨(R u101 Z1996 101),(R Z7664 u104 104),(R u101 Z1996 101),(R u101 Z1996 101)⟩,(R u57 Z2917 57),Z3875⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4332 u86 86),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1307,Z6592,Z1307,Z1307⟩,⟨(R u101 Z2304 101),Z7835,(R u101 Z2304 101),(R u101 Z2304 101)⟩,Z3204⟩,⟨⟨(R (R Z588 u10 10) u44 44),Z4624,(R (R Z588 u10 10) u44 44),(R (R Z588 u10 10) u44 44)⟩,⟨Z1507,(R Z7147 u104 104),Z1507,Z1507⟩,(R u57 Z2490 57),Z3508⟩,⟨⟨Z758,(R Z5215 u86 86),Z758,Z758⟩,⟨(R u101 (R u65 Z1698 65) 101),Z7439,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,(R u101 Z2729 101),Z3742⟩,⟨⟨(R u4 Z995 4),(R Z6291 u128 128),(R u4 Z995 4),(R u4 Z995 4)⟩,⟨Z2117,Z7692,Z2117,Z2117⟩,(R u57 Z2953 57),(R Z4016 u8 8)⟩⟩,⟨⟨⟨(R (R Z323 u8 8) u39 39),Z4412,(R (R Z323 u8 8) u39 39),(R (R Z323 u8 8) u39 39)⟩,⟨(R u91 Z1380 91),Z7053,(R u91 Z1380 91),(R u91 Z1380 91)⟩,(R Z2351 u38 38),(R Z3260 u128 128)⟩,⟨⟨(R Z665 u69 69),Z4684,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨Z1536,Z7301,Z1536,Z1536⟩,(R u116 Z2578 116),Z3574⟩,⟨⟨Z778,Z5606,Z778,Z778⟩,⟨Z1813,(R Z7462 u104 104),Z1813,Z1813⟩,(R (R Z2777 u38 38) u56 56),Z3784⟩,⟨⟨Z1158,Z6454,Z1158,Z1158⟩,⟨Z2170,Z7720,Z2170,Z2170⟩,(R u57 (R u27 Z3003 27) 57),Z4084⟩⟩,⟨⟨⟨(R u1 Z417 1),(R Z4500 u56 56),(R u1 Z417 1),(R u1 Z417 1)⟩,⟨(R u27 Z1399 27),(R Z7081 u128 128),(R u27 Z1399 27),(R u27 Z1399 27)⟩,Z2398,Z3331⟩,⟨⟨(R u74 Z703 74),(R Z4761 u8 8),(R u74 Z703 74),(R u74 Z703 74)⟩,⟨(R u27 Z1566 27),Z7350,(R u27 Z1566 27),(R u27 Z1566 27)⟩,(R u116 Z2630 116),Z3616⟩,⟨⟨Z812,(R Z5819 u56 56),Z812,Z812⟩,⟨(R u101 Z1891 101),Z7640,(R u101 Z1891 101),(R u101 Z1891 101)⟩,(R (R Z2829 u39 39) u56 56),Z3833⟩,⟨⟨Z1193,Z6495,Z1193,Z1193⟩,⟨(R u108 Z2251 108),(R Z7745 u104 104),(R u108 Z2251 108),(R u108 Z2251 108)⟩,(R u57 Z3112 57),(R Z4175 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u69 69) u81 81),Z4284,(R (R (R (R u65 Z34 65) u66 66) u69 69) u81 81),(R (R (R (R u65 Z34 65) u66 66) u69 69) u81 81)⟩,⟨Z1246,(R Z6538 u104 104),Z1246,Z1246⟩,⟨(R u108 Z2273 108),(R Z7790 u128 128),(R u108 Z2273 108),(R u108 Z2273 108)⟩,Z3173⟩,⟨⟨(R u91 Z541 91),Z4572,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u85 Z1481 85),Z7131,(R u85 Z1481 85),(R u85 Z1481 85)⟩,Z2443,Z3443⟩,⟨⟨Z733,(R (R Z4962 u56 56) u86 86),Z733,Z733⟩,⟨Z1646,(R Z7396 u128 128),Z1646,Z1646⟩,(R u116 Z2694 116),Z3694⟩,⟨⟨(R (R u82 (R (R Z934 u66 66) u81 81) 82) u86 86),Z6132,(R (R u82 (R (R Z934 u66 66) u81 81) 82) u86 86),(R (R u82 (R (R Z934 u66 66) u81 81) 82) u86 86)⟩,⟨(R u101 Z2000 101),Z7675,(R u101 Z2000 101),(R u101 Z2000 101)⟩,(R u121 Z2934 121),Z3886⟩⟩,⟨⟨⟨(R (R u4 Z164 4) u8 8),(R (R Z4353 u56 56) u86 86),(R (R u4 Z164 4) u8 8),(R (R u4 Z164 4) u8 8)⟩,⟨(R u82 Z1344 82),(R Z6607 u104 104),(R u82 Z1344 82),(R u82 Z1344 82)⟩,⟨(R u101 Z2313 101),Z7846,(R u101 Z2313 101),(R u101 Z2313 101)⟩,(R Z3208 u128 128)⟩,⟨⟨(R u108 (R u74 Z604 74) 108),Z4644,(R u108 (R u74 Z604 74) 108),(R u108 (R u74 Z604 74) 108)⟩,⟨Z1513,Z7160,Z1513,Z1513⟩,(R u121 Z2516 121),Z3515⟩,⟨⟨Z763,Z5297,Z763,Z763⟩,⟨Z1726,Z7444,Z1726,Z1726⟩,(R u101 Z2738 101),Z3747⟩,⟨⟨(R u116 Z1022 116),Z6312,(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨(R (R Z2139 u10 10) u44 44),(R Z7697 u104 104),(R (R Z2139 u10 10) u44 44),(R (R Z2139 u10 10) u44 44)⟩,(R u121 Z2973 121),(R (R Z4033 u8 8) u56 56)⟩⟩,⟨⟨⟨Z332,Z4432,Z332,Z332⟩,⟨(R u91 Z1384 91),Z7059,(R u91 Z1384 91),(R u91 Z1384 91)⟩,Z2367,Z3267⟩,⟨⟨(R Z670 u69 69),Z4700,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨Z1545,Z7333,Z1545,Z1545⟩,(R u116 (R u82 Z2583 82) 116),Z3579⟩,⟨⟨Z796,Z5691,Z796,Z796⟩,⟨Z1818,(R (R Z7467 u104 104) u128 128),Z1818,Z1818⟩,Z2790,Z3792⟩,⟨⟨(R u85 Z1175 85),Z6459,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R Z2193 u44 44),(R Z7726 u128 128),(R Z2193 u44 44),(R Z2193 u44 44)⟩,(R u121 (R u91 Z3029 91) 121),(R Z4108 u56 56)⟩⟩,⟨⟨⟨(R u74 (R u65 Z441 65) 74),Z4516,(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,⟨(R u27 Z1403 27),(R Z7110 u104 104),(R u27 Z1403 27),(R u27 Z1403 27)⟩,(R Z2406 u39 39),Z3351⟩,⟨⟨(R u74 (R u70 Z708 70) 74),(R (R Z4803 u8 8) u86 86),(R u74 (R u70 Z708 70) 74),(R u74 (R u70 Z708 70) 74)⟩,⟨(R u91 Z1585 91),Z7356,(R u91 Z1585 91),(R u91 Z1585 91)⟩,(R u116 Z2675 116),Z3635⟩,⟨⟨Z817,(R Z5869 u56 56),Z817,Z817⟩,⟨(R u101 Z1896 101),Z7646,(R u101 Z1896 101),(R u101 Z1896 101)⟩,Z2839,Z3841⟩,⟨⟨Z1202,(R Z6503 u104 104),Z1202,Z1202⟩,⟨(R u108 Z2255 108),Z7756,(R u108 Z2255 108),(R u108 Z2255 108)⟩,(R u57 Z3123 57),Z4188⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R Z4299 u56 56),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1254,Z6557,Z1254,Z1254⟩,⟨(R u37 Z2278 37),(R (R Z7807 u104 104) u128 128),(R u37 Z2278 37),(R u37 Z2278 37)⟩,Z3180⟩,⟨⟨(R u91 Z554 91),Z4588,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u85 Z1488 85),(R Z7136 u128 128),(R u85 Z1488 85),(R u85 Z1488 85)⟩,Z2450,Z3463⟩,⟨⟨Z747,(R Z5058 u86 86),Z747,Z747⟩,⟨(R Z1656 u128 128),Z7428,(R Z1656 u128 128),(R Z1656 u128 128)⟩,(R u116 Z2698 116),Z3712⟩,⟨⟨(R u27 Z945 27),Z6158,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R (R (R (R Z2034 u8 8) u38 38) u39 39) u56 56),Z7680,(R (R (R (R Z2034 u8 8) u38 38) u39 39) u56 56),(R (R (R (R Z2034 u8 8) u38 38) u39 39) u56 56)⟩,(R u121 Z2945 121),(R Z3988 u8 8)⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),(R Z4364 u86 86),(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨(R u82 (R u74 Z1350 74) 82),(R Z6622 u104 104),(R u82 (R u74 Z1350 74) 82),(R u82 (R u74 Z1350 74) 82)⟩,(R u101 Z2322 101),Z3219⟩,⟨⟨Z621,(R Z4657 u56 56),Z621,Z621⟩,⟨Z1520,(R Z7166 u128 128),Z1520,Z1520⟩,Z2558,Z3550⟩,⟨⟨Z768,(R Z5457 u86 86),Z768,Z768⟩,⟨(R Z1760 u66 66),Z7450,(R Z1760 u66 66),(R Z1760 u66 66)⟩,(R u101 (R u85 Z2746 85) 101),Z3754⟩,⟨⟨(R (R u85 (R (R Z1089 u69 69) u81 81) 85) u86 86),Z6340,(R (R u85 (R (R Z1089 u69 69) u81 81) 85) u86 86),(R (R u85 (R (R Z1089 u69 69) u81 81) 85) u86 86)⟩,⟨(R u108 Z2144 108),Z7703,(R u108 Z2144 108),(R u108 Z2144 108)⟩,(R u121 Z2977 121),(R Z4044 u8 8)⟩⟩,⟨⟨⟨(R Z349 u69 69),Z4460,(R Z349 u69 69),(R Z349 u69 69)⟩,⟨(R u91 Z1389 91),(R Z7067 u128 128),(R u91 Z1389 91),(R u91 Z1389 91)⟩,Z2376,Z3274⟩,⟨⟨Z681,(R Z4716 u56 56),Z681,Z681⟩,⟨(R Z1552 u86 86),Z7338,(R Z1552 u86 86),(R Z1552 u86 86)⟩,Z2610,Z3595⟩,⟨⟨(R Z803 u8 8),Z5737,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨(R u4 Z1831 4),(R Z7478 u128 128),(R u4 Z1831 4),(R u4 Z1831 4)⟩,(R Z2803 u86 86),Z3814⟩,⟨⟨Z1180,Z6474,Z1180,Z1180⟩,⟨(R u108 Z2198 108),(R Z7733 u104 104),(R u108 Z2198 108),(R u108 Z2198 108)⟩,Z3052,Z4124⟩⟩,⟨⟨⟨(R u74 Z497 74),Z4532,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨(R u91 Z1423 91),Z7116,(R u91 Z1423 91),(R u91 Z1423 91)⟩,Z2420,Z3382⟩,⟨⟨(R u70 Z712 70),(R Z4828 u8 8),(R u70 Z712 70),(R u70 Z712 70)⟩,⟨(R u91 Z1592 91),(R Z7361 u128 128),(R u91 Z1592 91),(R u91 Z1592 91)⟩,(R u116 Z2681 116),Z3642⟩,⟨⟨Z821,Z5942,Z821,Z821⟩,⟨(R u101 (R Z1904 u69 69) 101),(R Z7651 u128 128),(R u101 (R Z1904 u69 69) 101),(R u101 (R Z1904 u69 69) 101)⟩,Z2855,Z3860⟩,⟨⟨(R (R Z1224 u8 8) u56 56),Z6521,(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨(R u108 Z2261 108),Z7761,(R u108 Z2261 108),(R u108 Z2261 108)⟩,(R u121 Z3138 121),Z4224⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4248,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1233,(R Z6530 u128 128),Z1233,Z1233⟩,⟨(R u108 Z2266 108),(R Z7771 u104 104),(R u108 Z2266 108),(R u108 Z2266 108)⟩,Z3155⟩,⟨⟨(R u74 (R Z509 u66 66) 74),Z4548,(R u74 (R Z509 u66 66) 74),(R u74 (R Z509 u66 66) 74)⟩,⟨(R u91 Z1429 91),Z7122,(R u91 Z1429 91),(R u91 Z1429 91)⟩,Z2432,Z3390⟩,⟨⟨Z724,(R Z4860 u8 8),Z724,Z724⟩,⟨Z1620,(R Z7374 u104 104),Z1620,Z1620⟩,(R u116 Z2687 116),Z3665⟩,⟨⟨Z826,Z6112,Z826,Z826⟩,⟨(R u101 (R u70 Z1940 70) 101),(R Z7659 u128 128),(R u101 (R u70 Z1940 70) 101),(R u101 (R u70 Z1940 70) 101)⟩,(R u116 Z2898 116),Z3866⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4324 u86 86),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R Z6570 u104 104),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u37 Z2291 37),(R (R Z7816 u104 104) u128 128),(R u37 Z2291 37),(R u37 Z2291 37)⟩,Z3201⟩,⟨⟨Z565,Z4612,Z565,Z565⟩,⟨Z1502,Z7143,Z1502,Z1502⟩,(R u108 Z2468 108),Z3472⟩,⟨⟨Z754,(R Z5100 u86 86),Z754,Z754⟩,⟨(R u37 (R u1 Z1677 1) 37),Z7434,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,(R u37 Z2708 37),Z3721⟩,⟨⟨(R u91 Z980 91),Z6256,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u121 Z2096 121),Z7688,(R u121 Z2096 121),(R u121 Z2096 121)⟩,(R u57 Z2950 57),(R Z4004 u8 8)⟩⟩,⟨⟨⟨(R (R u70 (R (R Z298 u66 66) u69 69) 70) u86 86),Z4388,(R (R u70 (R (R Z298 u66 66) u69 69) 70) u86 86),(R (R u70 (R (R Z298 u66 66) u69 69) 70) u86 86)⟩,⟨(R u27 Z1377 27),Z6664,(R u27 Z1377 27),(R u27 Z1377 27)⟩,Z2345,Z3257⟩,⟨⟨Z647,Z4672,Z647,Z647⟩,⟨Z1530,Z7297,Z1530,Z1530⟩,(R u116 (R u82 Z2571 82) 116),Z3569⟩,⟨⟨Z774,(R Z5568 u56 56),Z774,Z774⟩,⟨(R Z1787 u39 39),Z7458,(R Z1787 u39 39),(R Z1787 u39 39)⟩,Z2771,Z3776⟩,⟨⟨Z1110,Z6450,Z1110,Z1110⟩,⟨(R u108 (R u74 Z2156 74) 108),(R Z7710 u104 104),(R u108 (R u74 Z2156 74) 108),(R u108 (R u74 Z2156 74) 108)⟩,(R u121 Z2982 121),Z4068⟩⟩,⟨⟨⟨(R u70 Z393 70),Z4480,(R u70 Z393 70),(R u70 Z393 70)⟩,⟨(R u27 Z1396 27),(R Z7074 u104 104),(R u27 Z1396 27),(R u27 Z1396 27)⟩,Z2388,Z3317⟩,⟨⟨Z700,Z4732,Z700,Z700⟩,⟨(R u27 Z1560 27),Z7344,(R u27 Z1560 27),(R u27 Z1560 27)⟩,(R u116 Z2621 116),Z3604⟩,⟨⟨Z809,(R Z5770 u56 56),Z809,Z809⟩,⟨(R (R (R u37 Z1888 37) u38 38) u39 39),(R Z7635 u104 104),(R (R (R u37 Z1888 37) u38 38) u39 39),(R (R (R u37 Z1888 37) u38 38) u39 39)⟩,Z2819,Z3823⟩,⟨⟨(R u85 Z1188 85),(R Z6489 u128 128),(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨Z2214,(R Z7740 u128 128),Z2214,Z2214⟩,Z3105,Z4156⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4272,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1237,Z6534,Z1237,Z1237⟩,⟨(R u108 Z2270 108),Z7784,(R u108 Z2270 108),(R u108 Z2270 108)⟩,Z3167⟩,⟨⟨(R u27 Z518 27),Z4561,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R Z1469 u21 21),(R Z7127 u128 128),(R Z1469 u21 21),(R Z1469 u21 21)⟩,Z2437,Z3437⟩,⟨⟨Z728,(R (R Z4885 u8 8) u56 56),Z728,Z728⟩,⟨Z1627,Z7386,Z1627,Z1627⟩,(R u116 Z2691 116),Z3690⟩,⟨⟨(R (R u82 (R (R Z930 u66 66) u81 81) 82) u86 86),Z6125,(R (R u82 (R (R Z930 u66 66) u81 81) 82) u86 86),(R (R u82 (R (R Z930 u66 66) u81 81) 82) u86 86)⟩,⟨(R u101 Z1997 101),(R Z7665 u104 104),(R u101 Z1997 101),(R u101 Z1997 101)⟩,(R u57 Z2926 57),Z3879⟩⟩,⟨⟨⟨(R Z139 u68 68),(R Z4336 u86 86),(R Z139 u68 68),(R Z139 u68 68)⟩,⟨(R Z1329 u18 18),(R Z6600 u128 128),(R Z1329 u18 18),(R Z1329 u18 18)⟩,⟨(R u101 Z2307 101),(R Z7836 u128 128),(R u101 Z2307 101),(R u101 Z2307 101)⟩,(R Z3205 u128 128)⟩,⟨⟨(R u74 Z592 74),Z4628,(R u74 Z592 74),(R u74 Z592 74)⟩,⟨Z1509,(R Z7149 u104 104),Z1509,Z1509⟩,(R u57 Z2493 57),Z3509⟩,⟨⟨Z759,Z5237,Z759,Z759⟩,⟨(R u101 (R u65 Z1703 65) 101),Z7441,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,(R u101 Z2732 101),Z3743⟩,⟨⟨(R u4 Z1006 4),Z6302,(R u4 Z1006 4),(R u4 Z1006 4)⟩,⟨Z2122,Z7694,Z2122,Z2122⟩,(R u57 Z2954 57),(R Z4020 u8 8)⟩⟩,⟨⟨⟨(R (R Z324 u8 8) u39 39),Z4416,(R (R Z324 u8 8) u39 39),(R (R Z324 u8 8) u39 39)⟩,⟨(R u91 Z1381 91),Z7056,(R u91 Z1381 91),(R u91 Z1381 91)⟩,(R Z2353 u38 38),(R Z3262 u128 128)⟩,⟨⟨(R Z666 u69 69),Z4688,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨Z1538,Z7304,Z1538,Z1538⟩,(R u116 Z2579 116),Z3575⟩,⟨⟨Z783,Z5636,Z783,Z783⟩,⟨Z1814,(R Z7463 u104 104),Z1814,Z1814⟩,(R Z2778 u38 38),Z3786⟩,⟨⟨Z1167,Z6456,Z1167,Z1167⟩,⟨Z2181,(R Z7722 u128 128),Z2181,Z2181⟩,(R u57 (R u27 Z3012 27) 57),Z4088⟩⟩,⟨⟨⟨(R u1 Z424 1),Z4504,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R u27 Z1400 27),Z7107,(R u27 Z1400 27),(R u27 Z1400 27)⟩,Z2401,Z3337⟩,⟨⟨(R u70 Z705 70),(R (R Z4769 u8 8) u86 86),(R u70 Z705 70),(R u70 Z705 70)⟩,⟨(R u27 Z1570 27),(R Z7352 u128 128),(R u27 Z1570 27),(R u27 Z1570 27)⟩,Z2639,Z3620⟩,⟨⟨Z813,(R Z5847 u56 56),Z813,Z813⟩,⟨(R u101 Z1892 101),Z7641,(R u101 Z1892 101),(R u101 Z1892 101)⟩,(R (R Z2830 u39 39) u56 56),Z3835⟩,⟨⟨Z1194,Z6500,Z1194,Z1194⟩,⟨(R u108 Z2252 108),(R Z7746 u104 104),(R u108 Z2252 108),(R u108 Z2252 108)⟩,(R u57 Z3116 57),(R Z4176 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z4288,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1247,(R Z6540 u104 104),Z1247,Z1247⟩,⟨(R u108 Z2274 108),(R Z7803 u104 104),(R u108 Z2274 108),(R u108 Z2274 108)⟩,Z3174⟩,⟨⟨(R u91 Z544 91),(R Z4576 u56 56),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u85 Z1482 85),Z7132,(R u85 Z1482 85),(R u85 Z1482 85)⟩,Z2444,Z3446⟩,⟨⟨Z735,(R Z4998 u56 56),Z735,Z735⟩,⟨Z1653,Z7423,Z1653,Z1653⟩,(R u116 Z2695 116),Z3696⟩,⟨⟨(R (R u82 (R Z935 u66 66) 82) u86 86),(R Z6138 u104 104),(R (R u82 (R Z935 u66 66) 82) u86 86),(R (R u82 (R Z935 u66 66) 82) u86 86)⟩,⟨(R Z2009 u104 104),Z7676,(R Z2009 u104 104),(R Z2009 u104 104)⟩,(R u121 Z2935 121),(R Z3976 u8 8)⟩⟩,⟨⟨⟨(R (R u4 Z166 4) u8 8),(R (R Z4355 u56 56) u86 86),(R (R u4 Z166 4) u8 8),(R (R u4 Z166 4) u8 8)⟩,⟨(R u74 Z1345 74),(R Z6608 u104 104),(R u74 Z1345 74),(R u74 Z1345 74)⟩,⟨(R u101 Z2316 101),(R Z7848 u128 128),(R u101 Z2316 101),(R u101 Z2316 101)⟩,Z3209⟩,⟨⟨(R u108 (R u74 Z607 74) 108),Z4648,(R u108 (R u74 Z607 74) 108),(R u108 (R u74 Z607 74) 108)⟩,⟨Z1515,Z7161,Z1515,Z1515⟩,(R Z2537 u81 81),Z3539⟩,⟨⟨Z764,(R Z5413 u56 56),Z764,Z764⟩,⟨(R Z1734 u38 38),(R Z7445 u104 104),(R Z1734 u38 38),(R Z1734 u38 38)⟩,(R u101 Z2740 101),Z3749⟩,⟨⟨(R u116 (R u82 Z1028 82) 116),(R Z6318 u104 104),(R u116 (R u82 Z1028 82) 116),(R u116 (R u82 Z1028 82) 116)⟩,⟨(R (R Z2140 u10 10) u44 44),Z7699,(R (R Z2140 u10 10) u44 44),(R (R Z2140 u10 10) u44 44)⟩,(R u121 Z2974 121),(R (R Z4035 u8 8) u56 56)⟩⟩,⟨⟨⟨Z334,Z4436,Z334,Z334⟩,⟨(R u91 Z1385 91),(R Z7060 u104 104),(R u91 Z1385 91),(R u91 Z1385 91)⟩,Z2368,Z3268⟩,⟨⟨Z671,Z4704,Z671,Z671⟩,⟨(R Z1548 u86 86),Z7334,(R Z1548 u86 86),(R Z1548 u86 86)⟩,(R u82 Z2585 82),Z3589⟩,⟨⟨(R Z799 u8 8),Z5710,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨Z1819,Z7474,Z1819,Z1819⟩,Z2800,Z3810⟩,⟨⟨(R u85 Z1176 85),(R Z6462 u104 104),(R u85 Z1176 85),(R u85 Z1176 85)⟩,⟨(R Z2194 u44 44),Z7730,(R Z2194 u44 44),(R Z2194 u44 44)⟩,(R u121 (R u91 Z3038 91) 121),Z4112⟩⟩,⟨⟨⟨(R u65 Z443 65),Z4520,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u27 Z1404 27),Z7112,(R u27 Z1404 27),(R u27 Z1404 27)⟩,(R Z2407 u39 39),Z3352⟩,⟨⟨(R u74 Z709 74),(R (R (R Z4809 u8 8) u56 56) u86 86),(R u74 Z709 74),(R u74 Z709 74)⟩,⟨(R u91 Z1586 91),Z7357,(R u91 Z1586 91),(R u91 Z1586 91)⟩,(R u116 Z2678 116),Z3637⟩,⟨⟨Z818,(R Z5870 u56 56),Z818,Z818⟩,⟨(R u101 Z1898 101),Z7647,(R u101 Z1898 101),(R u101 Z1898 101)⟩,Z2841,Z3854⟩,⟨⟨Z1203,(R Z6504 u104 104),Z1203,Z1203⟩,⟨(R u108 Z2256 108),Z7757,(R u108 Z2256 108),(R u108 Z2256 108)⟩,(R u121 Z3132 121),Z4192⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),(R Z4300 u56 56),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z6558,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u37 Z2281 37),(R Z7809 u104 104),(R u37 Z2281 37),(R u37 Z2281 37)⟩,Z3183⟩,⟨⟨(R u91 Z555 91),Z4592,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u85 Z1493 85),(R Z7137 u104 104),(R u85 Z1493 85),(R u85 Z1493 85)⟩,Z2451,Z3465⟩,⟨⟨Z749,Z5066,Z749,Z749⟩,⟨(R Z1657 u128 128),Z7429,(R Z1657 u128 128),(R Z1657 u128 128)⟩,(R u116 Z2699 116),Z3713⟩,⟨⟨(R u27 Z954 27),Z6159,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R (R (R (R Z2035 u8 8) u38 38) u39 39) u56 56),(R Z7681 u128 128),(R (R (R (R Z2035 u8 8) u38 38) u39 39) u56 56),(R (R (R (R Z2035 u8 8) u38 38) u39 39) u56 56)⟩,Z2946,(R (R Z3991 u8 8) u86 86)⟩⟩,⟨⟨⟨(R u70 Z288 70),(R Z4368 u86 86),(R u70 Z288 70),(R u70 Z288 70)⟩,⟨(R u82 Z1351 82),(R Z6624 u104 104),(R u82 Z1351 82),(R u82 Z1351 82)⟩,Z2325,Z3220⟩,⟨⟨Z640,(R Z4659 u56 56),Z640,Z640⟩,⟨Z1524,Z7170,Z1524,Z1524⟩,(R Z2562 u52 52),Z3551⟩,⟨⟨Z770,(R Z5462 u86 86),Z770,Z770⟩,⟨(R Z1761 u66 66),Z7451,(R Z1761 u66 66),(R Z1761 u66 66)⟩,Z2753,Z3756⟩,⟨⟨(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u86 86),Z6341,(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u86 86),(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u86 86)⟩,⟨(R u108 Z2145 108),(R Z7704 u128 128),(R u108 Z2145 108),(R u108 Z2145 108)⟩,(R u121 Z2978 121),(R Z4048 u8 8)⟩⟩,⟨⟨⟨(R Z350 u69 69),Z4464,(R Z350 u69 69),(R Z350 u69 69)⟩,⟨(R u91 Z1390 91),Z7070,(R u91 Z1390 91),(R u91 Z1390 91)⟩,Z2377,Z3276⟩,⟨⟨Z687,(R Z4719 u56 56),Z687,Z687⟩,⟨Z1553,Z7340,Z1553,Z1553⟩,Z2613,Z3596⟩,⟨⟨Z805,(R Z5747 u56 56),Z805,Z805⟩,⟨(R u108 Z1846 108),(R Z7482 u128 128),(R u108 Z1846 108),(R u108 Z1846 108)⟩,(R Z2804 u86 86),Z3816⟩,⟨⟨Z1182,Z6481,Z1182,Z1182⟩,⟨(R u108 Z2201 108),Z7735,(R u108 Z2201 108),(R u108 Z2201 108)⟩,(R Z3074 u52 52),Z4128⟩⟩,⟨⟨⟨(R u74 Z498 74),Z4536,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨(R u91 Z1424 91),(R Z7117 u128 128),(R u91 Z1424 91),(R u91 Z1424 91)⟩,Z2427,Z3384⟩,⟨⟨Z713,(R Z4829 u8 8),Z713,Z713⟩,⟨(R u91 Z1596 91),(R Z7362 u104 104),(R u91 Z1596 91),(R u91 Z1596 91)⟩,(R u116 Z2682 116),Z3644⟩,⟨⟨Z822,Z6105,Z822,Z822⟩,⟨(R u101 Z1936 101),(R Z7652 u104 104),(R u101 Z1936 101),(R u101 Z1936 101)⟩,Z2856,Z3861⟩,⟨⟨(R (R Z1225 u8 8) u56 56),Z6522,(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,⟨(R u108 Z2262 108),(R Z7762 u128 128),(R u108 Z2262 108),(R u108 Z2262 108)⟩,(R u121 Z3142 121),Z4228⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24019 ok24019)
