import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1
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
private def s15772 : Store4 := (node (node (node (node (node (node (lf 1161964990027153414) (lf 1071965573703647302) (lf 1161964990027153414) (lf 1161964990027153414)) (lf 16845856923) (lf 69826438291503) (lf 1135014321366990912)) (node (node (lf 434201) (lf 15973711982) (lf 434201) (lf 434201)) (lf 110514274869385) (lf 8389615675) (lf 1135043455203901560)) (node (lf 1026919682362613922) (lf 15101255893) (lf 3359031) (lf 655411)) (node (lf 4362477609) (lf 15906676933) (lf 125357412974692) (lf 882793497424855054))) (node (node (node (lf 1006706695) (lf 14765293604) (lf 1006706695) (lf 1006706695)) (lf 17114325179) (lf 16175194349) (lf 1117009268907638868)) (node (lf 101715631349897) (lf 1794243) (lf 139105000128732) (lf 9127223304)) (node (lf 10920724715757726105608) (lf 16711950489) (lf 3211591) (lf 108863664291910)) (node (lf 434227) (lf 15503777959) (lf 1144021517937393688) (lf 130851414065166))) (node (node (node (lf 1188989886728962057) (lf 107763951239216) (lf 1188989886728962057) (lf 1188989886728962057)) (lf 581699) (lf 9224480056518695862450) (lf 1135032463510175844)) (node (lf 105014032031887) (lf 7449731087) (lf 70927023611969) (lf 2023578)) (node (lf 12483674274) (lf 1135030266232520916) (lf 3359079) (lf 1062937482117349384)) (node (lf 974887) (lf 16174882985) (lf 1026927928699289640) (lf 1802394))) (node (node (node (lf 927837190414786694) (lf 108864805060676) (lf 927837190414786694) (lf 927837190414786694)) (lf 56630687899719) (lf 16443416757) (lf 1135002773273673774)) (node (lf 1008911880453079192) (lf 5704933445) (lf 3326217) (lf 11006828580)) (node (lf 12819243183) (lf 6913040483) (lf 3187075) (lf 129751499767816)) (node (lf 8120639541) (lf 16846282987) (lf 131954483036212) (lf 120958091526192)))) (node (node (node (node (lf 1597573) (lf 1071986464424575084) (lf 1597573) (lf 1597573)) (lf 4362592303) (lf 13503584176538181550126) (lf 1008916280780783688)) (node (node (lf 1237015) (lf 15972958318) (lf 1237015) (lf 1237015)) (lf 1646789) (lf 16980599003) (lf 1080987066475216926)) (node (lf 1026919682362613892) (lf 15101255881) (lf 3359035) (lf 1802291)) (node (lf 132504104607919) (lf 15369543845) (lf 138551552508028) (lf 87970460729358))) (node (node (node (lf 9597689991) (lf 7305793448880598712356) (lf 9597689991) (lf 9597689991)) (lf 1581121) (lf 132507124990128) (lf 131955758227542)) (node (lf 120409073901723) (lf 14832738501) (lf 8658083951) (lf 891787497708085256)) (node (lf 97318121824393) (lf 1117010369560772760) (lf 3195211) (lf 6051171642093026263048)) (node (lf 1482931) (lf 15504023721) (lf 963877533244899358) (lf 8781541969884674048014))) (node (node (node (lf 7379454313395251101828) (lf 129754184122416) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 1859779) (lf 8121131093) (lf 1135033563021803622)) (node (lf 88521357598865) (lf 1513262256791076936) (lf 70926620958785) (lf 1310771)) (node (lf 128655344124066) (lf 8523620439) (lf 3162479) (lf 738665111048454152)) (node (lf 1515687) (lf 1080990369708572840) (lf 1144021519011135528) (lf 107762475335748))) (node (node (node (lf 97316511015049) (lf 130855037943876) (lf 97316511015049) (lf 97316511015049)) (lf 8486466157489772093634) (lf 1040503) (lf 131954281414720)) (node (lf 11208532131) (lf 121510330785989) (lf 3326223) (lf 1062947929356861476)) (node (lf 131404458762415) (lf 1876069) (lf 3383707) (lf 8707745983091911983112)) (node (lf 3825541145) (lf 1941613) (lf 878307492936286266) (lf 1310800)))) (node (node (node (node (lf 1335443) (lf 7305703376888051138596) (lf 1335443) (lf 1335443)) (lf 8523341883) (lf 132507191861423) (lf 1117002671837872200)) (node (node (lf 10671562903) (lf 120959433441348) (lf 10671562903) (lf 10671562903)) (lf 1486246157188972610) (lf 17114816699) (lf 1080987069293789256)) (node (lf 6912598055) (lf 16711868569) (lf 3408193) (lf 16577822828)) (node (lf 132503030800529) (lf 9003074083391570215076) (lf 878307490654584856) (lf 8707601871202370748430))) (node (node (node (lf 11208351879) (lf 990900780679086116) (lf 11208351879) (lf 11208351879)) (lf 106115288670369) (lf 2056437) (lf 1026943873429831776)) (node (lf 981886983952621714) (lf 663631) (lf 1148555360443678910) (lf 135798813884424)) (node (lf 11879653541) (lf 14832853203) (lf 3293521) (lf 8781289765007005958152)) (node (lf 11363716797751741530148) (lf 16711999657) (lf 1135014319085289502) (lf 1310874))) (node (node (node (lf 1171471) (lf 891809488611885104) (lf 1171471) (lf 1171471)) (lf 1459221259681833026) (lf 7852564533) (lf 139654084452478)) (node (lf 123705863954577) (lf 184724396580936) (lf 3195139) (lf 107762877915204)) (node (lf 164933992316964) (lf 12913288357932333449294) (lf 3473779) (lf 96766150443016)) (node (lf 1466535) (lf 7449976939) (lf 1008913530592428078) (lf 891802896910827556))) (node (node (node (lf 96766755192968) (lf 129755660517446) (lf 96766755192968) (lf 96766755192968)) (lf 8486466157489704943750) (lf 2089207) (lf 1135017066924834888)) (node (lf 1859747) (lf 134705007206597) (lf 3424553) (lf 120958292983856)) (node (lf 16040452239) (lf 13134604257418382426180) (lf 107213659177000) (lf 891787501600555016)) (node (lf 12416622761) (lf 139104396091621) (lf 900827140743299136) (lf 1310848)))) (node (node (node (node (lf 11074084997) (lf 792723702961012772) (lf 11074084997) (lf 11074084997)) (lf 12953575583) (lf 8855513644349823500462) (lf 1008922877850550356)) (node (node (lf 1253401) (lf 120959567659078) (lf 1253401) (lf 1253401)) (lf 1925325) (lf 1711436586065756268) (lf 1080987070233313366)) (node (lf 1384489) (lf 16711852233) (lf 3195205) (lf 1466496)) (node (lf 1080961229026295952) (lf 13208400242012120989734) (lf 1026927927625547800) (lf 107761669537806))) (node (node (node (lf 1122313) (lf 1071946878650286116) (lf 1122313) (lf 1122313)) (lf 106115624206496) (lf 2023635) (lf 1135030264486920288)) (node (lf 105014166282395) (lf 7449731143) (lf 70927023841377) (lf 98418103107632)) (node (lf 101716705222793) (lf 16846119067) (lf 3318163) (lf 792721504474628104)) (node (lf 1098979476296319140) (lf 16711983273) (lf 900827139132686376) (lf 1062946279418331184))) (node (node (node (lf 113811198713999) (lf 1071953475720052784) (lf 113811198713999) (lf 113811198713999)) (lf 8412634141899923931268) (lf 16980549861) (lf 900803498022076440)) (node (lf 123708011454617) (lf 14430150867) (lf 3383707) (lf 806241101328810020)) (node (lf 61026184060943) (lf 1843297) (lf 3424633) (lf 107761266884616)) (node (lf 9076653869361316282518) (lf 15906726115) (lf 900827139937992756) (lf 90170691944484))) (node (node (node (lf 14161240211) (lf 15838576720) (lf 14161240211) (lf 14161240211)) (lf 44535120453641) (lf 1693419988264583224) (lf 1144037460319125600)) (node (lf 6778331173) (lf 12618104419007622332438) (lf 3440943) (lf 13154803780)) (node (lf 1450033) (lf 15369789605) (lf 107215269789760) (lf 10335928334)) (node (lf 12953526425) (lf 1135039063399416012) (lf 1026927930309902400) (lf 1071964474192019524))))) (node (node (node (node (node (lf 1106053) (lf 129753110380624) (lf 1106053) (lf 1106053)) (lf 1126004372998078618) (lf 13503584176538450182222) (lf 1144021520621748288)) (node (node (lf 696345) (lf 1802368) (lf 696345) (lf 696345)) (lf 1646791) (lf 8523833435) (lf 1144050654458658936)) (node (lf 1026913085091496068) (lf 14430150857) (lf 3408183) (lf 1466448)) (node (lf 106114751783081) (lf 15906676901) (lf 126456924602470) (lf 891800696679612430))) (node (node (node (lf 4764803079) (lf 129753378816036) (lf 4764803079) (lf 4764803079)) (lf 12819226783) (lf 132507192107185) (lf 1135023667417153620)) (node (lf 10805780617) (lf 1925315) (lf 139105000063196) (lf 12013600776)) (node (lf 10920724719606218145800) (lf 16711753881) (lf 3227975) (lf 135804451602502)) (node (lf 483379) (lf 131407143297191) (lf 878294296917508126) (lf 9530507278))) (node (node (node (lf 110512261177481) (lf 108863462883376) (lf 110512261177481) (lf 110512261177481)) (lf 1614019) (lf 2007157) (lf 1144039662764933220)) (node (lf 720663361889681550) (lf 16040714439) (lf 70926889590881) (lf 90170691313700)) (node (lf 15704899746) (lf 1135030266232520908) (lf 3408231) (lf 90169080578056)) (node (lf 93696104730989123072213014) (lf 16711753897) (lf 131954482937896) (lf 15838953580))) (node (node (node (lf 927837191354318991) (lf 13153992772) (lf 927837191354318991) (lf 927837191354318991)) (lf 98531217821735768226848834) (lf 9298276040562678857908) (lf 900818891184865332)) (node (lf 1008911880453079184) (lf 7852433477) (lf 3162383) (lf 1112496871106445348)) (node (lf 11879702671) (lf 15504023779) (lf 3219847) (lf 130851011411976)) (node (lf 4362543145) (lf 1958123) (lf 1116999922052169780) (lf 1062946279820984368)))) (node (node (node (node (lf 1204359) (lf 129753110544492) (lf 1204359) (lf 1204359)) (lf 4362592287) (lf 140203907735783) (lf 1026930679290298440)) (node (node (lf 2080579607) (lf 990900782826569796) (lf 2080579607) (lf 2080579607)) (lf 13490495625) (lf 16980598971) (lf 1080987067548958766)) (node (lf 1368103) (lf 16711950551) (lf 3391803) (lf 15838576691)) (node (lf 132503030849681) (lf 134706081079493) (lf 139651064135806) (lf 90169483231246))) (node (node (node (lf 10134560903) (lf 990899681167441956) (lf 10134560903) (lf 10134560903)) (lf 70922862534705) (lf 1007733) (lf 1117010368419266646)) (node (lf 119857371898002) (lf 15906480325) (lf 70927023726655) (lf 891811141637423112)) (node (lf 11879653543) (lf 1117015867253129368) (lf 3178833) (lf 6493893499862860808200)) (node (lf 1532083) (lf 16712081639) (lf 1008913529518686238) (lf 1071934784022380558))) (node (node (node (lf 7379454317793297612932) (lf 130853695766576) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 1613893) (lf 8121131061) (lf 1144040762276560998)) (node (lf 106113677910169) (lf 1513262256791076936) (lf 14167680482238421467232) (lf 1466528)) (node (lf 401445) (lf 6510272543) (lf 3309935) (lf 990882087102087176)) (node (lf 1515671) (lf 1117019166727536808) (lf 878307492130979886) (lf 792723705108496420))) (node (node (node (lf 97317584773263) (lf 13154385988) (lf 97317584773263) (lf 97317584773263)) (lf 7896134315035445444742) (lf 974951) (lf 1116998270368809024)) (node (lf 1351843) (lf 14832804037) (lf 3375385) (lf 11811577904)) (node (lf 131403519221903) (lf 59930162520133) (lf 3309953) (lf 891787498379329544)) (node (lf 8120639529) (lf 7315742821) (lf 900827140340645946) (lf 1802400)))) (node (node (node (node (lf 1597587) (lf 990888686051000356) (lf 1597587) (lf 1597587)) (lf 4228243487) (lf 140203773452463) (lf 1135017070347386952)) (node (node (lf 14429642899) (lf 1071965570347958342) (lf 14429642899) (lf 14429642899)) (lf 1695949) (lf 16846119099) (lf 9371954905720602493000)) (node (lf 11745435815) (lf 15101239497) (lf 3440961) (lf 15972810803)) (node (lf 132504104607889) (lf 1892455) (lf 900827138058944536) (lf 96766553096206))) (node (node (node (lf 13355835527) (lf 8707755005684329529380) (lf 13355835527) (lf 13355835527)) (lf 869299194036617376) (lf 2007267) (lf 1035951072684589152)) (node (lf 1302559) (lf 7449747535) (lf 140204511772862) (lf 9529876494)) (node (lf 101716168319113) (lf 16846135515) (lf 3342673) (lf 639585922467348488)) (node (lf 134702591025317) (lf 16712081637) (lf 1144021518340046878) (lf 792723704705843236))) (node (node (node (lf 1216014782356905990) (lf 990900781484392496) (lf 1216014782356905990) (lf 1216014782356905990)) (lf 1459221260487139394) (lf 16980582645) (lf 1135043458626453624)) (node (lf 123708011454623) (lf 1728595) (lf 3227907) (lf 135802974896198)) (node (lf 1433647) (lf 12913288357932333383710) (lf 3252619) (lf 7231916385199915925512)) (node (lf 1564839) (lf 7449960547) (lf 1116999921649516590) (lf 120957286219812))) (node (node (node (lf 96767761850510) (lf 130855172161606) (lf 96767761850510) (lf 96767761850510)) (lf 1646665) (lf 2023655) (lf 1144024266179592264)) (node (lf 1351717) (lf 1098999269653364932) (lf 3457321) (lf 1062947930162167856)) (node (lf 131403384938639) (lf 13134604257418382426148) (lf 107214061830190) (lf 74775381278728)) (node (lf 12416622745) (lf 9298240007368016167116) (lf 954870336271843392) (lf 891820489096872004)))) (node (node (node (node (lf 13221568645) (lf 107763145932836) (lf 13221568645) (lf 13221568645)) (lf 17114341567) (lf 9372026984762365821102) (lf 1026937276360065108)) (node (node (lf 1261038683667218440) (lf 8781713137456840015942) (lf 1261038683667218440) (lf 1261038683667218440)) (lf 1695939) (lf 139105067180253) (lf 1144046261780856928)) (node (lf 26940786647049) (lf 16711852185) (lf 3227973) (lf 2023552)) (node (lf 1080969475564880016) (lf 16040911075) (lf 131954482806808) (lf 9530114062))) (node (node (node (lf 40134926082057) (lf 1071977668599988260) (lf 40134926082057) (lf 40134926082057)) (lf 869299194036617376) (lf 2056419) (lf 1144037463741677664)) (node (lf 88521357582479) (lf 5302181903) (lf 70927023841345) (lf 1261619)) (node (lf 12416589993) (lf 139103322218709) (lf 3375461) (lf 10738532360)) (node (lf 134152566751396) (lf 15369576617) (lf 954870334661230632) (lf 13154598980))) (node (node (node (lf 113811198828687) (lf 1062970470150537264) (lf 113811198828687) (lf 113811198828687)) (lf 8412670170696942895236) (lf 16980549845) (lf 900812294115098664)) (node (lf 123708011454609) (lf 14430134419) (lf 3178761) (lf 1112485875990003748)) (node (lf 11142328850567662002214) (lf 8657838161) (lf 3449251) (lf 108860778528776)) (node (lf 4362543157) (lf 16846266603) (lf 954870335466537012) (lf 11812470832))) (node (node (node (lf 945853788618670227) (lf 15972810832) (lf 945853788618670227) (lf 945853788618670227)) (lf 44535120437257) (lf 2040053) (lf 131956697333860)) (node (lf 55528894308389) (lf 14430134471) (lf 3522863) (lf 13154312260)) (node (lf 3288719401) (lf 130307497681093) (lf 109964250185800) (lf 738678309348737038)) (node (lf 16711688377) (lf 1135037413930598604) (lf 1035935129564659776) (lf 108862389223494))))) (node (node (node (node (node (lf 1204357) (lf 129757137338476) (lf 1204357) (lf 1204357)) (lf 1564735) (lf 13503516619794991923246) (lf 954873085252239432)) (node (node (lf 5704687641) (lf 130857722298476) (lf 5704687641) (lf 5704687641)) (lf 13490512009) (lf 17114833147) (lf 7379508360984463310872)) (node (lf 8412526037914533249156) (lf 16711868629) (lf 3424567) (lf 974928)) (node (lf 97318524493969) (lf 16443547845) (lf 16107724944) (lf 87970460336142))) (node (node (node (lf 2617368583) (lf 130852890460196) (lf 2617368583) (lf 2617368583)) (lf 17114325167) (lf 16175194289) (lf 1144030866671910996)) (node (lf 12416458905) (lf 1925339) (lf 139104597410012) (lf 9127780360)) (node (lf 92919941079177) (lf 1117015867253227720) (lf 3342663) (lf 1112518863621029958)) (node (lf 417827) (lf 9076870067985174806694) (lf 878307491057238046) (lf 990899679691046926))) (node (node (node (lf 6198790635083801870468) (lf 11811815472) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 1630403) (lf 8389599349) (lf 131956831969382)) (node (lf 855771900802187414) (lf 13893165199) (lf 70926889590849) (lf 90170691870756)) (node (lf 15704998062) (lf 1135028616763703500) (lf 3457383) (lf 7231862342004387381256)) (node (lf 1515699) (lf 1117024664420122824) (lf 1116999921246863400) (lf 15973171310))) (node (node (node (lf 927837191354310790) (lf 14765555780) (lf 927837191354310790) (lf 927837191354310790)) (lf 98530627489893313900199942) (lf 2023543) (lf 900825488254632000)) (node (lf 1008911880453030032) (lf 14832804051) (lf 3211535) (lf 120958292885540)) (node (lf 16040468655) (lf 15369789603) (lf 3416479) (lf 9127854088)) (node (lf 4362543129) (lf 1925347) (lf 1135014320561684532) (lf 13154648132)))) (node (node (node (node (lf 1335431) (lf 96768029491236) (lf 1335431) (lf 1335431)) (lf 4228341807) (lf 132507192058031) (lf 1035937878545055816)) (node (node (lf 5838675991) (lf 8707755023276515573828) (lf 5838675991) (lf 5838675991)) (lf 1646729) (lf 17114816747) (lf 1080987068354265146)) (node (lf 3154452519) (lf 15101255833) (lf 3440955) (lf 15839158380)) (node (lf 106114751733905) (lf 134706081079461) (lf 878294296514854936) (lf 738668409583337486))) (node (node (node (lf 11208302727) (lf 8707745998485074772004) (lf 11208302727) (lf 11208302727)) (lf 1441187619047669808) (lf 111830139851395718072385586) (lf 1135024766928781398)) (node (lf 119859250970779) (lf 15906611405) (lf 8658083903) (lf 98415418146824)) (node (lf 11342766217) (lf 1117015867118911640) (lf 3211601) (lf 78074452492296)) (node (lf 1466531) (lf 16175128777) (lf 1026927928028200990) (lf 78073916162062))) (node (node (node (lf 7379454317793767399558) (lf 11812208688) (lf 7379454317793767399558) (lf 7379454317793767399558)) (lf 55531042054213) (lf 8389566517) (lf 136355549569144)) (node (lf 123705863954585) (lf 184723389923400) (lf 14167680482238421270592) (lf 2023584)) (node (lf 892977) (lf 8523620383) (lf 3482023) (lf 8707601867903835865096)) (node (lf 2023609) (lf 1117024664419893416) (lf 900827139535339566) (lf 11007164452))) (node (node (node (lf 97317584773257) (lf 13288210502) (lf 97317584773257) (lf 97317584773257)) (lf 8486430125394151096454) (lf 974935) (lf 1144019868133081152)) (node (lf 15235063971) (lf 16443482325) (lf 3375401) (lf 12013928496)) (node (lf 11745419407) (lf 64328745918533) (lf 107212585435160) (lf 990900778800037896)) (node (lf 8120639513) (lf 8389501029) (lf 1008913531397734458) (lf 15839002732)))) (node (node (node (node (lf 1597603) (lf 8707655926492527198244) (lf 1597603) (lf 1597603)) (lf 12953575611) (lf 9372026984762366017742) (lf 1144024269602144328)) (node (node (lf 14429708439) (lf 108860241739846) (lf 14429708439) (lf 14429708439)) (lf 1679555) (lf 9372081034554964132026) (lf 1144046260170244168)) (node (lf 15503532199) (lf 16711950549) (lf 3547567) (lf 15972884590)) (node (lf 864788446912512144) (lf 13208400242012121219110) (lf 954870333587488792) (lf 7231916388498450808846))) (node (node (node (lf 13355901063) (lf 8781541981979301953572) (lf 13355901063) (lf 13355901063)) (lf 106115624272048) (lf 2007251) (lf 131956429316192)) (node (lf 88521357615255) (lf 5436465167) (lf 140204243271870) (lf 12013797530)) (node (lf 12416524453) (lf 14832853147) (lf 3359063) (lf 10335879176)) (node (lf 101167217918116) (lf 16175112393) (lf 878300894658461736) (lf 11007115300))) (node (node (node (lf 1216014783430647814) (lf 8707755012281399296048) (lf 1216014783430647814) (lf 1216014783430647814)) (lf 8412670172896167502018) (lf 16712114389) (lf 1144050657881211000)) (node (lf 106113677861009) (lf 5839167571) (lf 3326211) (lf 14765416608)) (node (lf 26941189316623) (lf 12913288357932064948254) (lf 3375481) (lf 990888684171952136)) (node (lf 1564823) (lf 8255299691) (lf 1135014320159031342) (lf 1062939682751217700))) (node (node (node (lf 96767761850504) (lf 13288603718) (lf 96767761850504) (lf 96767761850504)) (lf 44535120453701) (lf 2023639) (lf 131956428898400)) (node (lf 2751766563) (lf 1761367) (lf 3522857) (lf 1112519961656279088)) (node (lf 131404458745999) (lf 15906676963) (lf 107214464483380) (lf 1062970467466182664)) (node (lf 16711622837) (lf 1135039063399416036) (lf 963877535526600768) (lf 107762877595716)))) (node (node (node (node (lf 13221798021) (lf 108862657576996) (lf 13221798021) (lf 13221798021)) (lf 12819325103) (lf 9372026984762097385646) (lf 1035944475614822484)) (node (node (lf 88520954929289) (lf 129757136912464) (lf 88520954929289) (lf 88520954929289)) (lf 1794255) (lf 139104664527069) (lf 2023475)) (node (lf 10920724719606218145828) (lf 16711950537) (lf 3342661) (lf 1112519962998456388)) (node (lf 8855301943827497287824) (lf 15504007367) (lf 1116999920173121560) (lf 14765113358))) (node (node (node (lf 1188989885655097350) (lf 8781713118765142343716) (lf 1188989885655097350) (lf 1188989885655097350)) (lf 106115221553312) (lf 2056403) (lf 131956697751652)) (node (lf 105014166282383) (lf 909391) (lf 70927023808609) (lf 1466522)) (node (lf 11879653513) (lf 9298167940976811344076) (lf 3391845) (lf 891800696276959240)) (node (lf 466983) (lf 16712081609) (lf 963877533915988008) (lf 13288816710))) (node (node (node (lf 783713206245908614) (lf 1071977669405294640) (lf 783713206245908614) (lf 783713206245908614)) (lf 8412670172895966150788) (lf 16980549813) (lf 1134999474738790440)) (node (lf 864779649745617040) (lf 8043744303020015894674) (lf 3211529) (lf 11006271524)) (node (lf 91277957943850287122137102) (lf 15101304993) (lf 3473785) (lf 9127460872)) (node (lf 3825639465) (lf 1941739) (lf 1008913530995081268) (lf 882802294725836848))) (node (node (node (lf 204819) (lf 1048656) (lf 204819) (lf 204819)) (lf 13490512069) (lf 2039993) (lf 136355549151352)) (node (lf 6778429477) (lf 14430036119) (lf 3391797) (lf 16577495108)) (node (lf 4362477615) (lf 130307497681061) (lf 116561319952468) (lf 792721504877281294)) (node (lf 1414197357364863026) (lf 1135039063399366860) (lf 131954483134528) (lf 120959567921222))))) (node (node (node (node (node (lf 1335429) (lf 130856648966254) (lf 1335429) (lf 1335429)) (lf 4362592315) (lf 13503584176538449985582) (lf 963880284506996808)) (node (node (lf 696373) (lf 15838740588) (lf 696373) (lf 696373)) (lf 13490512009) (lf 16980599019) (lf 1144046256949018648)) (node (lf 1026919682161262724) (lf 14430150809) (lf 3522871) (lf 2023504)) (node (lf 106114751783057) (lf 16443547813) (lf 136352529252472) (lf 1071944681774759950))) (node (node (node (lf 4764852231) (lf 11006902308) (lf 4764852231) (lf 4764852231)) (lf 17114325151) (lf 16175177905) (lf 1008923977362178134)) (node (lf 12416393353) (lf 1053962173398220994) (lf 2089087) (lf 16577003528)) (node (lf 11342766245) (lf 1117015867253227672) (lf 3162443) (lf 720654014831771656)) (node (lf 417811) (lf 16175128805) (lf 954870333990141982) (lf 990900779202691086))) (node (node (node (lf 7379382255801213173892) (lf 14765391920) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 1728707) (lf 8121131109) (lf 1117019164512288870)) (node (lf 855771900802187406) (lf 16040714383) (lf 70926889394241) (lf 135800693194788)) (node (lf 15704998050) (lf 1135030266232471756) (lf 3539303) (lf 7305649318299359805448)) (node (lf 1564857) (lf 1117024664420122792) (lf 1135014319756378152) (lf 1261696))) (node (node (node (lf 88520417992841) (lf 129755526299716) (lf 88520417992841) (lf 88520417992841)) (lf 98531217785703672605851654) (lf 991351) (lf 1008911879311720512)) (node (lf 1335331) (lf 14295916741) (lf 3244303) (lf 135804451323940)) (node (lf 97318524477583) (lf 8634112179769926238370) (lf 3539325) (lf 990899679288393736)) (node (lf 8120705081) (lf 2056427) (lf 1144021519816441908) (lf 13288865862)))) (node (node (node (node (lf 1597575) (lf 7231916400593078714404) (lf 1597575) (lf 1597575)) (lf 4228341791) (lf 140203907735727) (lf 131954818703432)) (node (node (lf 5838725143) (lf 891820486949388356) (lf 5838725143) (lf 5838725143)) (lf 876635) (lf 17114816731) (lf 1080987068756918336)) (node (lf 6912548903) (lf 16711868617) (lf 3350935) (lf 15838666860)) (node (lf 132504104607913) (lf 130307497435301) (lf 878300893584719896) (lf 990882087504740366))) (node (node (node (lf 13355786375) (lf 891802891542118436) (lf 13355786375) (lf 13355786375)) (lf 106115691323553) (lf 2023669) (lf 1144031966183538774)) (node (lf 119859250946194) (lf 5436465223) (lf 140204511772910) (lf 135804451094536)) (node (lf 97318121808009) (lf 1794139) (lf 3244369) (lf 8707502788712033533960)) (node (lf 1466515) (lf 16175128745) (lf 131954482855966) (lf 1071977667123593230))) (node (node (node (lf 7379454317793767399556) (lf 990899681972748336) (lf 7379454317793767399556) (lf 7379454317793767399556)) (lf 1459212463588810818) (lf 7852564565) (lf 138554572824700)) (node (lf 106113677910161) (lf 184724396580942) (lf 3162371) (lf 107762877497395)) (node (lf 892965) (lf 8523538463) (lf 3391859) (lf 8781388844198808289288)) (node (lf 1564851) (lf 1117024664285675688) (lf 954870335063883822) (lf 882795697656070180))) (node (node (node (lf 87970662170760) (lf 14765572166) (lf 87970662170760) (lf 87970662170760)) (lf 8486466154191170060422) (lf 2040055) (lf 131954818285640)) (node (lf 1368227) (lf 16443416773) (lf 3408169) (lf 16577331248)) (node (lf 12819226767) (lf 59930162274341) (lf 107212988088350) (lf 8707754990291166740488)) (node (lf 12953526453) (lf 139104396091627) (lf 1135014320964337722) (lf 15973220462)))) (node (node (node (node (lf 873787397950718084) (lf 8781442902787499622436) (lf 873787397950718084) (lf 873787397950718084)) (lf 12953575599) (lf 9372026984762366017710) (lf 963886881576763476)) (node (node (lf 14429642887) (lf 1062970471626932294) (lf 14429642887) (lf 14429642887)) (lf 1794253) (lf 2072701) (lf 1144046260975550548)) (node (lf 15503581351) (lf 15101239449) (lf 3178821) (lf 16577839214)) (node (lf 1080969475564880040) (lf 13208400238163494748198) (lf 1008913529116033048) (lf 990888684574605326))) (node (node (node (lf 13356032135) (lf 120957285564452) (lf 13356032135) (lf 13356032135)) (lf 106115624272032) (lf 2056439) (lf 1117015865977405536)) (node (lf 88521357615247) (lf 647239) (lf 70927023841401) (lf 98417297801252)) (node (lf 11342749833) (lf 14698569883) (lf 3162463) (lf 738678308946083848)) (node (lf 134152768102578) (lf 16175112361) (lf 878307491728326696) (lf 11812421680))) (node (node (node (lf 1216014783430770703) (lf 8781541988576371720240) (lf 1216014783430770703) (lf 1216014783430770703)) (lf 7822338331541218279556) (lf 16712114357) (lf 1144052856904466556)) (node (lf 123705863905425) (lf 6107603027) (lf 3416479) (lf 130852622098542)) (node (lf 61026184060967) (lf 12913288354633530064926) (lf 3408249) (lf 8707655911099364409352)) (node (lf 2023615) (lf 16040960235) (lf 878307492533633076) (lf 1071946882005975076))) (node (node (node (lf 10403111059) (lf 1802320) (lf 10403111059) (lf 10403111059)) (lf 40136939708425) (lf 2039929) (lf 1117015862554853472)) (node (lf 3557105701) (lf 5839151175) (lf 3391789) (lf 13153894451)) (node (lf 8781505959783715618958) (lf 15369789637) (lf 107214867136570) (lf 8781713103371979554824)) (node (lf 12953526441) (lf 1080994218402152652) (lf 1008913531800387648) (lf 120959433703492)))) (node (node (node (node (lf 107763146489989) (lf 11006509092) (lf 107763146489989) (lf 107763146489989)) (lf 12819325087) (lf 9372022478413690945710) (lf 131955624009812)) (node (lf 10268893321) (lf 1925327) (lf 139105000128748) (lf 1466487)) (node (lf 10920688686960707141640) (lf 15101141145) (lf 3162439) (lf 135802840416324)) (node (lf 1466419) (lf 16040911047) (lf 1135014318682636312) (lf 129751902421006))) (node (node (node (lf 1188989886728839174) (lf 1062939680603734052) (lf 1188989886728839174) (lf 1188989886728839174)) (lf 565315) (lf 2056371) (lf 1117018065000661092)) (node (lf 87421577519247) (lf 647183) (lf 70927023808577) (lf 1261687)) (node (lf 12416524425) (lf 1008927827197329612) (lf 3457381) (lf 87970057682952)) (node (lf 974905) (lf 16712081577) (lf 1008913530189774888) (lf 1261648))) (node (node (node (lf 927828394321764486) (lf 8781713125362212110384) (lf 927828394321764486) (lf 927828394321764486)) (lf 1630279) (lf 16443547829) (lf 1144006673993547816)) (node (lf 1008894837821472912) (lf 1744981) (lf 3227913) (lf 12013830180)) (node (lf 11879702695) (lf 15101296800) (lf 3539321) (lf 14765064200)) (node (lf 3825639449) (lf 16040943843) (lf 1026927929504596020) (lf 891809493980594224))) (node (node (node (lf 696339) (lf 15839494252) (lf 696339) (lf 696339)) (lf 13490512069) (lf 2056315) (lf 139654084034686)) (node (lf 810740302977712260) (lf 1108003719927611542) (lf 3473717) (lf 13288128563)) (node (lf 35737416622121) (lf 16443613413) (lf 123158389719136) (lf 10738581518)) (node (lf 12819325083) (lf 1957999) (lf 1116999922857476160) (lf 1062958374448889926))))))
set_option maxRecDepth 524288 in
private def p15772 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x13ea27ac51509e9070e2ad81c289ab143c26a44e98a1e13a2148c563052100062b180008a7b153429f45398aca153a29bc5650a79142e2b2850a89ef159427b45298a7215aa269c55309a5148e2a985228a07158428144cf8ac2133a293c5610a9114162b08536885b154421642918a520a42281c5270521070e28281c289a3140c0e1400189a2000226ac4d50001134e2698000899f133c00048b1857622c2459c01b04b11c0623888ce84e309141384269848a09a2258c47109610b7612382dc84af090c12b44b588e212d203dc1af00f506de0d481b6822f11cc08b43a588e60e920edc45103b509be122826e84d70914135436784920d9a12ac24304a90976121825c84b7090c12d42598486096228dc2c311650bfe23a82fe80630b1c018451980d6058c05b8063053e128a271c2df067d04a6380886d108a04a4129c06b00660b1445e41298e0221b442287070e06094c09487be84a72114380886d0f361efc43c8253029e207a129c96504a6218a136c23f12a1094e1ae83350eba008412287070e06138c13981310a3600140018431015e02cc100805309ca158c28c8253020225841a1834105260bb4172826d073a11024b0c45d093d094e11f824506d20de41c3825308820b7c17d82dc8a3703ac1ae87070e06040c07f8379070e06dc23e80a5065a0b944b0844107ce051a271c23f0eba008428d8005086202cc02984e509c6158c2b0851909b625464a8824e8a3703ac3ae802112d2146c28c85530ac6139c26e8053007a00fc05980990232038408180ff08be237a4b4c23f04a20da44b3c1310205259619a896386ba2482489c2c3054d224e199889282730064489412980da0a141ae80a3009a037c09c8129017202d40ec49618e0e1c0c07f810308be0de4100844092430aa44904701908a1c043cd895f8e0e1c0c3df835d12bb01ac05b843101c6002c03b822f046201740b381d88a9714e42a5495b86ee0e1422049598552090c175825c92af058c075814109460a7c1f3820300c52556254840692a3020c01e470192a2218c4228701128f01b4382c28d128d1c0643c8241108a1c04382875d04ee053c4ab856306ba25524abc027048213742728521007a00fc029805504ca023410988b7821a22da4aac8790a3214a4128824f029e0da41f582df103e0a4409880eb065e040419f83410532117424f89538916051a4a6c02b12992546154835d05d60cfc4a7c3350f7d253601681d892970f4420348b7807e00f40f488b691a3234408e44e18a1e13824a4c2790599251e051804f827a01360268003009d05ce12182a905d6007412b410987c605940a141018212001c0804031806205cc0304945817e0762449c33108810ade15b8892928704fc0ec450783861454283492b87ca24aa1b1c3cf079a0d8c1d2494188a6127a47ec24305520a2c00d88fc927f091c153493d8486007412c48a38356228a49dc5f70c0612f42ff466d891e2292335c16f03b1080e0d5821f0405199e3368667097a19aa49cc1ab040524de1f38440926b03ac0a3493387c60512498c1f90469153e2a7842c925f0034081491f82e2247a1efc3e107be1102496c149001a0192449c2b1057a224a495c0f1029124a62458148924f0924220492581d603fa491c1f704692486175833e923f0f8c20d491d80c601940148074923705c448cc3e30945245e014806700bd24561f18148922703ac00b491180d605ac030490f835e06b400b490d873e09fc466490b82e20182463c2ad118d242605d80bd03b1227e087889e895f11c425748db88e2088446d49078916127a482c1a903e606da481c03d09c6158426d490191fe14b226fc55309bd23fe2b1851891fb0bac12b48fb8a46154c27348f98a6e1584295456988d6227a284c5690a111446288822c85f30dd422042d5811e0b5417c44b388e212cc0ea82fe91ef028c02348f581460382479c2e5088123c6172833e91df089420c48dd88b22372473c1f70436063c11a453591ce14d245bc11d038622dc27648ed88ba06e2475c471090a12ba474c1a903de11740db4501838611e428088e78ad2155226bc4d70a1607f2470c1eb08ce2382279c54d09e5239628985598ab61562471c459094106ee0d481ba91c3048c23c84f30a9a157246fc1a903de06da46ec3f1093d031e0f584670342112c07b8479036213f42ab40c38186075406345458a9a151227ec56509f9236e24884b289b3136428081c289e3156c27845418ad21502275c1c3116e13aa46cc28d11af028c02546ab84ea1aaa3a4c74904ea1d1246ac1ab08e2124422041b9835206e2469c0f9023923462a0856909d9233e24284b0894b0f74251c0eb028510c619a80aa836b06a40da423d894a10c42514239847a071c11c44f98aa6146a0aec15d038613e42ad8504919b091413648cb82ca1062464c1ef046d0dbe11f836f04a1231e1ee82a6918b0f5c15348c3893a1102460c15900a922fe011803e917b058c03048bb827a012245cc1f90475147e2b0851e916f15a428048b5825e0122459c015001a0e7c13648b1804e0152457c137009122b611388ab890a2292454c56109c5027604e81d8914f081c0fec1a303f9229623884b291470884248820291430b1c032441388e2104c08bc1170749076e0ed81a101fa06c2095c13b0256076244fc3610729) (q (ReplayFast.packedGroup 6 0x140e1e882b30a050d5605982f506a90d1e013826686830d0414b834684cb009c13249c187ba051a45bc0210ac2014c01f803d0426022c0bd88b6937f00440a344899202093a1fec3b302050fd61fa829907f9121e2438489054d26f6143802f0a9926ee12182a9054d26e622584789273085449c49b780660b1403049b5844a103c38049b388ba122c49c81c7043a12940dc49b1881612d247cc2b1059223e41a844f78a5e0b32277c2b5059a13a402a4151823a054427b84ee92cf0074075838912cd255e21182c70831146628c89568a47148c2a449ab81d60a9419a83330946051c0b0893889ff13cc27f4373823a26ac1b949af854a0fda4d6c335067d26ae29b84ee84db14b4136852e8e070ff41fb84870e050f6e1c0897685d30f6c1ec82f105d21102467c8cf0a5513a627485329353140c29549a789c214ca291c5230a5d26961eb841a93270f8c4c949a3804e0aec02949a185fa09aa460c28d009914f6145853c85830b04460499f86860cfc22d848708812676141854c87170ce419b837b86f60e2c220499b85d609f412b4999871204124cbc2ad07ed250e0968942813f029c04f81d8932b01a40b18948931f09342fc466b82da19aa45ac019005201a445a498387a210120bac17512392516060894492ff1c1c15348d1821e234429f4975801a04123f4c41b074e107a027c04f0fd1244e122891292bf0e0412a49118032011c025812f00e521ee01b81d8908b03ac081416f804200f2094c143028e044c10e8176809f05bc051816f10f6013c4228129026e260a485c49b08821c1c484c39d118703c41b34129825205bc43d804f108a260c00c8383125e012a027c06d009d21ee146816e808b006402242038916080a43bc217046900c603382c70062242448b486d80ce00a4431c2c71215207e1ae80de8ebb0b1c488470787b61c0e1ec844086cb03fc081838d036d06761338153072610620b7c75d033a0d9443b81290e061c1c156816f048a0b1401988cd04d60e741ae82fb103e224c24e82ed068d207e15682a706860f6c46142b9912611041ed82a682df04a44af88450e061c1c436802312ea263c431814b103e0e0c2b2887b057226544bf82a1066a05ba4cac2b9004604a43818707053a25fe1ae897e8acb0b1c21083d7070615924afc95f10ed264e0b881489323090c15582a686cb0d9443b498d88a612824c5c339040202ba4c0c48b094125b6155879a86cb0d9440f896d130125ee0a9856b87ae0b0c210856a92db04a415687030e0e109c1ae897d12e10d961b28129055a1c0c383838306ba25ec17282ed07ba03ac1fd849b12da11024bdc383055a0cfc1a382a506660cc424e844101da25b61ce8366927b0044081491387ae244a3cdc38f12790d963cd819d0eba04a4436897506ca21144c1886d025225b44ac897b10c50d96094886d13160d924bac2ad04ee26344314365903e1d744c7886312ea0d924c7c129055a26361c082eb04a9262e21382ad070604c41fe83cf020212744a7c1f5036d23ee13388fb11610676141819c8acb15944c2416f87ba129407588c7028e05bc19989388f7f0ccc19a893882cf0f740a140a580660b14035805f00c2059c4848231014a03922b1c337088106763ae81290e061c1c3df879b0512218c4a7842113162604035856302d600c405e80bb121204ac118819c931704a440f898982e212924c3c361021e0e5422785438a8614dc1b94985855a0fcc49fc49d0936224c49f8440929f21dc436802312be21144a789838296207a4a7c7070e0604a41ae897d10da21ec15c8273129e25fe1568343067e127424d82df05ca093c220851707b203b428f83670726099a4bec2ad06fe0dd44498343067e126c47947bf90da09cc3ae828910c625f44ba897f10f621dc3df8981829621123dfc2bb0eba008c4ba80530166042400884310f7d25fe43c884506ca21da4bac4e509ce23fc26f897486cb04a4213835d055a1c0c38388b102a60f740a2814307ee0fe4245836506fe110444988f092fb04a440f896d12f70aec3ae80230ac21394273826d91fe137c136497187ba0fda4acc01d071e25622a6c2c30a99252609e84270331247e075813712e114f61558381116512c61ee89488923006c48f425d803a0e3c12e42218442124425842f986fe0be2216c3730a7a10b24bcc293053e0fda43cc2c110f125de1eb842107ed25a60b184a485df00741c783dd01d625a4083810305cf07c40db40a185ce0bbc220409d814202724bac277117e25ce07c825092e300644b7c383020525b60a984a492d7087449c496985560e2c1fd845b04b9254622d84a092930aac213838107ed011609b8044923f0a040178046921b124c10148cf9152014a45ec39f04d1227e183826a90f30084460456581da159229cc5390a8504a609488768ad70e7c20c456586f20e6c1b3456380d605ac16380628ac3008402a455b858a00cc0324553826e012a2a8c1591161153e14188cc8a9b0e7c466405f858a00cc02f4139805e091409c412990f2053c0a6881f108a04a40758109057a21ea2a4c2af12910b5623682d48a7f11ac44f439788d60e5a1ccc46b07310e562358394849f08fc1274251847e094223cc46708f1098e120826284cf090413341b1834206c2132c24104c91456163891e8a1f0b0c48644fb8a2a) (ReplayFast.packedGroup 6 0xe9204fc14f051a246c36d86d9013e1eca487c14d0ffe243c489c14b0fa9243e00c80eb026e24261608369020522be00c88ae92030bcc194428b80320a2a450c2b3055e215a44dca0d0a92046c133454f9286027402645278a4e252a1eac2c50a9d0f4e1e983d4909b02dc218483f825a0a344a188d709af11bc195404580ce00a4051804489a3135c2684175850605d22a9ca2510a9099e01182af0a5a14ac29788ff0a3e137c4ff825104ce261c01f4543895220fa1cac3610a860e522a2c5450ab9140e2a0855508f10f2600c828d0aa501de03b801682eb10a4337413385660abc44d4125826604940ec40c188520f2205fc2c51099027e01482c702e20f8c4508143017e030400380ef1286027c02540a78a0614aa04fc0a7013e25140ba450b8a161342335c335015904e601982c504d60bec17e88cd0742006409b8139009601ec05389450cd62472443c3d7110d230e0148019121d21ae002893c909b11cc23a803304e10fbe15683f507de0fea15cc2ad05711c26149886a828b0f740b18144835f06bc0d580ae8d6709d4166419f84ea272a029c053033e1aca375c45f1209158e19c85628d930d744be419f833e230c375814b1099067e0cf86ba8d3b051c4b58142833f1c2419a86c9016e02ac0088005016a230c375869d033e052c36e84a5020e040c0f8866a85a3240416848c380a6230c35948ef8012005407f48d788ea02540ec4887873e221a461c3dd02c6050c0068145084e230c02e80610332066c10c829302760fe42458939016e08da461c06b0d91145646d85148a4f149c29548bb857a2552160c2750582272a459c44708f122260a689d08a3301ac28c488782d6255a065c21901950d1e15d8346910707844dc487d87ba24d21f2c3e5118521d622e890490d70a7c1fc471385820b32093c1770392049c37fc1b702010b06480825080a71bfc37582c1004e014a160c709055a08fc1608713029625dc426c3830db91bfe1ee8709055a109c1fb8369109a014e02986fe909b08fc0d381a5004e133c28b825104ea013a029c6c9009e1aec38482ad06ba014c383c3350685014e35d849b093a0d74156819f066a244c19f871311d60b9434e80530e0e11041ad84a90d360fc44844827842e05da160c1a7034a134c27382c08fe323bc20a44e389c6093a299c2b5047e069c0d2802104f60b3426a85328f470a044594765803a1e6a38dc02313bd1c66157827904cd107643e80538fe21f1c3b28053128e2132029c0530f8e1d940a58827026e10743e387650296209c00c87f100a609cc01788d6883b21d413a886b11fa220a145c02900ce23da132c01b051622ea029c41d0a5a279c44487f10f8e1d94029886d0f45014e20e852d13ce2224510852109ca1f1c3b282b5137a21d401382650696014a20ec88311fe1fc43e38765145621340a588270e3221ac154828b08391c663e3876500321c6c38c8251029a0da444382ad094a03ac1ee81470206041c1fd89b3043a04cc0928335016a0762515c7f10f8e251c3b2490788ba241a2acc5590a19287e00a814286df09d41b747c7943e21ac3e3827b10f91f1e43e8a1f10d61fc44d7852d0a5e23fc26f89ff145621d43e38887029a213412980830f4600844ef47c7943e21ac4d7852d11fe27fc16f87f10f8e220c19a835d145b0ab419f4a2b943e21ac4d78a298a5a23fc4ff8a278a5e137c4f9c02313e5265e1ee8996944b00cc4ce4a2388ae253a493c247124d1a16043868494430ac41654a1f943e221c5118a2091970f8c21288ca8a37146c0844a23943e221c0a68967109928860a78826943f220c50ec38113c127be155827d12bd266e0a9816684bb0aac12e490d80360a0412b479b8552266a054c0a9121910760a6814b110e1e6c41340cb819627ba20bc41d053e105a50dc165123128660f788ec942f089425a4a15844a22aa0dcc1f508ae06e202ac2bb00a9237e23088de91cb239411649ed8afe005a4ecc9ed06e1107e15a88a913b107ce151841e836b07cc0da4353806614c41a9854b051e100a509c1ff0281038e06e831f01c526a64d482c89423086c25a4a0f895219ca497c003125d211600c8844934f0ad401082cd134e00fa506c2790a92269c45f40b580ee02d40554a0b83e206d21a9c2c50a6214ac2a5850506a60d4405982f500ca09c40a983930811282603280d100c126be15882cc852f0a5c4d74a078036096a502c1a3041e141a501c10f14030d841cb466d85660b3a1eac3d107aa10b20cec3d7055a19b41534055804e22a428f819d00a927fe13d824e93c30a2417589e093fb008445b80f9007d0fbe15682a507de0d12133c02304cd27ee1c183f490f700d443d44f780420ad401e84df09ed27e615a802104da0b32491c18d124527de0118277007927d60c9823893e7020c4ef49f180660b1413548bd858622f24f7c1f9046d27b623c85370aad27ae13e825493d309ec1654975800625d24f3c2b30599279615d826493c70ad416549e1855209520e1c2270969022e23381ed0116070a27dc4fb0a8d277e13d803c93bb0ad402a49038042240c02a49db829a273a4ecc52b0599275e1ba889293ab024c00b49d3835a03c444949d1829e20324e7c8490296208a4e6c2b50599272e15782cc939311cc2388414938f008401f49c5806a23324e1c02109dd))) (q (q (ReplayFast.packedGroup 6 0x19741de810d11c21a0208fc0c10e4e015e02b82b5029e0094060806f023e04c40cc8425139a14cc29685310a5614bc47f854b1152137c12888b707d605d436b411f829e030415a86c30d8a139202bc0c10efd0096060802500ae1cfc08f815301821fec15d8438823f03043c24057804a054c0608057023e13bc013873c823f0304393405782a600944e180c102f21e243c182fd0271009606080250e7e009414180c100de0afc1b587ad143605843d584b5141d009614180c100de146c0a780570e6e04c432d815302f200943374057829e1ca439981310cde109415b8730804b062427780570cca009410581e3023e13c4289822c8a370a0c060806f0cde054c21289c301821e2417e8786856f0acc15b44cb894e199c25f84c10ced10be217889504ee1dca217c27504f61dc21e8c1ab035a0522060c41d0a720302104c72104ee1ab2060c209128e03040a7804f04ea09ec1298746841314e410442b789520f441ad82c90a5a14c447f854b0a52094445d83ed02a6133411481948413082429380c102f2053c28d8839106a04e421742098a4e0ffc15b83d102f212a402782c906b614b429888ff0a9614a412888bb06da0fb426684cb0412079c47284788a87058c0cc45398a320302293c25301810b261ad82c88a371d7400681088a2313f4288448988fa11ec37f442f928e1d3a060c14f018210bc50d848904e6092c4a387490a361d1a244c27704f609cc50d851b105d10be027841d018209d413d814f085e251c3b1875b0ebe251c1bc89ab06ba0f4435386a306b619b4298854b1176054c251829911e2267a217c9470e8509be017826e86f30de41f2c39d07c9105e0978844868311c420b40c1829e03041a0878a814f029c4f34341809e04c40608a1b085d0306060814f00da0d04244804f056a1b8436e84e5939a14ac29784e39152137c45b4489829e1d0a1a0c0c1009e27e4098806d07d2273429688ff04a2093c1b482df10d61d7c1ae87350682262c201c3a1093d0afe0a982bf08710e5e47f852b0a5e094445484df13f90d5e26e84e5116d03061cb80c1128e053c02783570e8503061cb89470182100a21cc9030ac2139447f8083049d100e02783570ebd03061ae80c080af0ad44e684e900ad03062018425009e0d5c4e680c10a5a054c4d588ff09460a6427144038262013c1ab8402872f0e5c0a7878a872f0e5c212804f026210be1f487a113ce14b43ce88ff06ba0944127836905be1de443581010682262c4b043978262066420e804f02a605943d082fd89520bf21abc357072d100e0cc8153143603021cbc2b5029e270c0a98199084a2734299852d0a6214ac29788ff0a9622a426f8251116e0fac0ba871486d7053c3c642d78ac602c2060c2b5047e1a94350876307a20b34277852d0a62009401388ff0522152c127825105ae03044a5836d06d60e5c241853887ab122416643a1870e117408043578232269a17ec9e70566149a145c2c3073e232a133c8ff09c5088e17688f282eb11a4235840281db02fc391409f829224ac49b40418082013a022c13f025a0a3405180ec8083010413d80450ea201140208273005205d416280bf04d60bf404f828b00ce028c48b804d017a2224379894282eb0114020827504e621540ba828b029e20420bac2750fbd04ce22c8390808b0104022814d04e609d4099827b0ec104ce014828b00ce028c02680e9058a02fc135805f05fa02f40a5814d0dd2250a074c14d0db101160a6804481830acc4c14045808209ec060874080830ac40748133008a01040ba822304ce053c166852d0a6223fc2a5824f04a20b7c1ab881305060d74214881906b61a421abc369017e0b14019884b07aa0a0c1c983a104d6260c17e81530ab626dc50480bd01920cb423e83b103b206a4080426791420b34296852f11fe137c12789f31085088e0a783ff0272289413341398582272c09c822284cf246c4084175808a03a43a8404180821d5a09cc5170a3a147c2708719117e1c6c0f480f911a1010609c885f05660b34296852f11fe137c127825106d205d440a80f9010601020bac85b010605d209cc3ff0272154a0bac04108721ee209cc2c11396283407c8266826701140748075026605d439c88a1059a14b429788ff09be093c4f987de82671f8c0a7891b0f9503a60a6804501d204cc16280330272052c41e82b313ce14c4295854b0a0a0f54141839304d60bd42a184090806054c147855b01660d5a09cca25026704e40998659085e1b660a588328cb3052c3a640e981d201143b089af0a5a14bc47f84df049e09441b4808310fe01043e18439823221ac426442f859a14b447f8223944e093a074c0e9122504e61ff814b0e9a226c41940e9808a01d4074813900be26dc11180bf058a00cc1ea8283074209ac33782fd075e0e9c32d8101030206a433281ef03b104e609982cd0a5a14bc47f84df049e1d044f987fe81d3011451283ff0ffe226c3a0404581d2011444440ed907e250c46b835d085e10e4237890081d3027c0518067005203a41628285119a01341d7866e81d3027c43681330146019c166852d11fe093c14680830cb10116022809f81d21f8c0a7809f0f9503a60a680c182961f5404fc09f050a02fc12288c30271027e48787e3013e1f7c0a787cb05820da41468019026e030448480e901da) (ReplayFast.packedGroup 6 0x112167c84b0fb6107450b835b09521a4c1ae88468577003401780290f26210c15d804f083a0d6c167852b115222c44cd852285b70b6c42342fd85fa27a216dc2db11fa0dba16dc6ef0dda01d4038865d10820e342898843058a0b6c3db436f9082013c2a188430fb609d4033879301460d7428b8285056a0dbc128880d06d20f2409b892e8a87210402787db005e019c05187930a860f24291465d91fa01d42b0c9650f6d150e2a188430fb60d7428b45438496150c3a880b90fb5150e13d87db06ba150c16f81e313fd150e15689ad0f6d02e614186ef0dda02e43db45178a2e14f44204517856209d442382ad0f6e0cd4133852d0d6513e617e804e871b150c3a8437d8fe222aa19bc3dd10fa03ac1fb83f9071a0df41b5848b124e110419b82a68597009c15d8560856b0ad428b84f91152147c29789a313ca0d2c165456382ca24ca246c48d095d044e089817689270b1c46243a989261a72048c09101890b6e156835d066a21344d6801300f20bb44bf426f81061a1206fc0a3103d02e6017811f06ba028c19a80b5055a037c4be89ad068602e402282ed0936012c2208007073a0b6a0bdc10d02f6234a0f8c1f111d908ce06d8232836700bc140801b0922012418383a904dd04d609a81b2823f0cdc08f4353857a0d4a2a9c2a5133d0a16142804e84cb01b413242858fda0a1443387c312ca21fa142c7ed10fe0d74142876104f6154c03f87110e1a25743e1428588321e7c32e852b11521984424814b1046158c438828510fd158e458855102a6246444242858cba14b433088490296208c00c80eb11fe158c1288369020e040c0f8824f05be1fb40db80a3050a0d7422b832c8cc3158c20c807e8cbb10643cf89cd0ac7197442485630fd919763f6827510e205e401780a30792273a32dc2b50042233c4f4456384f6251c3b04561883610540a9839311f5154e424804f00821e7c2a4c2b504f60b34010852b0a5e22a426f89dd02f600fa2a1c04f0a7328a42a440ff81d603fa299c7a3140e0a4c44f43f3805e22ba15cc37505710f8e13e896c853f137c27c8973138d018e163806282e3143c001840281530a7c1f9406390c60f8c0b8800d001e0a9c03180a91229149e075836a8a4722244e7451b8a36219a28ec18303ee21da28dc14f029a203a06fc0a306ba19ac218800511ea037c02582151245144e020807085d30ba44dd44ff805e23341d4804889e3013403f41b1836213fc09043d99082052c40d438f899619e216dc3d906cd04960b8856a81270e3c00e810280ef006408181f1024a253403b407b85b6024c03d44e58a461c621f3c39707a2030437c801d02620f9a26ec033058a233226ac2b50ac11196098838302010f36141839f079910e613d89e709d221e220cc04d0081100e155838104fe09621e8c3eb0e1906b60bb83d0835706b40d5899287df0aac1c083f2828307440e781ad035605040a383e302ed0fb613a807e87d706b40d589c087cf06b40d48998874309ec03f43978daa06bc35a438784f61aaa1b6c16b058e0f5c2118418835f0cd40d74359855a1c0c24e83f485730dfc15c41d38392074c11b435784f60ada08fc2fb023d06ce0d9838702010b761bf89d682df09d415b411f80f205ba012c11f009a1cfc1ab82dd023e013413b802512d2200a1abc2dd023e259c3fa411f86ae0b7408f8275009a00944b48740823f09d408f435785ba259c3f242e58712278216ec04f05ba09d402680250fda109c3f5899706d20b0216ec7cd0fca053c25887ec845b0f744c841c185560a244af40cb88ba06ea026c22d009901a621e849e809b01a4065804d005209940dfc14f1035032e4a380ca832b058c0b3415186ba1a6a09ec8ff04a20544127404d928e013415b80cb932a1fb2026c16300d209cc09e804d00520174065819482df0b9416e40ff8dd603fa0b0c161142505461b482df07dd01fe0b787eb02de06fc0a8807f009e04f4213828d04da265c1b4825109f214bc36589e306b225f20dfc77f02df251c0a8c04f00fe06fc0a887eb02de1cea0a8c07f038205443af42c990fa0e844c0415180a60ad415b817902a227320e0c07f03820ab421389710d461a9c36441c180fe05be15682b5084e014c15b817912e20da40a8825113c605bc1ac84650d3e25f20dfc04f0f3a1cb415882ad084e25c41b482510f8e13e429782c882a314b4297835711fe137c0df81c104a2271c07c815086af0e5c296407f86ae251c03f8357856e1fb203fc36d00fe0adc43f407f809e0adc3b082b5056e1f0c385870f066a0d740b7807f049d05be010823f0a3a23fc270835702de271c07a807d09a901fe010823f05be020c03f833f02de240c14c84dd02a60004073814286db0adc3cf436b92a61a7217ec35b08390b461688250857f109c4bc42b7809e04e401280c11436105c1b4825109f214bc4f387ee84db11cc23783cc845b04bc45a8069082e0ed42a141e389f214bc4e64025804a013a0bac1630ab5029e0a78736804b009409c80c102c6029c48d87ee814f04c406083e9047e029c4f3832f0a5a23fc12782df0fd6128c14c83e708060d1209cc14f01821f3208fc02304da279a012c025009d015e10d81fb046d009601280c100de015c08f814f018205e439b8131033206544e6852d11fe09441b4836d07da040447486610ce2)) (q (ReplayFast.packedGroup 6 0x2434f851d10ee07bc492851a8c53162c24288dc8b8b0a8c00a85c38312050a2ccc5990b8618ec25b86388b8712f426186568b33194c32a84b90c6d05260f781488b1b15d4040856c8ab3075c11a453b8bc202042cd440d88b60bca04bc2430ab2025c08c83d9002a00244b742258cb6089420784b4822f0924122840d022d14de07b80f90bbd0fae1f58657098218e21f5c4c7097618ea1e1ca1706d50b463428653099218e20f8c009001e23620dec01500120e0c082409787d2107434f82d1037a07c42378453012e0c541e88927090a0f0c1f585be8787090c14d83bf07620a5c32e8868812f025c1e185bb077e187a04bc1b907061a4c04b43c388de1a8422982430a6e0efc1e183b10df2249c24286510c1e191426082610c6a0c2c31445378b6a0fac2df8321010a16321f5c4c10b8626d42e441f185a21a7c50a83eb037a0b4434f83e9083a092412182450a6e108408b853b0b8a191c32a83c10982184431b86a104c218ac18683010b3a188404285e303e204dc15a453b83ce12fc321864b088e0d844ec453785460a541fb43eb837a0b4420e83f10b320dfc1518249002a091c1b8c8d5028d06f6168869f0d2210741518295048e16dc34981bd08e226d424283f707d60be20dec5ff07d2180c2fe84bd07e20f041d785f70bf217c42fd844706c20dc429d85370a82155c2238479037a07b4500859104c20c342fa42d185a219da351c6550976194a350c243048a218233bc69f0d2210742db86770b86108450b469f8546287a34ec41d0c0217fc25b81c30c051a462ac82a3002a1a440fb814885a30a8c14a83f9076e0b42349c2a3052a0efc1dc83f68d23156433c855903de090c47783d88d0b131426386368d03167426285908cf30a8c00a814990ee052411a4065801e0a6c03080cf00c9052610a81488cef171c25d85c88ce3036c2c2466f88e2121449345cb8c22184c25b861486d70dac2e5466b8cd6171a332c6650c9119ae2db84c50b89199632384c50bf5198e2f88611098a184a330c6510c9a12fc2fe4559884e107415182430536156423889c90e3a197625486508cb7193c32684c50bf9174e2e986348ab3109c15182950ab20fe22e9c64f098619322acc17907ce15622ccc651097e19322acc5590ac30a8c00a81468ab3109c14a824709160be44b8454f8ca212ec327418383ee060a2a1c0150012003c00989ec822b04541d244f7810e17ca273c98f0be5135e0428598886b0aa417589ea80d310d4034432588de0c92005c163001511462428940882307bc1d1c18910ed0dae2ea84c50ba5060e10b818304750cbe264841c85fb09843b641b1807606c2178c0870106163a0d8c45101f606c2171c0d511710b860f78234852f0f5c210841484df11d426b40e582ce124a06fc2970e6a013c13789470f6100ae051828d06ba037c0728219005509be3e087b104de23f43dd426f808a028c146835d04de1ef401783c902961ed2137c2af04ea0f5416f826f14460cb214bc0a5009d09a623a847304d106de0608284814b1f043d880a5050a0bc43dd8357029a1eda052c0a5143a1eea052c297008a09ec3d8835d0d7a1b0415881b707aa28a404187bd09ee02943bc42978f62107413d823f0d7a1b0435d86bf05fa0cbc14b842105620d6c3e283d50e2626a417082e302960f4a17ec27b055a0d74133852d036d0a5e1ae897d052d0bc635e86c112c60cc4199895b13c105b615483310666256c12a82f1053a0a94449839d06ce0034466416786620a7415c40ef81de05b40b342e7822210042b4429f821a05fc08e400b80d6213405b800b00b907d60178287009506de15882fc820f120415d409d829a0a1403bc14b00ee0e0c3e64077829601dc3f5409388ba06da03bc2ad00ee0f741fd849d0fca1f3400e80eb01260b9c0834077855a0f741f583fb07ee126c24e87cd0d9a249c25180eb10fa0dac0ff8335118e027439d801900ee041a04ec4110fde013c13d89e70a5622a443c877f058a28a43f3402184f6008414f84e713b900de01b83a31199026e50d8808812f07d422b86ff03710126046809a808f025c4ea402d891a23ac1fc402b808e00b4015854e808f011c024812d0139143e1e8850f0a850f9e2a18559035e0f9c1e8814f0dc915662a183e707a2053c35b45438d7206bc37841418a860fac0a084288a870f441f3814f0dbd143e060839687c3162c0d5c4bf0b0d05060d5814084b3089c04a88a5087a0bfa001c50f000609fc45e829907c2095c12c82d912b5148e2ac84788a2f091c121829506860bca24ac495124d0e36213839086df085c0c4823a85b707ac23c407580ea106403942d1852a0a8c1fd42cf81b208ea15dc20f03f907ce14d81f2805300a402e417b83d605ea15ac04f0eb209e4430424f81b208e205dc29505420cfa05cc14d10cd017e0a68284808b011442087db0ac2211a022c847008a1f6c16d838d1086017c0228751009e09ec3db841d06b6269c32d82d1023202cc1b480f9086221ac4064045808a1f6c16d806381462302022c137051a0aec3ed82db008a006c47b4045808a018c421405f8f26017c05b87b680c71f6c42380b90a45011642082db1416013c13a80450f260ad43318087049d0116420884700820ab402282db00c5011602782db05761f6c42082750dda0b3c02e80bd0176) (ReplayFast.packedGroup 6 0x18cc08885d082ff0a8400980d301b60364055856f0b1615b40bf88a30aed05fe10d85850346120410782bb0a1a022c50889b1081e160c088857282470854170411d81ee025c2ff8655043604740f78235012e17fc20e812303ba174a08ec0970bfe047409185e3012e17fc20e85d301b205fa08ec5e302fe025c2ff80f70caa086c49840f7812e107425380f70b320cfc08e84b70bfe075c0eec0db0b0d075e20e84b7024608e20bfc0810b39048e0c98586823b107407b84a70b32048c311811d063e068208ec1230c46025c300811d03de107407b84a7067e05042cc802b0b960934320845f02fe070c06c82368387188c0d0c0830b3d048e07b80970c021074253833f0246064c2c44123894e107407b833f0282025c300811d08c205fc2cc81ef024608ea0bfc2a30542075c10a84948247036c2c4411d81ee194c04b8601083a129c19f85990bca078408e81f7031e0ebc32483b70c8222cc2aa854105ce175410b82cf0d5904762e3811d0c4603dc2f2841d094e0cfc2cc81230626171c320865303c20f2c45981170aba1754279817a8247047431180f70ca6179422581e103421074253833f0b320e9c1da86490b96043c2348317060211e42cf862d0aaa0234130854109b212ac1cc411d810e179207bca23083a03dc08e83150c3e166c2f0411d8c9e12e431a40f7877a0ecc07b86410056184c126862302460c1431c83490c5903de1d9841d097203dc3188a2306420ecc2ef831509ad03de1de841d097211a4004800f048a03dc08e81230c320c6c1828597077e189c1d585bf00960234319803b03d209840878a030d52151c25685068247288c19083150bb6048c07d817e82470c5418586170766048c0bfc3bf0b75048e2ca80150012003c122811900760414025874704c20eac30e411d8c120c5430240f781ee07ec015824d07560efc30685b91446176407d81dd021e107425c802b049a182409184f5010a04742c98179049d048e2a382e70746173207bc4a7012e00ac20e83eb062a17f42f983b3063a17e4066c24d0be1025e015841d0452025c25384bb07d613dc2a7831d062a0ecc3098623049a190204bc0970cae10740f282290ca6079c07b8641088e03342818122819b025c32b841d03ca0b44114865303ce03dc32080cd0cc60c24316844708ce070c11085b10bde082c0d1808f0a02107432d8455078219aa066c653005610741268623116615542af85410246070c2d882210bde0334180862c819b119c04780cd1409048e32d83ff081e102c1b58665022215a207bc0f7083a08a40f28097044a195a07bc41d0452079404b86570cb6194c103843f0cd61154331802b06d605fc0f382450856048c14f827b04ee03cc07b842710a110ae0f384ed09ea14242af84790492091c2158443114e23542f744558cb6043c0868665022e0daa21fc41d076e196a103c1e5083a08a41da865a83cb025c21f80970056107432081e50d220c74309824d062a188a0f2c0970cae0eac32486410056092412383bf077a171c309824d0c46115446a85ef021e11ac10381a30636167c0f2803b060a18b404684eb00910f0e22a894e874b1854321824d0c49042e2d6824d0b4d0336085841d049209141d2866502220f0a048c227019a0242262c24d0c6110de31e824d0c3d025e04b8a230cee107204bc41d098e10dc04b82f1064217740438618886f131411482d10bc602040438681062e1882178c2f10bb602042ca4097862a145a015c41d005610dc3228685012e0fac2d783150bcd16be20e80970b5e1a1425d85e50d561ab6040859e8d5710dc20e8645012e00ac19083ea8b5f10dc342802b0bae02040438591063617ca1f5c3eb0c06180425c85f6815f16bc2fe4097886e114c04b82a10026127c24580ae8c8b191421b84530cde1a8e0e788aa8d43021c3114645886e1914150829506860c541a2469381021792348c64f098e18d2342ca23086d19c622e866e8c5718ac49d443780561a1420e84370c0217fc25b86710c051a1620e84370cef13dc338c0df0c9b0a84009864c89ef1a8c26284bf0cad10de21b84f700260a8404b8907015f02bc06f465d81ae15e231bc471090a050449344f78056090c12386370bae13dc043840d0be513de20e802b0ce2197430184bd0bee0cec27b4671828217f232ec48508e2249c22d84f68c6f10741248243048e132425f863708b60bcc19d862b0c6a11c424281410445193646d80ae8c6f0a8412180130bce22b405587ba8bcf189404385e6886f00ac20e85ff0c6e10dc19d86210c9a107401585ff0c6e0cec31088750c8f020c2ce46378c5618dc23884850c8e0504493845b08ba1884326c0870bc5191e264864c8c5718ac31d84bf0c6d18ae26484c10ca916be32884c10c69166e04283210b35135e26b861a81ef092412180f701f21794320845f0721146e22a82f2887f0ecc3274437812e08f2015c51b0c5619c4015433f8c9a194425b864e814b12f4326402b8c56146c04b82a1052a191c11e833f08b6127c242802b019e18d4328834d0b5d00ae00982a10c8e025c14a823d067e116c24f848b015e090c21f84370c560024015804f014a1d62323c2a1052a0d0c322c24310c9145e15084550a2d18ae15180150286146c11c81870b09170e09888ee82130054084451b854600542e180970486)))) (q (q (ReplayFast.packedGroup 6 0x4c0c982a3002a0522086c2a3002a26d40a14087828203ec04b89b50cde033408288ad08ba042c04584e703ce082c04385db0c36173c0be851103b5021e07d824d010e071a082c4590cdd03ee307814101f6043408281170242025a08bc10d01f617c4304832f0c2104162f886090c2a130420e40fb821a004c08b817b01f6086c171860f028219bc22d8453065903ee0bd8117021a182430a860f083a12f430883bf03f60ecc1d588e90c1616e400a80090bb2041407d860d0c2a21dc2e681f3080220920bdc17b0025062e0c3814282f7061c34f410d821a183a08bc0810c2504360c885b9021a18440f580810c2606bc305844708f2157427986110b72182c0bd85cd022e0f2a086c5b900260504124824708de0c8418580810b26181c30981e9011a11b4229866f0882185423f848b0bd6068c10881ab0be207140c585cd021a142c45341c5830201120d5c1ab002506460c883bf0c21064600981910102184c0d7860b038a02442f841c5888e0204309841d0282079c25f84790c2a155c33784fd08ba076c2ec41af8026050422c841d0cde185425f85f10357064c048c0db0471022e0d586208027161400981c5012215f42c281410116116c33781af07c210720e2c31503b906ae308824d0c7d024616f802b038a004c0eb8321035602420ebc1c50026075c18581df03560b7c0d7802b083a16041d2824d097e18420efc08b048e091424284b2835706bc20e81ab0b0a18a404541d7838a0b7c2c2801303ba0ca20e2c013063a0c7c0e241c788b211742ef41c5810e191c0d7841d097e020c2c281410116163c33885a0836309843b541a983521174220418f890a2632009c01308390626124824307e20e42009c013031e15e40c4857e831f022c229818f0afd06be0098578831f004c2bc808b0982161431b858a831313242c340d98bea0d243014085835e1722009c08b010a15f422d80d900120054007801302120cec4f68189038e19e20c4c08b010a15f422d80d9083a08d40e281fb0cde161c25e858a8213090c12382f281b305e4045802b0a1e036422d866f0b1604242c2818f0116036420e8009002a12f42c3831b07fa28642c64109821215fa052c0a50c690486229866e821302142be808b020f090c123833b08190366042857c819b116c33740858362022c04280cd0b0a0ffc045848508e209241238141081611042c1845908a611742c085870aea14fc2a28882810b162c2c282df03ae15fc01581b10116092412181dd0b0e07ac042845907e20e441da83a701e615ec2c18107021e15542ae854109e6048413b803b073215b420081f901b20dbc2b9408585be075c2bf802b0b020244042857302120b9c1d68582821302142b982df03ba161c0d885810a8e13d40bd40858312085c20881090aea02142b641dd80560ecc18e809083af00ac20e84bd0b0e16141d983bd012106c616f85710b0a0edc01583c1012106be0d7834d0b4506be1a480950b7905fe1248245022902561238245012a0bfa0aec21d10f9025e04b80810c0103de04080f70cad04260fc82ce820f112416d40fd85560f6a01bc2c3006d033610d87008103125c04040c38532154a059c26d06c502c60d7895c81171624040c081011603dc328864d0f6102060588081011608e2058c5c5010102ae29b85c101fa16d2048c5810af609342be4089898a1862040c0970112175c04085fd07660eac0eb85f90bf616440ef8091077e16dc08781b08123025c040809105420a542f88319067a0422048c081012e02242eb8097062a17cc19080850b21020604b80890bae10742ff84c30bee02042fa830d06020242040c41d012e03dc30180890bae113432d85ff03c2236c2f4848101021a74207836b041a148c0fe40818102025c2ff841d0112175c226865b03c2130c2fb80ab0cc600ac2d283170be609342fc83a70cca098416a853508f1020604b80890b2202042eb40ab863e0c4c048c591010a17ca044c097048e092407b8603019a23542f481a3011602ac2ff8445083a130c2fb84710352249c23f864d08ce196c01580b10b4a1a74113809101860ffc207840b018a1644028836b0cca02240f6820d0222141c0ae856702f212641f480408163091c12480f7012e180c06688d5016602c2066c097015617fc20e84c30bee00ac230845f0be617e41268663063e041a055c0970bfa00ac1d983bd078603342fc408b81ee025c1508295048a022c055860302fe17f41d585fb03ae1644070834304b217d41df83bd03e216dc2f8803b05f9033606685f283af0ecc2fc802b063617cc12683230be104262fe83b30bf200ac08485f3049a0ef42f8417f8156025c04583150cba17cc083c0830b2102ae04582a1052a041c18a834500260a8406980ab0f81041e07b8247048a041c0ea821b043218ec2d982ff023b0d2c3174107820e022c0fd82348213090c123851a820f03dc2e28651045e042425a408b883a022c08381d7023a130c07b817f0a85075e0c980db0ba5041e045841d012e196c08384250d39041e05880f7012e236c301408b81ee025c045860311b6107408e84c3012e022c2fb80b101a215e2058c013054202c406f408b883a047426180f705420054004800f002605fc2cc85d313da086c06782e30b5602ac2cb88a30bda068c10781070a1a022c50889b1081e) (q (ReplayFast.packedGroup 6 0x10e1be8296807300e40a78074807711cc1a04039850a0154025804304f20e5c01c803b00fe12c43f2403b87ae109c163836d13920e6c043403980ea012c021803b04f201fc01c806f084e02441c087e48077012c01d87ee80ab2014040804b0086022c13c8039011201bc04681e3012a0f5c213802304f20fd415f80550596136c01f8119033205a44554089884e008c13c816b058e0db44d283930e32148429288ff09c200fc08c8197011202541fa408b80ea012c02182790072022c037808d084e09e40f18091012b0da412887f68123283407c867a811b01fc3c0408b809600ec4034089843622aa03ac0750096259c3e640818962012a03ac0750f9e1b3c368804b00860abc13c89cb0a5614bc45484df116e286c3c0803b0ff101d6025804304f201d4012807e80eb020403a804b008605bc04d4075809605e402183e900e90206025804304f20e5c363835700fe1f5401d84270fae0db41cd80870fa501d615782790e260f540cf84e5141a0d84227852f021e137c1b981e913ed012e03a809d0fc6053c04e804b00861f2c29c82e50fb901d60218075004609e412089cb141a14bc07a84df09a601f401e40758096010c04e87cb0a7225643ee40658e260f542278394809702743f0404380861f44040804b00ca1fca025c0750096109402187d10da60e5c13d814f00fe1ffc1b6839b0ffa021e00483d7058e0ab40728984810b09ec389407580861f44400804b007601d413d87f3096202060a787fe80eb053c03f87ff09621fca032c38113c21ff2021c04b00861fcc13d82b70ffe04c42328383084e01fc15f803b100205ac4d2819704362322025c09d0fbd010e17287fc807700943f3402b834a069c2674015866a28b2009c4fb02b5003e23a8324801300ac00480970102003c00480130ca60c6400480b28027003c23b8009002a237c2f28013083a031c2cc401388ee004c00ac00f062a0c4c03a401380120482007c00f0012004c151801503160204311821b00260b8c0d0400f81ee0026007803b0012010c20e81850c55003e00783bd0076012c1cb80868097002402180a5083900ee01d8009009602ea02bc1cd0ab1012e0048043001e004c18c83030096033c082404b8012010c048403b8012010c0078013083a00ec06a83230c5500ee20e80090086003c02b803b014a0c3c082403b801e00ec00480430096015c0708013032601c4032841102120bc202bc41d0026033c05783bd0c55012e00980090086107422980a50c56064c22d8247048a041c19340098096003c00488e90086005420e831d0cc2032c1da83c10205012e007831f06260bc2021c00f00ae004c021804b0a26004c15180150291015e2388485022e012c4778057021a0a8c1248015048a11440bd83c680af092412181328097003c02583c105460a541dd83f680970a8c1248015048e012c1bf83708097012c2388485022e02aa025c471090a045c0de83e905460a54124829b07a224fc41040498a6214a4266403b851a003e0668075001e0c8403a831514460bc2007c07508a611bc06d89270916091407d800f085e015c009803b015e03540678105060a23a4178403b81f60914217805700ea004c1df83b3075600ec0678105060a042c1d2834d011100ee01d80e10622041201dc0130192025402585970c4e17b431985bf0c7600ec0f4846d011a01240d18211021e13aa025c24506b6021406c84c10b4218bc325803b0361003e03a8009001e047402583bf0772027c0458074813f01d4004800f023a012c1df82a305360ec420a801300ae01b4033845308de036c493848b002a091c096841d015e209c04f411d8146015a06dc05700ea03ec00982450a1e06a403380a302f205040e881cf05460024007829b00960ec420a81ac819b01d4059845300ae11bc07d8245090a19bc08b81a90146050429d40b3812e0a8402b8013052a036c1a180d500ea090c12380810166115c1798081038502ce03a85e50a2e1a82045c31502f9015e1cb807500ae021e23784530492091c220848b0ac1015e03a80f700ae025a03ac0870026107403a8661014a036c045818d0471022e04380750116107405280130cc2036c151829b048a08e40c387e903a602ca03ac08b010e03dc1f8823d019a0d74045808701ee0fc408e80750025047604380f7019a022c22c8189076e03ec12285c3023a0d74027827504f61cf208ec009001e241402540cd810e1074009862b0326021c20e862b0026047411c80d50655022e04380cd01160242066c08700260a8c14d817f01b606ac1e780cd0306106a0bfc087002605fc06a8185802610744fa80a482ff0cac043811d883a0474052c0a50ca104760098247048a064c083c2ff0396075411a40918c561072045c08b020e0242082c1050c7604742d94105820a16ac1a485a8820b0d341a786268123021c07b408b81f605f404383a50116004c08284e70326107425e80910111041625f841c819b0f3c0bf83c4810f06440828087019a0f3c0098097030a086c0c6823283530e1c1044191810e03340904185812e07dc1e7417d886e03ea08bc249048e06a2066c105010e03ec35180cd086d041608b86a3020905ee2098142829306140a141218ba6107208bc081010e193a063c08111ce031c2e34087810e0204009819304360b8c086859f0d26) (ReplayFast.packedGroup 6 0xdfc068849b088201e43dd4037928e013c43283a10ebd009e01b801113f621f4252821d022605dc0e4802710fa122c4718093020100de0138131059227ea010c293015100460208021006e00441c1887d094a0266091851d0201012e152804a80630b140184043855a24fa009c27f02d90046010891f00420e0c00882ad12ed00460098043004200dc04c80710842004204cc021070610844fd897712f20ab40c7829707621222008c899002201f2048c43308761282004c00905fd010e048842105860f5c1cf8042812310844fd8020810f199c265838f09921a0a03fc87b1342076203ec6690cfa12fc33f40419312008201bca1b004100c601984dd061209c2010c04f0062004c1f483d10042010401b8747010e01f450e882880fb0e840244041808200dc00980310eb500ae19983310055010601083e907a200dc043801300820e8401f404181fa218201bc02105860f5c210839f052e1fc4052402b86f610d2010c03100421d2c0108013106200ac3c7856b02e2054c41584d504f6107a015c021002604944184021806200ac01086af05860fa41e883d708420e7c3f8804104e600dc4e281d908fa0f3409d807c808305c43b3804100fb052c3aa4041910e01fa010c02b07d20f440208021012201f40b8814b109d01f6161827304d2108c03e4091804202841ad8171112100862b58153004101060158041024a0262020c02b012201040a587968143278c29588a912f6135204cc1710f49024644383a080fb02442b5400f8556003c19c807c812f0bd41a84041824a00aa01ac99d006a0102048c39f0a9a05a44e2804190f604ac23e83cc8057004c048802b008102460a5803100260244429801307421db2048c01310a6004c258888a806326f4018809100261fea048c039006326f4018408b807e1e2a03ac03f104100c60098031009300fc40e40418296214a018c06d006100fe0a58044807b080417c402b884614542b1402588b6028424582d68047288c4ba40138002013a008c8db10f9003e1c580968003004400783890026008c13c800f002200741578241141a0b3408c852d0a5e040c26f80e70001004e009800f12ce0042009c0d901221d8400782ef00230abc009827900560044012800f01b2032428c87988023004c13c82af002200ae166802304f2003c07982af048214ac29788a90a3e00ac26f808b116d009e1c189968023009c142801304f20abc166852f09be004c13c8023007a026401f8119004a0354007825f01be00e43cc884d016e01ac002801101ba08c41b2402787a20114009802504f2035400780b9055a1e6437e83830aca0f74434841d07f628344f3849706b612a40c08048804b14e4009c01301221d62009c02500a20fb40138275002601d4022401384ea003c07982af033e0f54160852b089e22a428f88b113460d1c1098111072a15a40a68012804b09d4048800f01b6010415b83ed015e146401240418166010206dc0db04ea014c048800f01e60abc20e86a50ec6279c25283d5058214c40a9844f0a960d6c45d84a907a60a3c17b88f881b7024400789890e590356432853901a902ce0a680b281ab02443af404180821cba048c09104be0352048c09101b3053402240d5928e00e2048c0910509033e4b6831304b902be50d800e8123247c007403182ca2522007c25f007200c4007827500fe031c0b78284801f024401880af04be00e40bc83e7001e2082048c0af105602bc018825f007206fc41684270dc605e41f3835d0121031e21380b0815f02bc0638030819b12c414240af815e2192065c4b10ee9031e2588064816301ac0a2819502c60034030805d0e1202dc10140af815e032204ac095132d02be018806509620194018842702f20f9c1ae86fd012325f44cb408d943a1e62032c14f05090006000803c80ab02c406f4031808a052c0188055018e0534057874280630154063825f02960194018803880cb05340324031829a0154046814b07a220ec37380310f1d023602a80c70296023415682c106d225dc412408d829a092c046806584ea0abc0cf852b1152147c458834702aa019202ac2af018e1acc0a5805514521d0a02ac0c70296208402a82af04ea0534125814b011a1acc298852905820da41ff825f0122125c20e878b132e23ac1ad84a9099a00e40c080670cbe0f0433940c7818e0112064c25f0071031e0a583d91042031c04e406380720f44007c28905d627841bb838506ba003c44989208063019c018813f00c501e603c8430818f259406f40bb82961d2a03ec0a104a9000603e800081671cac0208752815f1394506811b04f20abc506810f00c9021e16383d708422724043409585ba026a046c791083220b2045c46b08da098a012c72f004a1dda01cc7e7011a022c4b38095029e022c01c88fd0fa5025604580950073023401c808b015e1d044b380a6815f0234258808a808f053c3e540098012011a055c00905710296004819c813f0024243409b8012231a04bc009054d005e0048016811b027401c808b011a23f43f0409591fa0202048c13d0a5a067a046c09d0e71022e3f2808b007209d4278873a811702740224089813a1f2a043c00908420f5c1568493010e059c219839b13a60d9a040c53d100901d60ac84ee80df06ec0dc81b505da0cb202ac55109d2067a025c3a9028d))) (q (q (ReplayFast.packedGroup 6 0x7c00b839d05ba274c021822308f601bc231402980a60acc00583e907a208fc4f3871307aa14b4298814b0d4e0da4227854b027a1d0c1f2849d09361294220815305a600a2006c75f0017002c0008011001a00ec01e80350a921ea201ec0010a921e9a01dc00d00160004008803b10e600040bc827b00220acc4f380850a5a0da409e8049083a21f425288eb0132001c254805b00b201dc071867280770034011c00110dd003600580110046003401a85490f4100d60bc827b00220acc4f38439010a14b41b4813d093a022c1ee84a302ba049a006c02300160034158809d02960ab413d801106ba0b341ea852d05be04f413389ad054a149c41240238016004401180350a921eba01ac4390f3900a601483d30522101c202848306c210b2014c46908d61022011c0111102003613d800c80430084005873a804301140018005036d003620e802913cd002e02280230042000c1f3803b007a00e412580b100d6058c4b483dd0016050c0a28035001a03c4030829d06ba080c15683fb067a0bb41c6403d858a02fc033403b80060084011803b00720d5c000872506ba015201dc35704f6094c512880905620b34014880a8043008c010800307ce00ec01e84270002092c0138898807b031c21382c5000203b40ba814501de087c141807f08fa27c40e5813b079e0bec01e80c4807720140008253112d008e1d0800280430d5c001400781d621f404d804b03fe1efa001c045000e000c3ac40078006001c01084b100021dba010c9670002053c3a34007819a000c00380210eca029a010c9650e69001e065814f12ce1d2a002c4270009000e011800305160044000888d029e0082001c02307ce001c0018038800f018c0b2835d05d60aa4008842513c20a2401d8377070a095c4498007067a01a424f83df1251018e00080110006225c0a78a1b1061008e011806500c5019e213809480cb1f94129800110c1018e01187e507ce008c434886500c6109c0008027111e1c7c00a87c880c71e64432806500c6206c37e89ab0f7602d415a80eb02c20d741bc811f0186050c041815f088204d40ec40638566279c295852f0df61bdc271405d829e1f4a011c06700ba018c17280010045018e031805d800212c402e889680cf033402e827d02e6053c3e6827d02e625943da405d92ce053c410403582c60654006805c800b001420e4023829e2072001c2c304fa09a4212839f00061fc401a4021943600044144009808a01e4010891f0852019c0108079137a04dc075801901460d7414683c900120ecc0114083840226fc4c5407980f2019c041828700420504051835d04de005406f4083809e00040244079810601e200ac2ad06ba005408f870712fa0bb448540838022276a03ec001029620c2033c067123e01d2033c07900ce000400889bd029a225a03cc4290041019e033891f029620da033c14d11390086033853d00ce008420e406781b20a12016c491005e0a040164041826e07d201bc87909d219b2004c32d06560b6400440318002225a016c02d03660c1c3d1829304d500b6486829300360a0427f825a804b0a1c1f94005804e010403c80310a7a00444758037000a12a433f80d700e21a1c016833b01061a5a002c001004e010403c8031070214f400888eb006e0fa41e880cf00ce0704144840306020c541e280df000a27c4239839d004a01c4069807c80f3004402088eb004e00dc50e80788027004c4f782c505d101e6008835b0d3612a433a80010a7a01c415582ef0382019c4a882c5013d019e41a814b10ad010601383dd07dd00de2588026806328741af402d804e0e04008809103820a241808315078a0f3c4f88114804f009c0274029858a00cc25482b106b614ac01483530a0a054c1c9855b06aa09c2013c027004200e41cb802d023e1ec2016c6cd06b202ac17c849b0e11009e1ad802100220d7c01384a90d3612d411084af06b612a434d8227091e02b43d84027804200443f74021809e0104254802700220d6c03c8021006212d411084af142e075410280bd087a11fc2ad82ff06ba00da014c2c500660d6c15e84a90a6214ac1a9854b0a0a0e4c45d8271051e025a010c02d0082009c0088031096a088424688eb142e00a405e855b004200043b64037806e1a3434586890d3208ac0d1815708da023c2684021857a09ec3898369004224b2018c02d00820d6c254802700ce024c254835b0d3600c4000875a806300c43364067857a09ec03383d4805b004405482ad005a0282054c0270022028425a8a17017a156c052c00111150286020802706b612a434d80010cda00c443040678d361a5418f80830d0d00c61a98393006100a603380288127019c33f40798022009c02084a900f100a625a8a17017a00a203cc04500d619fc5088a17033501060278041004e00440a583e907a20004412871710e60b1419b82ad110101060138011008202c442c4041808201e401f4041804e01040088079102e004415683e70dea000442b82c5066d01e6058802680830044058885c804f009c02740378d3628443474027802200dc013804100f212a41ad809280f300fc4124041806e009c03a4037809e00dc020801106b601e42548093855a00b40a840798742251c00887628083004401b817907ce21a4254835b055a00b41ee89970dfa1a6c33f83f906ea) (ReplayFast.packedGroup 4 0xbc02e8911001604bc00d80fe801700bc1408532800f0534001804d0fc1000e00a8003001a002c0008007001e0b944464003801a002c0018001000e03a2007c007006200360068a1d000e00040058860801b00341778007001601f4001400d800e002c0524007801e002c003800d0ed21d940058003000e003432c400f800e00343ba4007801a001c0098a1d0022002c001817907ba003c3a280eb10fa1294094821d02ee07241c183dd055a0fec24e86fe8027003400983e300161d9a009c00d001602ec0014007801600341e880070ed2004c00e879b07a200340038774802700341e880070e9a003e005814b0005001e00382c5017e08b4015800704fa1374162822d07ba02fc1ce800f0f81001e162800b0026001c3b340138016000c0a58744801b002c001800d00be004c50e82ef003d004e008886909f200da006c00b0006017c006801300160232009c00b00060f440bc80bf058a004c00383d8801b003400b82ef0016000c00fc17900e9005e0058864802b0534010400d80be0082005c02100be002c000875b001a002c39d400d8022002c3b1800d004205e400b807102f20d7400583e907a21cd400a846f08e21ac402b8086802f0084006802904e613744f883e907a2092c05f800d00660b141ee809b000e0cd4199835d00f6)) (q (ReplayFast.packedGroup 3 0x2c044800b0002001c21380270fb10006142800f0012000c20c8001001a05343be400d8006003c0048039083200040a7800d0ef5002600180c10011003e0a680070006003c02680090fb9003e00380010f2a003c3c04001829a014400180010022004c00480730049004e0018011001a0002008c0110006002402340118272001c0df40018002000c00980110002001c430401380121f7a008c0c10071003600c800d0081003e4a380028017000c004806d00150036097801901fe105a005c0030e0a0022003c00311fa008c001800b000e0202005c003005e09940044007800e002c039802d0005002e00180070502) (ReplayFast.packedGroup 0 0x9e0004001891f000e00fc0028000800f)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok15772 : (runProg 6 (evenMask 217) (s15772,get4 s15772 0) p15772).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z884 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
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
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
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
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
  have Z1366 := (m.upC 26 0 [27, 58] (by decide))
  have Z1375 := (m.upC 26 0 [18, 58] (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [27, 24] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
  have Z1382 := (m.upC 26 1 [27, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 30] (by decide))
  have Z1384 := (m.upC 26 1 [24, 18] (by decide))
  have Z1387 := (m.upC 26 1 [30, 18] (by decide))
  have Z1388 := (m.upC 26 1 [30, 10] (by decide))
  have Z1389 := (m.upC 26 1 [30, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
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
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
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
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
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
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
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
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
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
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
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
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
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
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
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
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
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
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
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
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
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
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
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
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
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
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5910 := (m.poolC false [29] [24, 58] 0 1 (by decide))
  have Z5911 := (m.poolC false [29] [24, 58] 1 0 (by decide))
  have Z5985 := (m.poolC false [3, 29] [24] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [58] 0 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [58] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 34] [24] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [58] 0 1 (by decide))
  have Z6125 := (m.poolC false [6, 29] [24] 0 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [24] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6249 := (m.poolC false [12, 29] [24] 0 0 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6251 := (m.poolC false [12, 29] [58] 0 0 (by decide))
  have Z6252 := (m.poolC false [12, 29] [58] 0 1 (by decide))
  have Z6293 := (m.poolC false [15, 17] [24] 0 0 (by decide))
  have Z6295 := (m.poolC false [15, 17] [58] 0 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [58] 0 1 (by decide))
  have Z6305 := (m.poolC false [15, 29] [24] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 29] [24] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 29] [58] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [24] 0 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [58] 0 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 45] [24] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 54] [58] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [58] 0 1 (by decide))
  have Z6357 := (m.poolC false [17, 29] [24] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 29] [58] 0 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 45] [58] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6449 := (m.poolC false [23, 29] [24] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 29] [58] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6493 := (m.poolC false [29, 33] [24] 0 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [58] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6497 := (m.poolC false [29, 34] [24] 0 0 (by decide))
  have Z6501 := (m.poolC false [29, 39] [24] 0 0 (by decide))
  have Z6502 := (m.poolC false [29, 39] [24] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 39] [58] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 39] [58] 0 1 (by decide))
  have Z6509 := (m.poolC false [29, 45] [24] 0 0 (by decide))
  have Z6521 := (m.poolC false [29, 53] [24] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6523 := (m.poolC false [29, 53] [58] 0 0 (by decide))
  have Z6524 := (m.poolC false [29, 53] [58] 0 1 (by decide))
  have Z6525 := (m.poolC false [29, 54] [24] 0 0 (by decide))
  have Z6527 := (m.poolC false [29, 54] [58] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 54] [58] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 63] [24] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 63] [58] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  intro h6 h8 h10 h38 h47 h56 h74 h85 h94 h104 h108 h116 h128 h134
  have u6 := posOk (f:=f) (i:=6) ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mpr h6)
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u134 := negOk (f:=f) (i:=134) (fun eq => h134 ((endpointIff z 5 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u10 (R u6 (R u1 Z40 1) 6) 10)
  have u70 := (R u6 Z247 6)
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u111 := (R u47 Z2382 47)
  have u52 := (R u116 Z2647 116)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u6 (R u1 Z201 1) 6) 37)
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have u14 := (R (R (R (R u6 (R (R Z269 u2 2) u5 5) 6) u8 8) u38 38) u134 134)
  have u22 := (R (R (R (R u6 (R (R Z270 u2 2) u5 5) 6) u8 8) u38 38) u134 134)
  have u78 := (R u14 Z671 14)
  have u13 := (R u14 (R u10 (R u6 Z676 6) 10) 14)
  have u16 := (R u14 (R u10 (R u6 Z682 6) 10) 14)
  have u30 := (R u14 (R u10 (R u6 Z688 6) 10) 14)
  have u46 := (R u14 (R u10 (R u6 Z689 6) 10) 14)
  have u86 := (R u22 Z1095 22)
  have good : Claims4 f s15772 := ⟨⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u5 5),(R Z7459 u16 16),(R (R (R u1 Z18 1) u2 2) u5 5),(R (R (R u1 Z18 1) u2 2) u5 5)⟩,(R u85 Z1493 85),Z2824,Z4548⟩,⟨⟨(R u14 (R u10 Z471 10) 14),(R (R (R Z7721 u30 30) u46 46) u94 94),(R u14 (R u10 Z471 10) 14),(R u14 (R u10 Z471 10) 14)⟩,Z1848,(R u57 Z3112 57),(R Z4901 u8 8)⟩,⟨(R Z931 u86 86),(R u108 Z2250 108),Z3572,(R (R (R Z6501 u30 30) u94 94) u104 104)⟩,⟨(R u22 Z1212 22),(R u116 Z2579 116),(R Z4028 u8 8),(R Z7072 u16 16)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R (R Z7516 u30 30) u46 46) u94 94),(R u1 Z89 1),(R u1 Z89 1)⟩,(R u91 Z1592 91),(R u116 Z2886 116),Z4612⟩,⟨Z608,(R u101 Z1898 101),(R (R Z3207 u94 94) u128 128),(R (R Z5985 u30 30) u94 94)⟩,⟨(R Z1013 u52 52),(R u108 Z2268 108),Z3644,(R Z6570 u104 104)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R u116 Z2630 116),Z4120,(R (R Z7126 u30 30) u94 94)⟩⟩,⟨⟨⟨(R (R Z167 u2 2) u8 8),(R (R Z7633 u30 30) u94 94),(R (R Z167 u2 2) u8 8),(R (R Z167 u2 2) u8 8)⟩,(R u37 (R u1 Z1672 1) 37),(R u121 Z2945 121),Z4688⟩,⟨Z764,(R u37 Z1974 37),Z3274,(R (R (R Z6252 u13 13) u30 30) u94 94)⟩,⟨(R (R u85 (R Z1089 u69 69) 85) u86 86),(R Z2378 u78 78),Z3784,(R Z6790 u16 16)⟩,⟨(R u27 Z1375 27),(R u116 Z2692 116),Z4292,(R (R (R (R Z7347 u13 13) u30 30) u46 46) u94 94)⟩⟩,⟨⟨⟨(R Z349 u69 69),(R (R Z7688 u30 30) u94 94),(R Z349 u69 69),(R Z349 u69 69)⟩,Z1773,(R u121 Z2982 121),(R Z4824 u8 8)⟩,⟨(R Z826 u78 78),(R u10 Z2126 10),Z3359,(R (R Z6359 u30 30) u94 94)⟩,⟨(R u85 Z1176 85),(R u57 Z2490 57),Z3866,(R (R Z6836 u30 30) u94 94)⟩,⟨(R u27 Z1398 27),(R u101 Z2740 101),(R Z4456 u56 56),(R (R Z7428 u16 16) u46 46)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z7486 u16 16),(R u65 Z23 65),(R u65 Z23 65)⟩,(R u27 Z1558 27),(R Z2831 u56 56),Z4564⟩,⟨⟨Z512,(R (R (R Z7732 u30 30) u94 94) u128 128),Z512,Z512⟩,(R u116 (R u108 Z1858 108) 116),(R u121 Z3137 121),(R Z5294 u56 56)⟩,⟨(R Z935 u86 86),(R u108 Z2254 108),Z3589,(R (R (R Z6509 u30 30) u46 46) u94 94)⟩,⟨Z1236,(R u116 Z2583 116),(R Z4044 u8 8),(R (R Z7081 u16 16) u128 128)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z7522,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1606,(R (R Z2909 u104 104) u128 128),(R Z4636 u56 56)⟩,⟨Z660,(R u101 Z1936 101),(R u47 Z3219 47),Z5993⟩,⟨Z1021,(R u108 Z2273 108),Z3663,Z6734⟩,⟨(R u121 (R u91 Z1284 91) 121),(R u116 Z2677 116),Z4224,Z7143⟩⟩,⟨⟨⟨Z190,(R (R Z7640 u30 30) u94 94),Z190,Z190⟩,(R u101 (R u65 Z1704 65) 101),(R u57 Z2949 57),Z4704⟩,⟨Z808,(R (R Z2032 u38 38) u56 56),Z3283,(R (R (R Z6305 u16 16) u30 30) u94 94)⟩,⟨(R u85 (R Z1094 u69 69) 85),(R u47 Z2388 47),Z3818,(R Z6798 u104 104)⟩,⟨(R u91 Z1380 91),(R u116 Z2696 116),Z4312,(R (R Z7361 u13 13) u128 128)⟩⟩,⟨⟨⟨Z385,(R (R Z7695 u30 30) u94 94),Z385,Z385⟩,Z1812,(R u57 (R u27 Z3012 27) 57),(R (R Z4855 u8 8) u56 56)⟩,⟨(R u65 Z859 65),Z2148,Z3390,Z6390⟩,⟨Z1183,Z2541,Z3881,Z6845⟩,⟨(R u27 Z1402 27),Z2753,Z4472,(R (R (R (R Z7436 u16 16) u30 30) u94 94) u104 104)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z7503,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u27 Z1566 27),Z2842,Z4580⟩,⟨⟨(R u91 Z544 91),(R (R Z7758 u46 46) u128 128),(R u91 Z544 91),(R u91 Z544 91)⟩,(R (R u37 (R Z1888 u5 5) 37) u38 38),(R u121 Z3144 121),(R Z5770 u56 56)⟩,⟨(R u27 Z954 27),(R u108 Z2259 108),Z3615,(R (R Z6524 u30 30) u94 94)⟩,⟨Z1246,Z2592,Z4080,Z7092⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z7533 u46 46),(R u65 Z126 65),(R u65 Z126 65)⟩,Z1649,(R u121 Z2931 121),Z4652⟩,⟨(R Z670 u69 69),(R u47 (R u37 Z1960 37) 47),(R Z3259 u128 128),(R Z6028 u128 128)⟩,⟨(R u116 Z1028 116),(R u101 Z2307 101),Z3694,Z6746⟩,⟨(R Z1329 u30 30),(R u116 Z2682 116),Z4248,(R (R (R (R Z7296 u13 13) u16 16) u30 30) u94 94)⟩⟩,⟨⟨⟨Z300,(R Z7652 u104 104),Z300,Z300⟩,(R (R Z1735 u2 2) u38 38),(R u57 Z2955 57),(R Z4720 u56 56)⟩,⟨Z812,(R (R (R Z2037 u8 8) u38 38) u56 56),Z3319,(R Z6311 u16 16)⟩,⟨(R (R u22 (R Z1117 u21 21) 22) u30 30),(R u47 Z2403 47),Z3839,(R (R Z6818 u30 30) u94 94)⟩,⟨(R u91 Z1384 91),(R u37 Z2703 37),Z4396,(R Z7402 u16 16)⟩⟩,⟨⟨⟨(R (R Z402 u70 70) u104 104),(R (R Z7702 u30 30) u94 94),(R (R Z402 u70 70) u104 104),(R (R Z402 u70 70) u104 104)⟩,Z1817,(R u121 (R u91 Z3038 91) 121),(R Z4866 u8 8)⟩,⟨(R u85 (R u65 Z875 65) 85),Z2160,Z3510,(R Z6470 u46 46)⟩,⟨(R u85 Z1190 85),(R Z2562 u52 52),(R Z3988 u8 8),(R Z6855 u128 128)⟩,⟨(R u91 Z1422 91),Z2790,Z4516,(R (R (R (R Z7443 u16 16) u30 30) u94 94) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),(R Z7511 u128 128),(R u65 Z64 65),(R u65 Z64 65)⟩,(R u91 Z1585 91),Z2855,Z4596⟩,⟨⟨Z565,(R (R Z7786 u46 46) u128 128),Z565,Z565⟩,(R u101 Z1892 101),(R (R Z3183 u30 30) u46 46),(R Z5819 u56 56)⟩,⟨Z989,(R u108 Z2263 108),Z3633,(R (R (R Z6530 u30 30) u94 94) u128 128)⟩,⟨(R Z1250 u86 86),(R Z2619 u52 52),Z4100,(R (R Z7118 u30 30) u94 94)⟩⟩,⟨⟨⟨Z141,(R Z7544 u104 104),Z141,Z141⟩,(R (R Z1656 u94 94) u128 128),(R u121 Z2937 121),Z4668⟩,⟨Z753,(R u37 Z1970 37),Z3267,(R Z6246 u13 13)⟩,⟨Z1032,(R u101 Z2322 101),Z3756,(R Z6781 u16 16)⟩,⟨(R Z1357 u74 74),(R u116 Z2688 116),Z4276,(R Z7340 u13 13)⟩⟩,⟨⟨⟨Z336,(R Z7665 u104 104),Z336,Z336⟩,Z1761,(R u121 Z2977 121),(R Z4741 u8 8)⟩,⟨Z822,(R u121 Z2093 121),Z3341,Z6354⟩,⟨Z1158,Z2435,Z3860,(R (R Z6829 u30 30) u94 94)⟩,⟨(R u91 Z1393 91),(R u101 Z2732 101),Z4432,(R (R Z7410 u16 16) u128 128)⟩⟩,⟨⟨⟨(R u65 Z450 65),(R (R (R Z7709 u30 30) u94 94) u104 104),(R u65 Z450 65),(R u65 Z450 65)⟩,Z1825,(R (R Z3076 u44 44) u52 52),(R Z4888 u8 8)⟩,⟨(R u22 Z896 22),(R Z2194 u44 44),Z3539,(R (R Z6494 u30 30) u94 94)⟩,⟨Z1201,(R u116 Z2571 116),(R Z4008 u8 8),(R (R (R Z7057 u13 13) u30 30) u94 94)⟩,⟨(R u91 Z1426 91),(R Z2803 u86 86),Z4532,(R Z7451 u16 16)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R (R Z7465 u16 16) u104 104),(R u65 Z19 65),(R u65 Z19 65)⟩,(R Z1496 u94 94),(R Z2827 u56 56),Z4552⟩,⟨⟨(R u14 (R u10 Z472 10) 14),(R (R (R (R Z7722 u30 30) u46 46) u94 94) u128 128),(R u14 (R u10 Z472 10) 14),(R u14 (R u10 Z472 10) 14)⟩,(R u116 (R u108 Z1852 108) 116),(R u57 Z3117 57),(R Z4902 u8 8)⟩,⟨(R Z932 u86 86),(R u108 Z2251 108),Z3574,(R (R (R Z6502 u30 30) u94 94) u104 104)⟩,⟨Z1232,(R u116 Z2580 116),(R Z4032 u8 8),(R Z7073 u16 16)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z7519 u30 30) u94 94),(R u1 Z92 1),(R u1 Z92 1)⟩,(R u91 Z1596 91),Z2889,Z4616⟩,⟨(R u108 Z609 108),(R u101 Z1899 101),(R (R Z3208 u94 94) u128 128),(R (R Z5986 u30 30) u94 94)⟩,⟨(R Z1014 u52 52),(R u108 Z2269 108),Z3645,(R Z6580 u46 46)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z2639,Z4192,(R (R (R Z7127 u30 30) u94 94) u128 128)⟩⟩,⟨⟨⟨Z186,(R (R Z7634 u30 30) u94 94),Z186,Z186⟩,(R u101 (R u65 Z1692 65) 101),Z2946,Z4692⟩,⟨(R Z772 u111 111),(R u101 Z1996 101),Z3276,(R Z6293 u16 16)⟩,⟨(R (R u85 (R Z1091 u69 69) 85) u86 86),(R Z2379 u78 78),Z3786,(R (R Z6795 u30 30) u94 94)⟩,⟨(R u27 Z1377 27),(R u116 Z2693 116),(R Z4300 u56 56),(R (R (R Z7350 u13 13) u30 30) u94 94)⟩⟩,⟨⟨⟨(R Z350 u69 69),(R (R (R Z7689 u30 30) u94 94) u104 104),(R Z350 u69 69),(R Z350 u69 69)⟩,Z1786,Z2998,(R Z4828 u8 8)⟩,⟨(R Z827 u78 78),(R u10 Z2137 10),Z3382,Z6364⟩,⟨(R u85 Z1177 85),(R u121 Z2516 121),Z3868,(R (R Z6837 u30 30) u94 94)⟩,⟨(R u27 Z1399 27),(R u101 (R u85 Z2742 85) 101),Z4460,(R Z7431 u16 16)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z7487 u16 16) u128 128),(R u65 Z25 65),(R u65 Z25 65)⟩,(R u27 Z1559 27),Z2837,Z4568⟩,⟨⟨(R u27 Z518 27),(R Z7735 u46 46),(R u27 Z518 27),(R u27 Z518 27)⟩,(R u116 Z1860 116),(R u121 Z3138 121),(R Z5568 u56 56)⟩,⟨Z936,(R u108 Z2255 108),Z3591,(R (R Z6521 u30 30) u94 94)⟩,⟨Z1237,Z2584,(R Z4048 u8 8),(R (R Z7084 u30 30) u94 94)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z7525 u46 46),(R u65 Z116 65),(R u65 Z116 65)⟩,Z1624,(R u57 Z2915 57),Z4640⟩,⟨(R (R Z666 u69 69) u78 78),(R u101 Z1937 101),Z3220,Z5994⟩,⟨(R u116 Z1022 116),(R u108 Z2274 108),Z3689,Z6736⟩,⟨(R u121 (R u91 Z1293 91) 121),(R u116 Z2678 116),Z4228,(R Z7150 u104 104)⟩⟩,⟨⟨⟨Z191,(R (R Z7641 u30 30) u94 94),Z191,Z191⟩,Z1712,(R u57 Z2950 57),Z4708⟩,⟨Z809,(R (R Z2033 u8 8) u38 38),(R Z3285 u56 56),(R (R (R Z6306 u16 16) u30 30) u94 94)⟩,⟨(R u22 (R u6 Z1107 6) 22),(R u47 Z2389 47),Z3824,(R Z6800 u46 46)⟩,⟨(R u91 Z1381 91),(R u116 Z2697 116),Z4380,(R Z7399 u16 16)⟩⟩,⟨⟨⟨Z387,(R (R (R Z7696 u30 30) u94 94) u128 128),Z387,Z387⟩,Z1813,(R u57 (R u27 Z3014 27) 57),(R Z4856 u8 8)⟩,⟨(R u85 (R u65 Z862 65) 85),(R u108 Z2154 108),Z3432,(R (R Z6449 u30 30) u94 94)⟩,⟨Z1184,Z2547,Z3891,(R Z6848 u104 104)⟩,⟨(R u27 Z1403 27),(R u22 Z2760 22),Z4476,(R (R (R (R Z7438 u16 16) u30 30) u46 46) u94 94)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z7506 u46 46),(R u65 Z32 65),(R u65 Z32 65)⟩,(R u27 Z1570 27),Z2850,Z4584⟩,⟨⟨(R u91 Z554 91),(R Z7774 u104 104),(R u91 Z554 91),(R u91 Z554 91)⟩,(R u101 Z1889 101),(R u121 Z3150 121),Z5773⟩,⟨(R u91 Z967 91),(R u108 Z2260 108),Z3616,(R (R Z6525 u30 30) u94 94)⟩,⟨Z1247,Z2594,Z4084,(R (R Z7107 u30 30) u94 94)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z7536,(R u65 Z127 65),(R u65 Z127 65)⟩,(R Z1653 u94 94),(R u121 Z2932 121),Z4656⟩,⟨Z724,(R u37 Z1961 37),(R (R Z3260 u111 111) u128 128),(R (R Z6125 u30 30) u94 94)⟩,⟨Z1029,(R u101 Z2310 101),Z3696,(R Z6747 u128 128)⟩,⟨Z1348,(R u116 Z2684 116),Z4252,(R Z7308 u13 13)⟩⟩,⟨⟨⟨(R (R Z322 u5 5) u8 8),(R Z7654 u46 46),(R (R Z322 u5 5) u8 8),(R (R Z322 u5 5) u8 8)⟩,(R (R Z1737 u2 2) u38 38),(R u121 Z2973 121),Z4724⟩,⟨Z813,Z2064,Z3321,(R Z6316 u16 16)⟩,⟨Z1148,(R u47 Z2406 47),Z3854,Z6819⟩,⟨(R u91 Z1387 91),(R u37 Z2712 37),Z4412,(R (R Z7405 u16 16) u46 46)⟩⟩,⟨⟨⟨(R (R Z403 u70 70) u104 104),(R (R Z7703 u30 30) u94 94),(R (R Z403 u70 70) u104 104),(R (R Z403 u70 70) u104 104)⟩,Z1818,(R u121 (R u91 Z3040 91) 121),(R Z4867 u8 8)⟩,⟨Z883,(R Z2168 u74 74),Z3512,Z6482⟩,⟨Z1193,(R Z2563 u52 52),(R Z3996 u8 8),(R (R Z6862 u104 104) u128 128)⟩,⟨(R u91 Z1423 91),Z2800,Z4520,(R Z7444 u16 16)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),(R (R Z7512 u30 30) u94 94),(R u65 Z65 65),(R u65 Z65 65)⟩,(R u91 Z1586 91),Z2856,Z4600⟩,⟨⟨(R (R Z590 u16 16) u44 44),Z7794,(R (R Z590 u16 16) u44 44),(R (R Z590 u16 16) u44 44)⟩,(R u101 Z1894 101),Z3192,(R Z5849 u56 56)⟩,⟨Z1001,(R u108 Z2265 108),Z3635,(R (R (R Z6532 u30 30) u94 94) u128 128)⟩,⟨(R Z1251 u86 86),(R u116 Z2621 116),(R Z4108 u56 56),(R (R (R Z7120 u30 30) u94 94) u104 104)⟩⟩,⟨⟨⟨Z161,(R Z7555 u46 46),Z161,Z161⟩,(R Z1657 u128 128),(R u121 Z2939 121),Z4672⟩,⟨Z755,(R u37 Z1971 37),Z3268,(R (R (R Z6249 u13 13) u30 30) u94 94)⟩,⟨(R u116 Z1033 116),Z2367,Z3775,(R (R (R Z6782 u16 16) u30 30) u94 94)⟩,⟨(R (R Z1358 u74 74) u94 94),(R u116 Z2689 116),Z4280,(R (R (R Z7343 u13 13) u30 30) u94 94)⟩⟩,⟨⟨⟨Z346,(R Z7675 u46 46),Z346,Z346⟩,Z1762,(R u121 Z2978 121),(R Z4789 u8 8)⟩,⟨Z823,(R u121 Z2106 121),Z3351,Z6356⟩,⟨(R Z1170 u21 21),(R u47 Z2443 47),Z3861,(R (R Z6830 u30 30) u94 94)⟩,⟨(R u27 Z1395 27),(R u101 Z2734 101),Z4436,(R (R (R Z7423 u16 16) u30 30) u94 94)⟩⟩,⟨⟨⟨(R Z455 u74 74),(R (R (R Z7710 u30 30) u94 94) u104 104),(R Z455 u74 74),(R Z455 u74 74)⟩,Z1831,(R u116 (R u108 Z3092 108) 116),(R (R Z4890 u8 8) u56 56)⟩,⟨Z898,(R u108 Z2198 108),Z3543,(R (R Z6495 u30 30) u94 94)⟩,⟨(R u22 Z1202 22),Z2573,(R Z4012 u8 8),(R Z7068 u16 16)⟩,⟨(R u91 Z1427 91),(R Z2804 u86 86),Z4536,(R (R Z7453 u16 16) u104 104)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R (R Z7476 u16 16) u46 46),(R u65 Z21 65),(R u65 Z21 65)⟩,Z1553,(R Z2829 u56 56),Z4556⟩,⟨⟨(R u10 Z475 10),(R (R Z7730 u30 30) u94 94),(R u10 Z475 10),(R u10 Z475 10)⟩,(R u108 Z1853 108),(R u121 Z3132 121),Z4981⟩,⟨Z933,(R u108 Z2252 108),Z3575,(R (R (R Z6503 u30 30) u94 94) u104 104)⟩,⟨Z1233,(R u116 Z2581 116),(R (R Z4036 u8 8) u56 56),(R (R Z7074 u16 16) u104 104)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z7520 u30 30) u94 94),(R u1 Z100 1),(R u1 Z100 1)⟩,(R u91 Z1597 91),(R u116 Z2892 116),Z4620⟩,⟨(R u108 Z610 108),(R u101 Z1901 101),(R (R Z3210 u94 94) u128 128),(R (R Z5987 u30 30) u94 94)⟩,⟨Z1018,(R u108 Z2270 108),Z3651,Z6592⟩,⟨(R u57 (R u27 Z1269 27) 57),Z2646,Z4212,(R Z7131 u46 46)⟩⟩,⟨⟨⟨Z188,(R (R (R Z7635 u30 30) u94 94) u104 104),Z188,Z188⟩,(R u101 (R u65 Z1698 65) 101),(R u57 Z2947 57),(R Z4696 u56 56)⟩,⟨(R Z773 u111 111),(R u101 Z1997 101),Z3277,(R Z6295 u16 16)⟩,⟨(R (R u85 (R Z1092 u69 69) 85) u86 86),(R Z2380 u78 78),Z3789,Z6796⟩,⟨(R u91 Z1378 91),(R u116 Z2694 116),Z4304,(R (R (R Z7351 u13 13) u30 30) u94 94)⟩⟩,⟨⟨⟨(R Z352 u69 69),(R (R (R Z7691 u30 30) u46 46) u94 94),(R Z352 u69 69),(R Z352 u69 69)⟩,Z1787,Z2999,(R Z4849 u8 8)⟩,⟨(R Z829 u78 78),(R u108 Z2144 108),Z3384,(R Z6378 u46 46)⟩,⟨(R u85 Z1178 85),(R u121 Z2523 121),Z3875,(R (R (R Z6838 u30 30) u94 94) u128 128)⟩,⟨(R u27 Z1400 27),(R u101 (R u85 Z2745 85) 101),Z4464,(R (R (R Z7434 u16 16) u30 30) u94 94)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z7501 u30 30) u94 94),(R u65 Z26 65),(R u65 Z26 65)⟩,(R u27 Z1564 27),Z2839,Z4572⟩,⟨⟨(R u27 Z522 27),Z7738,(R u27 Z522 27),(R u27 Z522 27)⟩,(R u116 (R u108 Z1864 108) 116),(R u121 Z3142 121),(R Z5689 u56 56)⟩,⟨(R u27 Z941 27),(R u108 Z2256 108),Z3593,(R (R Z6522 u30 30) u94 94)⟩,⟨Z1244,Z2585,Z4060,(R Z7087 u104 104)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z7528,(R u65 Z117 65),(R u65 Z117 65)⟩,(R (R Z1627 u16 16) u30 30),(R u57 Z2929 57),Z4644⟩,⟨(R (R Z668 u69 69) u78 78),(R u101 Z1939 101),(R u47 Z3221 47),(R Z5998 u104 104)⟩,⟨(R u116 Z1025 116),(R u108 Z2275 108),Z3690,(R (R Z6737 u30 30) u94 94)⟩,⟨(R u121 (R u91 Z1295 91) 121),(R u116 Z2679 116),Z4232,(R (R Z7151 u104 104) u128 128)⟩⟩,⟨⟨⟨Z192,(R (R (R Z7642 u30 30) u94 94) u128 128),Z192,Z192⟩,Z1726,(R u57 Z2953 57),(R Z4712 u56 56)⟩,⟨Z810,(R (R (R Z2034 u8 8) u38 38) u56 56),(R Z3288 u56 56),(R (R (R Z6308 u16 16) u30 30) u94 94)⟩,⟨(R u22 (R u6 Z1111 6) 22),(R u47 Z2392 47),Z3830,Z6803⟩,⟨(R u91 Z1382 91),(R u116 Z2698 116),Z4384,(R (R (R Z7400 u16 16) u30 30) u94 94)⟩⟩,⟨⟨⟨Z396,(R (R (R Z7697 u30 30) u94 94) u104 104),Z396,Z396⟩,Z1814,(R u57 (R u27 Z3015 27) 57),(R Z4858 u8 8)⟩,⟨(R u65 Z866 65),(R u108 Z2155 108),Z3508,(R (R Z6450 u30 30) u94 94)⟩,⟨(R u85 Z1186 85),Z2558,(R Z3976 u8 8),(R Z6850 u46 46)⟩,⟨(R u27 Z1404 27),(R u22 Z2771 22),Z4488,(R (R (R Z7441 u16 16) u30 30) u94 94)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z7509,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u91 Z1580 91),Z2853,Z4588⟩,⟨⟨(R u91 Z557 91),(R (R Z7775 u104 104) u128 128),(R u91 Z557 91),(R u91 Z557 91)⟩,(R u101 Z1890 101),Z3155,(R Z5785 u56 56)⟩,⟨(R u91 Z971 91),(R u108 Z2261 108),Z3620,(R (R Z6527 u30 30) u94 94)⟩,⟨(R Z1248 u86 86),(R Z2616 u52 52),Z4088,Z7108⟩⟩,⟨⟨⟨(R u65 Z129 65),Z7537,(R u65 Z129 65),(R u65 Z129 65)⟩,(R (R Z1654 u94 94) u128 128),(R u121 Z2933 121),(R Z4660 u56 56)⟩,⟨Z751,(R u37 Z1962 37),(R (R Z3262 u111 111) u128 128),(R (R Z6234 u13 13) u16 16)⟩,⟨(R u116 Z1030 116),(R u101 Z2311 101),Z3716,(R (R (R Z6768 u13 13) u30 30) u94 94)⟩,⟨(R (R Z1354 u74 74) u94 94),(R u116 Z2685 116),Z4264,(R (R (R Z7309 u13 13) u30 30) u94 94)⟩⟩,⟨⟨⟨(R (R Z323 u5 5) u8 8),Z7657,(R (R Z323 u5 5) u8 8),(R (R Z323 u5 5) u8 8)⟩,Z1759,(R u121 Z2975 121),Z4728⟩,⟨Z820,(R u57 Z2067 57),Z3327,(R (R Z6326 u16 16) u46 46)⟩,⟨Z1154,(R u47 Z2407 47),Z3858,(R Z6823 u46 46)⟩,⟨(R u91 Z1388 91),(R u37 Z2714 37),Z4416,(R Z7408 u16 16)⟩⟩,⟨⟨⟨(R (R Z405 u70 70) u104 104),(R (R (R Z7704 u30 30) u94 94) u128 128),(R (R Z405 u70 70) u104 104),(R (R Z405 u70 70) u104 104)⟩,Z1819,(R u121 (R u91 Z3041 91) 121),(R (R Z4885 u8 8) u56 56)⟩,⟨(R u22 Z884 22),Z2170,Z3515,Z6488⟩,⟨Z1194,(R u116 Z2568 116),(R Z4000 u8 8),(R Z6871 u46 46)⟩,⟨(R u91 Z1424 91),(R Z2801 u86 86),Z4524,(R (R Z7445 u16 16) u104 104)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),(R (R Z7513 u30 30) u94 94),(R u65 Z71 65),(R u65 Z71 65)⟩,(R u91 Z1590 91),Z2857,Z4604⟩,⟨⟨Z596,(R (R Z7805 u46 46) u104 104),Z596,Z596⟩,(R u101 Z1895 101),Z3201,(R (R Z5910 u30 30) u94 94)⟩,⟨(R Z1011 u52 52),(R u108 Z2266 108),Z3641,Z6564⟩,⟨Z1252,(R u116 Z2623 116),Z4112,(R (R (R Z7122 u30 30) u46 46) u94 94)⟩⟩,⟨⟨⟨(R (R Z163 u2 2) u8 8),Z7564,(R (R Z163 u2 2) u8 8),(R (R Z163 u2 2) u8 8)⟩,(R (R Z1658 u94 94) u128 128),(R u121 Z2940 121),(R Z4680 u56 56)⟩,⟨Z758,(R u47 (R u37 Z1972 37) 47),Z3270,(R (R (R Z6250 u13 13) u30 30) u94 94)⟩,⟨(R u116 Z1034 116),Z2376,Z3776,(R Z6784 u16 16)⟩,⟨(R u27 Z1364 27),(R u116 Z2690 116),Z4284,(R (R (R Z7344 u13 13) u30 30) u94 94)⟩⟩,⟨⟨⟨(R Z347 u69 69),(R Z7676 u46 46),(R Z347 u69 69),(R Z347 u69 69)⟩,Z1763,(R u121 Z2979 121),(R Z4797 u8 8)⟩,⟨(R Z824 u78 78),Z2112,Z3352,(R (R Z6357 u30 30) u94 94)⟩,⟨Z1173,(R u108 Z2474 108),Z3862,(R (R (R Z6831 u30 30) u94 94) u104 104)⟩,⟨(R u27 Z1396 27),(R u101 (R u85 Z2736 85) 101),Z4444,(R Z7424 u16 16)⟩⟩,⟨⟨⟨(R u14 (R u10 Z460 10) 14),(R (R (R (R Z7711 u30 30) u94 94) u104 104) u128 128),(R u14 (R u10 Z460 10) 14),(R u14 (R u10 Z460 10) 14)⟩,(R u108 Z1846 108),(R u116 (R u108 Z3098 108) 116),(R (R Z4898 u8 8) u56 56)⟩,⟨(R u22 Z901 22),(R u108 Z2205 108),Z3564,(R (R Z6496 u30 30) u94 94)⟩,⟨(R u22 Z1203 22),Z2574,(R Z4016 u8 8),(R Z7070 u16 16)⟩,⟨(R (R Z1469 u21 21) u30 30),(R Z2805 u86 86),(R Z4540 u56 56),(R (R Z7455 u16 16) u46 46)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),(R (R Z7477 u16 16) u46 46),(R u65 Z22 65),(R u65 Z22 65)⟩,(R u27 Z1554 27),(R Z2830 u56 56),Z4560⟩,⟨⟨(R u14 (R u10 Z478 10) 14),(R (R (R Z7731 u30 30) u94 94) u128 128),(R u14 (R u10 Z478 10) 14),(R u14 (R u10 Z478 10) 14)⟩,(R u116 Z1854 116),(R u121 Z3136 121),(R Z5053 u56 56)⟩,⟨(R Z934 u86 86),(R u108 Z2253 108),Z3579,(R (R (R Z6504 u30 30) u94 94) u104 104)⟩,⟨Z1235,(R u116 Z2582 116),(R Z4040 u8 8),(R Z7080 u16 16)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R (R Z7521 u30 30) u94 94) u128 128),(R u1 Z101 1),(R u1 Z101 1)⟩,(R u91 Z1598 91),(R u116 Z2898 116),Z4624⟩,⟨(R u108 Z611 108),(R u101 (R Z1904 u69 69) 101),Z3211,(R (R Z5988 u30 30) u94 94)⟩,⟨(R u116 Z1019 116),(R u108 Z2272 108),Z3661,(R Z6733 u16 16)⟩,⟨(R u57 (R u27 Z1270 27) 57),(R u116 Z2674 116),Z4220,(R Z7139 u46 46)⟩⟩,⟨⟨⟨Z189,(R (R (R Z7637 u30 30) u46 46) u94 94),Z189,Z189⟩,(R u101 (R u65 Z1703 65) 101),(R u57 Z2948 57),Z4700⟩,⟨(R Z774 u111 111),(R u101 Z2000 101),Z3280,(R Z6296 u16 16)⟩,⟨(R (R u85 (R Z1093 u69 69) 85) u86 86),(R Z2381 u78 78),Z3792,Z6797⟩,⟨(R u91 Z1379 91),(R u116 Z2695 116),Z4308,(R (R (R (R Z7352 u13 13) u30 30) u94 94) u128 128)⟩⟩,⟨⟨⟨Z384,(R (R Z7694 u30 30) u94 94),Z384,Z384⟩,Z1788,(R u57 (R u27 Z3003 27) 57),(R Z4852 u8 8)⟩,⟨Z830,(R u108 Z2145 108),Z3385,(R Z6380 u46 46)⟩,⟨Z1180,Z2537,Z3879,(R Z6842 u46 46)⟩,⟨(R u27 Z1401 27),(R u101 (R u85 Z2746 85) 101),Z4468,(R (R (R Z7435 u16 16) u30 30) u94 94)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z7502,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u27 Z1565 27),Z2841,(R Z4576 u56 56)⟩,⟨⟨(R u27 Z531 27),(R Z7740 u128 128),(R u27 Z531 27),(R u27 Z531 27)⟩,(R u37 Z1885 37),(R u121 Z3143 121),(R Z5734 u56 56)⟩,⟨(R u27 Z945 27),(R u108 Z2257 108),Z3613,(R (R Z6523 u30 30) u94 94)⟩,⟨Z1245,Z2586,Z4072,(R Z7089 u46 46)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z7531 u104 104),(R u65 Z118 65),(R u65 Z118 65)⟩,Z1640,(R u121 Z2930 121),Z4648⟩,⟨(R (R Z669 u69 69) u78 78),(R u37 Z1959 37),(R (R Z3258 u111 111) u128 128),(R Z6008 u46 46)⟩,⟨Z1027,Z2276,Z3691,Z6745⟩,⟨(R u121 (R u91 Z1296 91) 121),(R u116 Z2680 116),(R Z4240 u56 56),(R Z7161 u46 46)⟩⟩,⟨⟨⟨Z193,(R Z7646 u46 46),Z193,Z193⟩,(R (R Z1734 u2 2) u38 38),(R u57 Z2954 57),(R Z4716 u56 56)⟩,⟨Z811,(R (R (R Z2035 u8 8) u38 38) u56 56),Z3317,(R Z6309 u16 16)⟩,⟨(R u22 (R u6 Z1114 6) 22),(R u47 Z2401 47),Z3835,Z6804⟩,⟨(R u91 Z1383 91),(R u116 Z2699 116),Z4388,(R Z7401 u16 16)⟩⟩,⟨⟨⟨(R (R Z401 u70 70) u104 104),(R (R (R Z7699 u30 30) u46 46) u94 94),(R (R Z401 u70 70) u104 104),(R (R Z401 u70 70) u104 104)⟩,Z1815,(R u121 (R u91 Z3029 91) 121),(R (R Z4864 u8 8) u56 56)⟩,⟨(R u85 (R u65 Z868 65) 85),(R u108 Z2157 108),Z3509,(R (R Z6452 u30 30) u94 94)⟩,⟨(R u85 Z1188 85),Z2560,(R Z3984 u8 8),Z6853⟩,⟨(R u91 Z1421 91),Z2781,Z4508,(R (R (R Z7442 u16 16) u30 30) u94 94)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z7510,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u91 Z1584 91),Z2854,Z4592⟩,⟨⟨(R u91 Z558 91),(R Z7784 u46 46),(R u91 Z558 91),(R u91 Z558 91)⟩,(R u101 Z1891 101),Z3158,(R Z5813 u56 56)⟩,⟨(R u91 Z980 91),(R u108 Z2262 108),Z3632,(R (R Z6528 u30 30) u94 94)⟩,⟨(R Z1249 u86 86),(R Z2618 u52 52),Z4096,(R Z7112 u46 46)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z7540 u46 46) u104 104),(R u65 Z130 65),(R u65 Z130 65)⟩,(R (R Z1655 u94 94) u128 128),(R u121 Z2935 121),Z4664⟩,⟨Z752,(R u47 (R u37 Z1969 37) 47),Z3265,(R Z6238 u13 13)⟩,⟨(R u116 Z1031 116),(R u101 Z2320 101),Z3750,(R Z6779 u16 16)⟩,⟨(R (R Z1356 u74 74) u94 94),(R u116 Z2686 116),Z4272,(R (R (R Z7332 u13 13) u30 30) u94 94)⟩⟩,⟨⟨⟨(R (R Z324 u5 5) u8 8),Z7658,(R (R Z324 u5 5) u8 8),(R (R Z324 u5 5) u8 8)⟩,Z1760,(R u121 Z2976 121),Z4732⟩,⟨Z821,(R u57 Z2070 57),Z3331,(R Z6343 u16 16)⟩,⟨Z1155,(R u47 Z2408 47),Z3859,Z6826⟩,⟨(R u91 Z1389 91),(R u101 Z2729 101),Z4428,(R Z7409 u16 16)⟩⟩,⟨⟨⟨(R u65 Z443 65),(R (R (R (R Z7706 u30 30) u46 46) u94 94) u104 104),(R u65 Z443 65),(R u65 Z443 65)⟩,Z1822,Z3052,(R Z4886 u8 8)⟩,⟨(R u22 Z894 22),(R u47 Z2181 47),Z3528,(R (R Z6493 u30 30) u94 94)⟩,⟨Z1199,(R u116 Z2570 116),(R Z4004 u8 8),Z6881⟩,⟨(R u91 Z1425 91),(R Z2802 u86 86),Z4528,(R (R Z7447 u16 16) u46 46)⟩⟩⟩,⟨⟨⟨⟨(R (R Z87 u70 70) u74 74),(R (R (R Z7514 u30 30) u94 94) u104 104),(R (R Z87 u70 70) u74 74),(R (R Z87 u70 70) u74 74)⟩,(R u91 Z1591 91),Z2858,(R Z4608 u56 56)⟩,⟨(R u108 Z600 108),(R u101 Z1896 101),(R (R Z3206 u94 94) u128 128),(R (R Z5911 u30 30) u94 94)⟩,⟨(R Z1012 u52 52),(R u108 Z2267 108),Z3642,(R Z6568 u128 128)⟩,⟨Z1254,(R u116 Z2626 116),Z4116,(R (R Z7125 u30 30) u94 94)⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u8 8),(R Z7565 u128 128),(R (R Z164 u2 2) u8 8),(R (R Z164 u2 2) u8 8)⟩,(R u37 (R u1 Z1666 1) 37),(R u121 Z2941 121),Z4684⟩,⟨Z761,(R u47 (R u37 Z1973 37) 47),Z3271,(R (R (R Z6251 u13 13) u30 30) u94 94)⟩,⟨(R u116 Z1035 116),(R Z2377 u78 78),Z3780,(R (R Z6785 u16 16) u104 104)⟩,⟨(R u27 Z1366 27),(R u116 Z2691 116),Z4288,(R (R (R (R Z7345 u13 13) u30 30) u94 94) u104 104)⟩⟩,⟨⟨⟨(R Z348 u69 69),Z7685,(R Z348 u69 69),(R Z348 u69 69)⟩,Z1765,(R u121 Z2981 121),(R Z4798 u8 8)⟩,⟨(R Z825 u78 78),Z2117,Z3353,(R (R Z6358 u30 30) u94 94)⟩,⟨(R u85 Z1175 85),(R (R (R Z2485 u104 104) u111 111) u128 128),Z3864,(R (R (R Z6833 u30 30) u46 46) u94 94)⟩,⟨(R u27 Z1397 27),(R u101 Z2738 101),Z4448,(R Z7425 u16 16)⟩⟩,⟨⟨⟨(R u14 (R u10 Z466 10) 14),(R (R (R Z7720 u30 30) u46 46) u94 94),(R u14 (R u10 Z466 10) 14),(R u14 (R u10 Z466 10) 14)⟩,(R u116 Z1847 116),Z3105,(R (R Z4900 u8 8) u56 56)⟩,⟨(R Z930 u86 86),(R Z2222 u111 111),Z3568,(R (R Z6497 u30 30) u94 94)⟩,⟨Z1206,(R u116 Z2578 116),(R Z4024 u8 8),(R (R (R Z7071 u16 16) u30 30) u94 94)⟩,⟨(R u85 Z1487 85),Z2806,Z4544,(R Z7458 u16 16)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p15772 ok15772)
