import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1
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
private def s27972 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3342701) (lf 129757942218856) (lf 57349)) (node (lf 6641602578041397330052) (lf 6862963500321660567580) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 8486430125394151096454) (lf 6051225685288554807304) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 200119438647402) (lf 122055723565076) (lf 200119438647402) (lf 200119438647402))) (node (node (lf 11342651529) (lf 1134992877333479452) (lf 11342651529) (lf 11342651529)) (node (lf 8707709976289488437388) (lf 8264979101420431556638) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 15101206729) (lf 78074720927756) (lf 15101206729) (lf 15101206729)) (node (lf 16980549845) (lf 122056126218266) (lf 16980549845) (lf 16980549845))) (node (node (lf 2080579607) (lf 1144021519816441908) (lf 2080579607) (lf 2080579607)) (node (lf 1368215) (lf 9371810775139363586092) (lf 1368215) (lf 1368215)) (node (lf 68725718556701) (lf 8781532961585907662860) (lf 68725718556701) (lf 68725718556701)) (node (lf 8389599297) (lf 129754989428796) (lf 8389599297) (lf 8389599297))) (node (node (lf 121506572181645) (lf 1135043454868357240) (lf 121506572181645) (lf 121506572181645)) (node (lf 139101174472861) (lf 1117024661869101120) (lf 139101174472861) (lf 139101174472861)) (node (lf 15235326117) (lf 130851414065166) (lf 15235326117) (lf 15235326117)) (node (lf 3424567) (lf 8117450201319434911804) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1204363) (lf 3383707) (lf 1204363) (lf 1204363)) (node (lf 1384489) (lf 9150395794262824747036) (lf 1384489) (lf 1384489)) (node (lf 647235) (lf 108860778528776) (lf 647235) (lf 647235)) (node (lf 13503584176538449985582) (lf 8117450179329202356244) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 95118293049477) (lf 1135014319085289502) (lf 95118293049477) (lf 95118293049477)) (node (lf 1071961176731410574) (lf 7084324435803647606824) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 12544308438262509764628) (lf 8559955859918876213260) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 8255266875) (lf 7231916400593078714404) (lf 8255266875) (lf 8255266875))) (node (node (lf 10268893333) (lf 131954483134528) (lf 10268893333) (lf 10268893333)) (node (lf 12953526441) (lf 9150422825756193669166) (lf 12953526441) (lf 12953526441)) (node (lf 1826911) (lf 129751768203276) (lf 1826911) (lf 1826911)) (node (lf 3293449) (lf 1704016) (lf 3293449) (lf 3293449))) (node (node (lf 14966579355) (lf 1080949682676662296) (lf 14966579355) (lf 14966579355)) (node (lf 12953575611) (lf 1144046260975550548) (lf 12953575611) (lf 12953575611)) (node (lf 1892455) (lf 107761669537806) (lf 1892455) (lf 1892455)) (node (lf 3547567) (lf 8560181070686570725444) (lf 3547567) (lf 3547567)))) (node (node (node (lf 4630683653) (lf 131954482806808) (lf 4630683653) (lf 4630683653)) (node (lf 101716705222821) (lf 1135017067730141212) (lf 101716705222821) (lf 101716705222821)) (node (lf 1695823) (lf 8781496930589865377800) (lf 1695823) (lf 1695823)) (node (lf 132507192107185) (lf 8781641052375011262484) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 1712269) (lf 1135014319756378152) (lf 1712269) (lf 1712269)) (node (lf 132504104607919) (lf 1080969474959999016) (lf 132504104607919) (lf 132504104607919)) (node (lf 1540278906820018198) (lf 90169349013516) (lf 1540278906820018198) (lf 1540278906820018198)) (node (lf 139105067180253) (lf 107763145932836) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 8043618171440365453450) (lf 131955623551060) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1548349) (lf 8265006135112823734324) (lf 1548349) (lf 1548349)) (node (lf 122610245099679) (lf 81373390077966) (lf 122610245099679) (lf 122610245099679)) (node (lf 3408153) (lf 129757271130206) (lf 3408153) (lf 3408153))) (node (node (lf 1286297) (lf 8264952076524132401176) (lf 1286297) (lf 1286297)) (node (lf 11806208975238779568176) (lf 5460866824533992112136) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1908841) (lf 8560280120191559106574) (lf 1908841) (lf 1908841)) (node (lf 3211601) (lf 8781650085962545086532) (lf 3211601) (lf 3211601)))) (node (node (node (lf 10134560903) (lf 837755301926486044) (lf 10134560903) (lf 10134560903)) (node (lf 33538124849165) (lf 1135039057962696732) (lf 33538124849165) (lf 33538124849165)) (node (lf 16040714439) (lf 120955406614536) (lf 16040714439) (lf 16040714439)) (node (lf 2007251) (lf 7305703371390492999706) (lf 2007251) (lf 2007251))) (node (node (lf 46731190542357) (lf 109962840858670) (lf 46731190542357) (lf 46731190542357)) (node (lf 103916265447589) (lf 1144046258022760488) (lf 103916265447589) (lf 103916265447589)) (node (lf 6107586587) (lf 96766418878476) (lf 6107586587) (lf 6107586587)) (node (lf 8523604031) (lf 8781713118765142343716) (lf 8523604031) (lf 8523604031))) (node (node (lf 10537361557) (lf 1135030259721961483) (lf 10537361557) (lf 10537361557)) (node (lf 68723839311901) (lf 8265105217603160948794) (lf 68723839311901) (lf 68723839311901)) (node (lf 15101321437) (lf 7305649321597894688782) (lf 15101321437) (lf 15101321437)) (node (lf 3375401) (lf 8781541988576371720240) (lf 3375401) (lf 3375401))) (node (node (lf 1351717) (lf 6862900449926877265948) (lf 1351717) (lf 1351717)) (node (lf 1459212463387459588) (lf 7231763262812585050120) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 15638012073) (lf 90169885884436) (lf 15638012073) (lf 15638012073)) (node (lf 3277151) (lf 129756331606096) (lf 3277151) (lf 3277151))))) (node (node (node (node (lf 286727) (lf 3482023) (lf 8781650099156684619868) (lf 286727)) (node (lf 6912532515) (lf 9297933718055750565916) (lf 6912532515) (lf 6912532515)) (node (lf 128106595147973) (lf 84671522357256) (lf 128106595147973) (lf 128106595147973)) (node (lf 200119438647340) (lf 96766955749396) (lf 200119438647340) (lf 200119438647340))) (node (node (lf 106507) (lf 810734803673841694) (lf 106507) (lf 106507)) (node (lf 61026184060943) (lf 1008916278297755678) (lf 61026184060943) (lf 61026184060943)) (node (lf 5839167571) (lf 8707502790911056789516) (lf 5839167571) (lf 5839167571)) (node (lf 16443416757) (lf 8191345245313766752282) (lf 16443416757) (lf 16443416757))) (node (node (lf 10671546515) (lf 1116994971498381370) (lf 10671546515) (lf 10671546515)) (node (lf 3825639465) (lf 9371909854331165917228) (lf 3825639465) (lf 3825639465)) (node (lf 12839492372788973043740) (lf 8560181039900245147660) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 1729451534465105984) (lf 1605700) (lf 1729451534465105984) (lf 1729451534465105984))) (node (node (lf 1302559) (lf 1144052853146370172) (lf 1302559) (lf 1302559)) (node (lf 9298023808194401697964) (lf 9372062987713613070400) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 16443580613) (lf 8117360104038119899150) (lf 16443580613) (lf 16443580613)) (node (lf 3359035) (lf 8117459208518689669180) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1597587) (lf 702645114081869848) (lf 1597587) (lf 1597587)) (node (lf 31339370061861) (lf 8264979100320919928860) (lf 31339370061861) (lf 31339370061861)) (node (lf 876635) (lf 122054918258696) (lf 876635) (lf 876635)) (node (lf 132507192058031) (lf 114359142055956) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 9961593105863866925062) (lf 783718703467708456) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 26941189365801) (lf 9297933724652820332584) (lf 26941189365801) (lf 26941189365801)) (node (lf 134705007206597) (lf 7305604284502109274124) (lf 134705007206597) (lf 134705007206597)) (node (lf 16980598971) (lf 8117360116132747804708) (lf 16980598971) (lf 16980598971))) (node (node (lf 12416393365) (lf 1135014321366990912) (lf 12416393365) (lf 12416393365)) (node (lf 9150449853405299277976) (lf 1080987067548958766) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 69825498701855) (lf 8781641047976964751372) (lf 69825498701855) (lf 69825498701855)) (node (lf 3244301) (lf 129756331606096) (lf 3244301) (lf 3244301))) (node (node (lf 14966579343) (lf 6420178589958019465240) (lf 14966579343) (lf 14966579343)) (node (lf 12819325103) (lf 1080990369439334496) (lf 12819325103) (lf 12819325103)) (node (lf 13208337187768711561254) (lf 108861181181966) (lf 13208337187768711561254) (lf 13208337187768711561254)) (node (lf 3260741) (lf 8191291225207982391364) (lf 3260741) (lf 3260741)))) (node (node (node (lf 13221568645) (lf 1144021517937393688) (lf 13221568645) (lf 13221568645)) (node (lf 8560118009301034123428) (lf 8265105201110486532124) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 5436465167) (lf 8117450172732132589576) (lf 5436465167) (lf 5436465167)) (node (lf 132507057856689) (lf 6493992588950267789338) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 936845489046913160) (lf 864785695783780396) (lf 936845489046913160) (lf 936845489046913160)) (node (lf 16174686381) (lf 1008916278968844328) (lf 16174686381) (lf 16174686381)) (node (lf 118211661586583) (lf 96766418878476) (lf 118211661586583) (lf 118211661586583)) (node (lf 139104664527037) (lf 108862657576996) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 33537051025429) (lf 1135023667417153620) (lf 33537051025429) (lf 33537051025429)) (node (lf 68723839311931) (lf 1135017069340753972) (lf 68723839311931) (lf 68723839311931)) (node (lf 9371954918371161194702) (lf 6051225688587089690638) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 3195163) (lf 103365904662576) (lf 3195163) (lf 3195163))) (node (node (lf 1843357) (lf 8264979098121896673304) (lf 1843357) (lf 1843357)) (node (lf 12953559225) (lf 6936606350433440595976) (lf 12953559225) (lf 12953559225)) (node (lf 197920146923560) (lf 8781650056275731136526) (lf 197920146923560) (lf 197920146923560)) (node (lf 3342673) (lf 8117504250012521594950) (lf 3342673) (lf 3342673)))) (node (node (node (lf 11208351879) (lf 109961632899100) (lf 11208351879) (lf 11208351879)) (node (lf 103915728511141) (lf 1080956280149180446) (lf 103915728511141) (lf 103915728511141)) (node (lf 16040714383) (lf 130851011411976) (lf 16040714383) (lf 16040714383)) (node (lf 137455329886418) (lf 103364428267546) (lf 137455329886418) (lf 137455329886418))) (node (node (lf 83417800140907063963435012) (lf 1135002772938129454) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 134702859460757) (lf 6862999537914772619308) (lf 134702859460757) (lf 134702859460757)) (node (lf 16846135515) (lf 7231970430594467725324) (lf 16846135515) (lf 16846135515)) (node (lf 140204511707358) (lf 114361021104176) (lf 140204511707358) (lf 140204511707358))) (node (node (lf 86322065875085) (lf 1144037459983581280) (lf 86322065875085) (lf 86322065875085)) (node (lf 68723570745373) (lf 9298167921729048674362) (lf 68723570745373) (lf 68723570745373)) (node (lf 7181492323) (lf 8191093037137563779086) (lf 7181492323) (lf 7181492323)) (node (lf 3506479) (lf 8560226095687728234544) (lf 3506479) (lf 3506479))) (node (node (lf 10773132748219717271556) (lf 9297870667660967264284) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 117111478853765) (lf 8559928836122088685576) (lf 117111478853765) (lf 117111478853765)) (node (lf 1925227) (lf 7674584206371291693076) (lf 1925227) (lf 1925227)) (node (lf 3424615) (lf 8707854109065387671632) (lf 3424615) (lf 3424615))))) (node (node (node (node (lf 1106053) (lf 3449251) (lf 1106053) (lf 1106053)) (node (lf 11745435815) (lf 8486285986010308657180) (lf 11745435815) (lf 11745435815)) (node (lf 128107132035269) (lf 6936714436824497684488) (lf 128107132035269) (lf 128107132035269)) (node (lf 16980517101) (lf 8707655917696434176020) (lf 16980517101) (lf 16980517101))) (node (node (lf 1171595) (lf 954870333990141982) (lf 1171595) (lf 1171595)) (node (lf 131403519221927) (lf 9298122870339612098590) (lf 131403519221927) (lf 131403519221927)) (node (lf 14295916691) (lf 6493920523659648335884) (lf 14295916691) (lf 14295916691)) (node (lf 136905574121656) (lf 108862657576996) (lf 136905574121656) (lf 136905574121656))) (node (node (lf 7895918115861830975622) (lf 109964048818240) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 4362543129) (lf 9371954890327439704108) (lf 4362543129) (lf 4362543129)) (node (lf 123709890928797) (lf 8117504218126684389388) (lf 123709890928797) (lf 123709890928797)) (node (lf 3252619) (lf 129755526299716) (lf 3252619) (lf 3252619))) (node (node (lf 52228882882575) (lf 6420169582758764707864) (lf 52228882882575) (lf 52228882882575)) (node (lf 9298023808193998979228) (lf 131956429357152) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 16443613349) (lf 8781442890692871716878) (lf 16443613349) (lf 16443613349)) (node (lf 3522875) (lf 120958896275516) (lf 3522875) (lf 3522875)))) (node (node (node (lf 872488965) (lf 878300893584719896) (lf 872488965) (lf 872488965)) (node (lf 57727112224777) (lf 8265006121918684200988) (lf 57727112224777) (lf 57727112224777)) (node (lf 1925327) (lf 7231916385199915925512) (lf 1925327) (lf 1925327)) (node (lf 140203773485231) (lf 8707800032884510294036) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 1171597) (lf 109962438205480) (lf 1171597) (lf 1171597)) (node (lf 1369121227842879528) (lf 1080962877890134056) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 1098999269653364932) (lf 8191048000041778364428) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 16846119099) (lf 7231970443788607258660) (lf 16846119099) (lf 16846119099))) (node (node (lf 32437673631771) (lf 117661167542358) (lf 32437673631771) (lf 32437673631771)) (node (lf 138001528627387) (lf 1135039059170656302) (lf 138001528627387) (lf 138001528627387)) (node (lf 105785658228184424664121374) (lf 5682263785514463297550) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3162383) (lf 1900648) (lf 3162383) (lf 3162383))) (node (node (lf 12953313437) (lf 8486213926217247342616) (lf 12953313437) (lf 12953313437)) (node (lf 17114325167) (lf 9298276029010826690656) (lf 17114325167) (lf 17114325167)) (node (lf 131407277777063) (lf 114358739402766) (lf 131407277777063) (lf 131407277777063)) (node (lf 3211591) (lf 122058944790596) (lf 3211591) (lf 3211591)))) (node (node (node (lf 11074183301) (lf 774704907143184412) (lf 11074183301) (lf 11074183301)) (node (lf 8560118009301034107016) (lf 8486511165991677591580) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 7449862223) (lf 108860778528776) (lf 7449862223) (lf 7449862223)) (node (lf 1085498367650955440) (lf 96767358402586) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 10403094675) (lf 131952939196460) (lf 10403094675) (lf 10403094675)) (node (lf 8855301943827497320616) (lf 8265096200508301541416) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 118211594469526) (lf 114358605185036) (lf 118211594469526) (lf 118211594469526)) (node (lf 1139548161054703804) (lf 8117504231320823922724) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 51131384569883) (lf 1117010368419266646) (lf 51131384569883) (lf 51131384569883)) (node (lf 33539064438813) (lf 9150593965840568942644) (lf 33539064438813) (lf 33539064438813)) (node (lf 9371954918370892693662) (lf 7231817309306648477710) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 3408159) (lf 107763951239216) (lf 3408159) (lf 3408159))) (node (node (lf 1843393) (lf 1080987066072563736) (lf 1843393) (lf 1843393)) (node (lf 565315) (lf 8117197971152999383048) (lf 565315) (lf 565315)) (node (lf 132506789404873) (lf 6493947549655459119124) (lf 132506789404873) (lf 132506789404873)) (node (lf 3473751) (lf 129755660517446) (lf 3473751) (lf 3473751)))) (node (node (node (lf 1122313) (lf 963877533110681628) (lf 1122313) (lf 1122313)) (node (lf 103915460010125) (lf 9371720695450234617886) (lf 103915460010125) (lf 103915460010125)) (node (lf 184724396580942) (lf 8781695088973470040072) (lf 184724396580942) (lf 184724396580942)) (node (lf 8389566549) (lf 8117450182627737239578) (lf 8389566549) (lf 8389566549))) (node (node (lf 117110136316053) (lf 109964250480692) (lf 117110136316053) (lf 117110136316053)) (node (lf 1098979476296204436) (lf 9297969755648862617644) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 14967070875) (lf 8560136003903971360780) (lf 14967070875) (lf 14967070875)) (node (lf 1148555359906676926) (lf 127555160834096) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 121508719730843) (lf 1135033559263707238) (lf 121508719730843) (lf 121508719730843)) (node (lf 139101174472891) (lf 1135039059975962682) (lf 139101174472891) (lf 139101174472891)) (node (lf 15772475619) (lf 107761669537806) (lf 15772475619) (lf 15772475619)) (node (lf 3326257) (lf 129754184122416) (lf 3326257) (lf 3326257))) (node (node (lf 12148056227) (lf 6641584557038233780252) (lf 12148056227) (lf 12148056227)) (node (lf 12027664488512300269574) (lf 81372987424776) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 13355992209000642732130) (lf 8781388850795878055956) (lf 13355992209000642732130) (lf 13355992209000642732130)) (node (lf 3309929) (lf 8781713142954398154832) (lf 3309929) (lf 3309929))))) (node (node (node (node (lf 1597573) (lf 3219847) (lf 1597573) (lf 1597573)) (node (lf 11745419399) (lf 900818891990007836) (lf 11745419399) (lf 11745419399)) (node (lf 8560226109437932765320) (lf 8781388844198808289288) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 1135039063399415980) (lf 8560136008302017871892) (lf 1135039063399415980) (lf 1135039063399415980))) (node (node (lf 1206988890263601156) (lf 131954482855966) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 131404458745999) (lf 1135039058096914462) (lf 131404458745999) (lf 131404458745999)) (node (lf 8043744303020015894674) (lf 7674512144379207122956) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 2056315) (lf 122056797306916) (lf 2056315) (lf 2056315))) (node (node (lf 10330428896601853558792) (lf 1008911878976176192) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 12953526453) (lf 9298276000423524368428) (lf 12953526453) (lf 12953526453)) (node (lf 1008927827197329564) (lf 8781587004781436207116) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 3383707) (lf 120959567364166) (lf 3383707) (lf 3383707))) (node (node (lf 10551960982613777367054) (lf 7822122132363240767512) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 8523358271) (lf 138554572865660) (lf 8523358271) (lf 8523358271)) (node (lf 1099008067021586596) (lf 8117414147233648443406) (lf 1099008067021586596) (lf 1099008067021586596)) (node (lf 3350935) (lf 8781695117560772362300) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1409392645) (lf 1008889888743620632) (lf 1409392645) (lf 1409392645)) (node (lf 89464347826477860678582308) (lf 963880281889751068) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 1925339) (lf 8560081958509419560968) (lf 1925339) (lf 1925339)) (node (lf 9372026984762365821102) (lf 129752305074196) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 1712271) (lf 131952670761000) (lf 1712271) (lf 1712271)) (node (lf 106114751783085) (lf 9150422822457658785832) (lf 106114751783085) (lf 106114751783085)) (node (lf 9003002017000365523092) (lf 6936714439023520940044) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 8389500989) (lf 8707709969688055742500) (lf 8389500989) (lf 8389500989))) (node (node (lf 102815008776339) (lf 136352865214584) (lf 102815008776339) (lf 102815008776339)) (node (lf 137451705696443) (lf 8264979113515059462196) (lf 137451705696443) (lf 137451705696443)) (node (lf 123710025162911) (lf 6936642382528994508814) (lf 123710025162911) (lf 123710025162911)) (node (lf 3326223) (lf 127558113624156) (lf 3326223) (lf 3326223))) (node (node (lf 15100797081) (lf 9297942723055982067736) (lf 15100797081) (lf 15100797081)) (node (lf 4362592305) (lf 1135043461646352504) (lf 4362592305) (lf 4362592305)) (node (lf 1071984270166999238) (lf 127552879132686) (lf 1071984270166999238) (lf 1071984270166999238)) (node (lf 3195211) (lf 8191345268403510935620) (lf 3195211) (lf 3195211)))) (node (node (node (lf 1006706695) (lf 783712101566103580) (lf 1006706695) (lf 1006706695)) (node (lf 59926672416805) (lf 9371954881531346681884) (lf 59926672416805) (lf 59926672416805)) (node (lf 14966989007) (lf 8117504215927661133832) (lf 14966989007) (lf 14966989007)) (node (lf 1007699) (lf 1261594) (lf 1007699) (lf 1007699))) (node (node (lf 14161240211) (lf 1135001673426501676) (lf 14161240211) (lf 14161240211)) (node (lf 11363464596172608667668) (lf 9298167911833444024360) (lf 11363464596172608667668) (lf 11363464596172608667668)) (node (lf 6376104027) (lf 127552744914956) (lf 6376104027) (lf 6376104027)) (node (lf 1139544861982818492) (lf 127554355527716) (lf 1139544861982818492) (lf 1139544861982818492))) (node (node (lf 51131384569869) (lf 131956428505155) (lf 51131384569869) (lf 51131384569869)) (node (lf 35738221977629) (lf 8265006138411358617658) (lf 35738221977629) (lf 35738221977629)) (node (lf 6510338141) (lf 90169483231246) (lf 6510338141) (lf 6510338141)) (node (lf 3522851) (lf 108863462883376) (lf 3522851) (lf 3522851))) (node (node (lf 1306097770557636643) (lf 1135039057694261272) (lf 1306097770557636643) (lf 1306097770557636643)) (node (lf 1728707) (lf 6051171642093026263048) (lf 1728707) (lf 1728707)) (node (lf 16175145161) (lf 84672327663636) (lf 16175145161) (lf 16175145161)) (node (lf 3195229) (lf 8707854103567829532742) (lf 3195229) (lf 3195229)))) (node (node (node (lf 1188972292462395396) (lf 1035935127148740636) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 846773498580074636) (lf 6862999530218191224862) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 14027448521) (lf 6936615359831718608908) (lf 14027448521) (lf 14027448521)) (node (lf 2040053) (lf 8117504225823265783834) (lf 2040053) (lf 2040053))) (node (node (lf 7822230218758660702340) (lf 1035935128759353396) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1515687) (lf 8265006130714777223212) (lf 1515687) (lf 1515687)) (node (lf 1810525) (lf 107761535320076) (lf 1810525) (lf 1810525)) (node (lf 8523817057) (lf 108864268189756) (lf 8523817057) (lf 8523817057))) (node (node (lf 12684861581) (lf 138554572365948) (lf 12684861581) (lf 12684861581)) (node (lf 106115557138589) (lf 1080987068756918336) (lf 106115557138589) (lf 106115557138589)) (node (lf 15638225093) (lf 120955809267726) (lf 15638225093) (lf 15638225093)) (node (lf 3506485) (lf 8560289146082511536176) (lf 3506485) (lf 3506485))) (node (node (lf 11342749829) (lf 8486258964412544385052) (lf 11342749829) (lf 11342749829)) (node (lf 127007083520135) (lf 8117233999950018412552) (lf 127007083520135) (lf 127007083520135)) (node (lf 16040943843) (lf 108861583835156) (lf 16040943843) (lf 16040943843)) (node (lf 3195245) (lf 130856648556636) (lf 3195245) (lf 3195245)))))) (node (node (node (node (node (lf 286725) (lf 3162479) (lf 130857453863016) (lf 286725)) (node (lf 1368103) (lf 7084324429206577840156) (lf 1368103) (lf 1368103)) (node (lf 8486466154191170060422) (lf 84671522357256) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 200118431989804) (lf 127553281785876) (lf 200118431989804) (lf 200118431989804))) (node (node (lf 13490135177) (lf 1135014318951071772) (lf 13490135177) (lf 13490135177)) (node (lf 1433647) (lf 9150422816960100646942) (lf 1433647) (lf 1433647)) (node (lf 16174948553) (lf 8117206980551277395980) (lf 16174948553) (lf 16174948553)) (node (lf 16980549813) (lf 127553684439066) (lf 16980549813) (lf 16980549813))) (node (node (lf 5838675991) (lf 878307492936286266) (lf 5838675991) (lf 5838675991)) (node (lf 104465954029718) (lf 1008916279237279788) (lf 104465954029718) (lf 104465954029718)) (node (lf 12839492374438441861204) (lf 108861046964236) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 8389402689) (lf 130854501072956) (lf 8389402689) (lf 8389402689))) (node (node (lf 121508719730837) (lf 1135043458626453624) (lf 121508719730837) (lf 121508719730837)) (node (lf 103915996946589) (lf 1135039060378615872) (lf 103915996946589) (lf 103915996946589)) (node (lf 16443613417) (lf 7231916388498450808846) (lf 16443613417) (lf 16443613417)) (node (lf 3473719) (lf 8560172059089269456956) (lf 3473719) (lf 3473719)))) (node (node (node (lf 1335435) (lf 3277185) (lf 1335435) (lf 1335435)) (node (lf 26940786663461) (lf 9297969746852769595420) (lf 26940786663461) (lf 26940786663461)) (node (lf 745551) (lf 114358336749576) (lf 745551) (lf 745551)) (node (lf 13503584176538181550126) (lf 8191237155624174780436) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 774704907278172292) (lf 1144001176099864606) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 8781505959783715618958) (lf 900814494748737576) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 121510330785989) (lf 8781316788803793485836) (lf 121510330785989) (lf 121510330785989)) (node (lf 17114833147) (lf 7305703376888051138596) (lf 17114833147) (lf 17114833147))) (node (node (lf 84122774184073) (lf 1116998270033264704) (lf 84122774184073) (lf 84122774184073)) (node (lf 16711688377) (lf 8265006131814288850990) (lf 16711688377) (lf 16711688377)) (node (lf 53332690034719) (lf 130851279847436) (lf 53332690034719) (lf 53332690034719)) (node (lf 3326217) (lf 120960238452816) (lf 3326217) (lf 3326217))) (node (node (lf 10671546511) (lf 9150287705672744402968) (lf 10671546511) (lf 10671546511)) (node (lf 12953575599) (lf 9298276022413756923988) (lf 12953575599) (lf 12953575599)) (node (lf 61029942616135) (lf 8117450176030667472910) (lf 61029942616135) (lf 61029942616135)) (node (lf 3178821) (lf 8781541999571487998020) (lf 3178821) (lf 3178821)))) (node (node (node (lf 4630814725) (lf 1116999920173121560) (lf 4630814725) (lf 4630814725)) (node (lf 101716168319113) (lf 1144024266984898588) (lf 101716168319113) (lf 101716168319113)) (node (lf 5436465223) (lf 7305793433487435923464) (lf 5436465223) (lf 5436465223)) (node (lf 132507192074449) (lf 8560289130689348747284) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 1450121) (lf 783720902490964012) (lf 1450121) (lf 1450121)) (node (lf 11879686313) (lf 9150449844055423057960) (lf 11879686313) (lf 11879686313)) (node (lf 1540282755446259734) (lf 8191093036038052151308) (lf 1540282755446259734) (lf 1540282755446259734)) (node (lf 139105067180221) (lf 8117450188125295378468) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 8043618172539877081226) (lf 131955624009812) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 35738222026805) (lf 1080969475765305396) (lf 35738222026805) (lf 35738222026805)) (node (lf 140202699612319) (lf 8191020979543525720078) (lf 140202699612319) (lf 140202699612319)) (node (lf 3424537) (lf 130856782774366) (lf 3424537) (lf 3424537))) (node (node (lf 12953297049) (lf 9150395792063801491480) (lf 12953297049) (lf 12953297049)) (node (lf 12953575613) (lf 6051162634893771505672) (lf 12953575613) (lf 12953575613)) (node (lf 66527500754985) (lf 8707854072781503954958) (lf 66527500754985) (lf 66527500754985)) (node (lf 3244369) (lf 8781695121958818873412) (lf 3244369) (lf 3244369)))) (node (node (node (lf 11208302727) (lf 878304192388087836) (lf 11208302727) (lf 11208302727)) (node (lf 59926403915789) (lf 1144046257217454108) (lf 59926403915789) (lf 59926403915789)) (node (lf 13893165199) (lf 122054918258696) (lf 13893165199) (lf 13893165199)) (node (lf 2056419) (lf 7674638252865355120666) (lf 2056419) (lf 2056419))) (node (node (lf 29138736029701) (lf 1008913530592428078) (lf 29138736029701) (lf 29138736029701)) (node (lf 103916265447573) (lf 9298275998224501112872) (lf 103916265447573) (lf 103916265447573)) (node (lf 104576584825608357357961242) (lf 8117360102938608271372) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 140204578824415) (lf 103365904662576) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 10537361549) (lf 1135030260728823904) (lf 10537361549) (lf 10537361549)) (node (lf 33538661785629) (lf 8486511182484352008250) (lf 33538661785629) (lf 33538661785629)) (node (lf 15101321425) (lf 7674584203072756809742) (lf 15101321425) (lf 15101321425)) (node (lf 3440941) (lf 114361021104176) (lf 3440941) (lf 3440941))) (node (node (lf 88253503491431971867082756) (lf 7895918118056491204636) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 178125514752004) (lf 78074452492296) (lf 178125514752004) (lf 178125514752004)) (node (lf 136905372803273) (lf 6493992585651732906004) (lf 136905372803273) (lf 136905372803273)) (node (lf 3318163) (lf 130855843250256) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 548871) (lf 3252619) (lf 548871) (lf 548871)) (node (lf 6912598055) (lf 6641611578635998052380) (lf 6912598055) (lf 6912598055)) (node (lf 110514274869385) (lf 8559982879317617229832) (lf 110514274869385) (lf 110514274869385)) (node (lf 16175177963) (lf 8117360107336654782484) (lf 16175177963) (lf 16175177963))) (node (node (lf 122891) (lf 837756401438113822) (lf 122891) (lf 122891)) (node (lf 61026049777679) (lf 8265096195010743402526) (lf 61026049777679) (lf 61026049777679)) (node (lf 6107619411) (lf 8781289767206029213708) (lf 6107619411) (lf 6107619411)) (node (lf 2039929) (lf 96768029491236) (lf 2039929) (lf 2039929))) (node (node (lf 14429642899) (lf 1116999922454822970) (lf 14429642899) (lf 14429642899)) (node (lf 3825639449) (lf 1080987067414741036) (lf 3825639449) (lf 3825639449)) (node (lf 12839492374438441811996) (lf 8707754992490189996044) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 3162371) (lf 120959433146436) (lf 3162371) (lf 3162371))) (node (node (lf 17044242358287) (lf 1144052856904466556) (lf 17044242358287) (lf 17044242358287)) (node (lf 9298023808194401697948) (lf 9372081002112122585152) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 16443580581) (lf 8191147080333092323342) (lf 16443580581) (lf 16443580581)) (node (lf 3391803) (lf 8560181066288524214332) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1597603) (lf 878287699444989976) (lf 1597603) (lf 1597603)) (node (lf 26940786647049) (lf 1080966175619760156) (lf 26940786647049) (lf 26940786647049)) (node (lf 12175328519692063621130) (lf 127552476479496) (lf 12175328519692063621130) (lf 12175328519692063621130)) (node (lf 140203907735759) (lf 8117504222524730900500) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 9961593105864873598986) (lf 837761898996252712) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 35737416622125) (lf 8264925063722461151272) (lf 35737416622125) (lf 35737416622125)) (node (lf 121510330671253) (lf 7674539165976971395084) (lf 121510330671253) (lf 121510330671253)) (node (lf 17114816747) (lf 8191147092427720228900) (lf 17114816747) (lf 17114816747))) (node (node (lf 101715094446217) (lf 1144019867797536832) (lf 101715094446217) (lf 101715094446217)) (node (lf 1414197357364871227) (lf 9150593962542034059310) (lf 1414197357364871227) (lf 1414197357364871227)) (node (lf 52232909938719) (lf 8560289126291302236172) (lf 52232909938719) (lf 52232909938719)) (node (lf 3260685) (lf 130855843250256) (lf 3260685) (lf 3260685))) (node (node (lf 14966841503) (lf 6641539518842936737816) (lf 14966841503) (lf 14966841503)) (node (lf 12819325087) (lf 1117024664016584800) (lf 12819325087) (lf 12819325087)) (node (lf 13208364209916567142438) (lf 8117459183229922230286) (lf 13208364209916567142438) (lf 13208364209916567142438)) (node (lf 3293509) (lf 8560226106682844512324) (lf 3293509) (lf 3293509)))) (node (node (node (lf 10000375941) (lf 711654512359882780) (lf 10000375941) (lf 10000375941)) (node (lf 8560081976655523119240) (lf 1080981568782778396) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 6375989319) (lf 8191237149027105013768) (lf 6375989319) (lf 6375989319)) (node (lf 1085498367919587536) (lf 6936714446720102334490) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 1204243) (lf 109962706640940) (lf 1204243) (lf 1204243)) (node (lf 12953460905) (lf 131954818482216) (lf 12953460905) (lf 12953460905)) (node (lf 122609976533143) (lf 103363488743436) (lf 122609976533143) (lf 122609976533143)) (node (lf 139104664395965) (lf 8117459195324550135844) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 51129237069845) (lf 1144030866671910996) (lf 51129237069845) (lf 51129237069845)) (node (lf 33539064504365) (lf 9298122882434240004148) (lf 33539064504365) (lf 33539064504365)) (node (lf 8265145767599913156766) (lf 84671925010446) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 3440925) (lf 8707709976285125509168) (lf 3440925) (lf 3440925))) (node (node (lf 1581209) (lf 9150422813661565763608) (lf 1581209) (lf 1581209)) (node (lf 12953559217) (lf 7231754255613330292744) (lf 12953559217) (lf 12953559217)) (node (lf 16175145191) (lf 8707908115977032499214) (lf 16175145191) (lf 16175145191)) (node (lf 3391829) (lf 120959567364166) (lf 3391829) (lf 3391829)))) (node (node (node (lf 13355835527) (lf 109964250284060) (lf 13355835527) (lf 13355835527)) (node (lf 130304007577765) (lf 7895981169550786134046) (lf 130304007577765) (lf 130304007577765)) (node (lf 8781650092566125265038) (lf 8191345235418162102280) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 2007157) (lf 8117414153830718210074) (lf 2007157) (lf 2007157))) (node (node (lf 83418980840614172431630340) (lf 1135014320159031342) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 134702322458773) (lf 7084360466799689891884) (lf 134702322458773) (lf 134702322458773)) (node (lf 14832853147) (lf 7305757406889440149516) (lf 14832853147) (lf 14832853147)) (node (lf 140204511707326) (lf 1441840) (lf 140204511707326) (lf 140204511707326))) (node (node (lf 103914386186389) (lf 1144037463741677664) (lf 103914386186389) (lf 103914386186389)) (node (lf 95509714830349899516968988) (lf 9371954898024021098554) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 6913024035) (lf 8707601871202370748430) (lf 6913024035) (lf 6913024035)) (node (lf 3178801) (lf 120958090969136) (lf 3178801) (lf 3178801))) (node (node (lf 10773132750418941878276) (lf 9371657643955939688476) (lf 10773132750418941878276) (lf 10773132750418941878276)) (node (lf 13490495621) (lf 8707502788712033533960) (lf 13490495621) (lf 13490495621)) (node (lf 7449976939) (lf 90169885884436) (lf 7449976939) (lf 7449976939)) (node (lf 3457383) (lf 8781641085360360095824) (lf 3457383) (lf 3457383))))) (node (node (node (node (lf 1138821) (lf 3506553) (lf 1138821) (lf 1138821)) (node (lf 15503532199) (lf 9297942725255005323292) (lf 15503532199) (lf 15503532199)) (node (lf 128106595131529) (lf 7231862342004387381256) (lf 128106595131529) (lf 128106595131529)) (node (lf 16175177901) (lf 7231970434992514236436) (lf 16175177901) (lf 16175177901))) (node (node (lf 1269899) (lf 1008893187278503966) (lf 1269899) (lf 1269899)) (node (lf 131404458762415) (lf 8486511167091189219358) (lf 131404458762415) (lf 131404458762415)) (node (lf 14698602707) (lf 6936642381429482881036) (lf 14698602707) (lf 14698602707)) (node (lf 16712106168) (lf 114360215797796) (lf 16712106168) (lf 16712106168))) (node (node (lf 1253401) (lf 109964250579008) (lf 1253401) (lf 1253401)) (node (lf 8120705081) (lf 1117024660526923820) (lf 8120705081) (lf 8120705081)) (node (lf 139103322218653) (lf 8191291194421656813580) (lf 139103322218653) (lf 139103322218653)) (node (lf 3318163) (lf 130855037943876) (lf 3318163) (lf 3318163))) (node (node (lf 52231030431759) (lf 6641530511643681980440) (lf 52231030431759) (lf 52231030431759)) (node (lf 4362592315) (lf 1135030264822464608) (lf 4362592315) (lf 4362592315)) (node (lf 15906414757) (lf 7231970431693979353102) (lf 15906414757) (lf 15906414757)) (node (lf 3277117) (lf 122058407919676) (lf 3277117) (lf 3277117)))) (node (node (node (lf 1409359877) (lf 878307490654584856) (lf 1409359877) (lf 1409359877)) (node (lf 31339370061833) (lf 1080969474154692636) (lf 31339370061833) (lf 31339370061833)) (node (lf 1695883) (lf 96766150443016) (lf 1695883) (lf 1695883)) (node (lf 140203773255855) (lf 120956211920916) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 1171593) (lf 1008898684836642856) (lf 1171593) (lf 1171593)) (node (lf 1369129474381430828) (lf 900822191330246696) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 990909030104334484) (lf 8781343810401557757964) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 9372081034554964132026) (lf 7305757420083579682852) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 32437673615379) (lf 123158725681248) (lf 32437673615379) (lf 32437673615379)) (node (lf 138001394393243) (lf 1144046258425413678) (lf 138001394393243) (lf 138001394393243)) (node (lf 123710025195735) (lf 6051198666989325418510) (lf 123710025195735) (lf 123710025195735)) (node (lf 3211535) (lf 1933420) (lf 3211535) (lf 3211535))) (node (node (lf 15100797085) (lf 9150296712871999160344) (lf 15100797085) (lf 15100797085)) (node (lf 17114325151) (lf 9372063005305799114848) (lf 17114325151) (lf 17114325151)) (node (lf 128108608413863) (lf 8117504219226196017166) (lf 128108608413863) (lf 128108608413863)) (node (lf 3227975) (lf 127556503011396) (lf 3227975) (lf 3227975)))) (node (node (node (lf 13221666949) (lf 878296495806578716) (lf 13221666949) (lf 13221666949)) (node (lf 1417261) (lf 1080987066340999196) (lf 1417261) (lf 1417261)) (node (lf 6375989263) (lf 8117459179931387346952) (lf 6375989263) (lf 6375989263)) (node (lf 1085497268139327664) (lf 107762474844186) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 14161191059) (lf 131954482970668) (lf 14161191059) (lf 14161191059)) (node (lf 1482805) (lf 9298113868637915480104) (lf 1482805) (lf 1482805)) (node (lf 122060220711062) (lf 1146892) (lf 122060220711062) (lf 122060220711062)) (node (lf 1139548161054572732) (lf 8707800041680603316260) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 33537050976269) (lf 1144031966183538774) (lf 33537050976269) (lf 33537050976269)) (node (lf 68723570860077) (lf 9298167918430513791028) (lf 68723570860077) (lf 68723570860077)) (node (lf 9371950412022486253726) (lf 7305604285601620901902) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 3440927) (lf 8117450194722365145136) (lf 3440927) (lf 3440927))) (node (node (lf 1008911880251736216) (lf 9150593950447406153752) (lf 1008911880251736216) (lf 1008911880251736216)) (node (lf 581699) (lf 8190984947447971807240) (lf 581699) (lf 581699)) (node (lf 132506789404841) (lf 6936669407425293664276) (lf 132506789404841) (lf 132506789404841)) (node (lf 3490135) (lf 130855172161606) (lf 3490135) (lf 3490135)))) (node (node (node (lf 22541666164741) (lf 1008892087766876188) (lf 22541666164741) (lf 22541666164741)) (node (lf 130304812884133) (lf 7895990176750040891422) (lf 130304812884133) (lf 130304812884133)) (node (lf 22549241934) (lf 8781713103371979554824) (lf 22549241934) (lf 22549241934)) (node (lf 8389566517) (lf 8560172040397571784730) (lf 8389566517) (lf 8389566517))) (node (node (lf 6641530511650192507012) (lf 954870335466537012) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1098981675319459988) (lf 7084387488397454164012) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 14698569883) (lf 8707709956493916209164) (lf 14698569883) (lf 14698569883)) (node (lf 8523849849) (lf 129754184122416) (lf 8523849849) (lf 8523849849))) (node (node (lf 10537312397) (lf 1135033563021803622) (lf 10537312397) (lf 10537312397)) (node (lf 139100906021045) (lf 9298276008120105762874) (lf 139100906021045) (lf 139100906021045)) (node (lf 15504007331) (lf 108861181181966) (lf 15504007331) (lf 15504007331)) (node (lf 3375413) (lf 130853695766576) (lf 3375413) (lf 3375413))) (node (node (lf 99517413531813) (lf 900812294920142876) (lf 99517413531813) (lf 99517413531813)) (node (lf 12027736546106338197510) (lf 7305577260705321746440) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16040960235) (lf 96766955749396) (lf 16040960235) (lf 16040960235)) (node (lf 3441003) (lf 122060555403356) (lf 3441003) (lf 3441003))))) (node (node (node (node (lf 1138823) (lf 3375485) (lf 1138823) (lf 1138823)) (node (lf 15503581351) (lf 8264952078723155656732) (lf 15503581351) (lf 15503581351)) (node (lf 1044945627757707400) (lf 96766150443016) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 1957999) (lf 8781496937186935144468) (lf 1957999) (lf 1957999))) (node (node (lf 1206988891270258698) (lf 1116979578335592478) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 855780697969049742) (lf 1144046257351671838) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 1744981) (lf 81373255860236) (lf 1744981) (lf 1744981)) (node (lf 8389615707) (lf 127554355527716) (lf 8389615707) (lf 8389615707))) (node (node (lf 1261038683667218452) (lf 1008913531800387648) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 12416622761) (lf 9372062976718496792620) (lf 12416622761) (lf 12416622761)) (node (lf 1135030266232520860) (lf 120955675049996) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 3178761) (lf 122059079008326) (lf 3178761) (lf 3178761))) (node (node (lf 10671579287) (lf 7895909108658213191704) (lf 10671579287) (lf 10671579287)) (node (lf 4228341807) (lf 139654084493438) (lf 4228341807) (lf 4228341807)) (node (lf 1062977070576468132) (lf 8560136005003482988558) (lf 1062977070576468132) (lf 1062977070576468132)) (node (lf 3408193) (lf 108864805060676) (lf 3408193) (lf 3408193)))) (node (node (node (lf 2483134469) (lf 1008913529116033048) (lf 2483134469) (lf 2483134469)) (node (lf 97318121824421) (lf 1008916278163537948) (lf 97318121824421) (lf 97318121824421)) (node (lf 1794187) (lf 8707655911099364409352) (lf 1794187) (lf 1794187)) (node (lf 9372022478413690945710) (lf 130851816718356) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 14027202703) (lf 131954482937896) (lf 14027202703) (lf 14027202703)) (node (lf 106114751783081) (lf 9297996775047603634216) (lf 106114751783081) (lf 106114751783081)) (node (lf 1098999269653250196) (lf 7231862344203410636812) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 8389369917) (lf 8781496945983028166692) (lf 8389369917) (lf 8389369917))) (node (node (lf 6862900449933387776138) (lf 138551888470140) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 1126004373065261210) (lf 1080966177230372916) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 140202833862863) (lf 7231790287708884205582) (lf 140202833862863) (lf 140202833862863)) (node (lf 3195157) (lf 129757136912476) (lf 3195157) (lf 3195157))) (node (node (lf 1581215) (lf 6862999526919656341528) (lf 1581215) (lf 1581215)) (node (lf 35738222010417) (lf 1144050660901109880) (lf 35738222010417) (lf 35738222010417)) (node (lf 1071984270166999206) (lf 129751902421006) (lf 1071984270166999206) (lf 1071984270166999206)) (node (lf 3260747) (lf 8560280149878373056580) (lf 3260747) (lf 3260747)))) (node (node (node (lf 4764803079) (lf 878297595318222876) (lf 4764803079) (lf 4764803079)) (node (lf 33538393350157) (lf 9150620974244193681436) (lf 33538393350157) (lf 33538393350157)) (node (lf 16040730831) (lf 8191291192222633558024) (lf 16040730831) (lf 16040730831)) (node (lf 811091) (lf 120956614574106) (lf 811091) (lf 811091))) (node (node (lf 945840594210685075) (lf 1144021519279570988) (lf 945840594210685075) (lf 945840594210685075)) (node (lf 11363716799950966136868) (lf 9371954888128416448552) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 6241869907) (lf 129751768203276) (lf 6241869907) (lf 6241869907)) (node (lf 2089087) (lf 129753378816036) (lf 2089087) (lf 2089087))) (node (node (lf 10478164998020038606868) (lf 131956429316192) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 68723839311925) (lf 1080969476167958586) (lf 68723839311925) (lf 68723839311925)) (node (lf 6510338129) (lf 6493992582353198022670) (lf 6510338129) (lf 6510338129)) (node (lf 3195173) (lf 8117459201921619902512) (lf 3195173) (lf 3195173))) (node (node (lf 11208532131) (lf 1144046256949018648) (lf 11208532131) (lf 11208532131)) (node (lf 1859779) (lf 78074452492296) (lf 1859779) (lf 1859779)) (node (lf 16175145129) (lf 8117261028144852451348) (lf 16175145129) (lf 16175145129)) (node (lf 3277149) (lf 8560289158177139441734) (lf 3277149) (lf 3277149)))) (node (node (node (lf 1188972293469052934) (lf 131951865454620) (lf 1188972293469052934) (lf 1188972293469052934)) (node (lf 1062952877965025444) (lf 8264952079822667284510) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 15101206735) (lf 7231763265011608305676) (lf 15101206735) (lf 15101206735)) (node (lf 16712114389) (lf 8191291202118238208026) (lf 16712114389) (lf 16712114389))) (node (node (lf 7822230220957683957892) (lf 131954483036212) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1515671) (lf 1080969475228434476) (lf 1515671) (lf 1515671)) (node (lf 68725987057749) (lf 8117450174931155845132) (lf 68725987057749) (lf 68725987057749)) (node (lf 8523817025) (lf 1540156) (lf 8523817025) (lf 8523817025))) (node (node (lf 14832345229) (lf 138554572824700) (lf 14832345229) (lf 14832345229)) (node (lf 139101174472885) (lf 9150593972437638709312) (lf 139101174472885) (lf 139101174472885)) (node (lf 15638225061) (lf 122055320911886) (lf 15638225061) (lf 15638225061)) (node (lf 3522869) (lf 8781650074967428808752) (lf 3522869) (lf 3522869))) (node (node (lf 12148121765) (lf 1080956280014962716) (lf 12148121765) (lf 12148121765)) (node (lf 127008023109831) (lf 8191020976244990836744) (lf 127008023109831) (lf 127008023109831)) (node (lf 16846282987) (lf 114359142055956) (lf 16846282987) (lf 16846282987)) (node (lf 3244397) (lf 127558247841886) (lf 3244397) (lf 3244397)))))) (node (node (node (node (node (lf 90119) (lf 3285391) (lf 130857722298476) (lf 90119)) (node (lf 3154452519) (lf 8264916049926136627228) (lf 3154452519) (lf 3154452519)) (node (lf 8486466157489704943750) (lf 7305604282303086018568) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1639378441399517228) (lf 129752305074196) (lf 1639378441399517228) (lf 1639378441399517228))) (node (node (lf 13490266249) (lf 756691608145297438) (lf 13490266249) (lf 13490266249)) (node (lf 26941189316623) (lf 9297996769550045495326) (lf 26941189316623) (lf 26941189316623)) (node (lf 16175079633) (lf 8190993956846249820172) (lf 16175079633) (lf 16175079633)) (node (lf 2007253) (lf 129752707727386) (lf 2007253) (lf 2007253))) (node (node (lf 5838725143) (lf 1008913531397734458) (lf 5838725143) (lf 5838725143)) (node (lf 1515577) (lf 131954818514988) (lf 1515577) (lf 1515577)) (node (lf 12839366271999406669852) (lf 8117459182130410602508) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 8120967233) (lf 108864805060676) (lf 8120967233) (lf 8120967233))) (node (node (lf 121508719730829) (lf 1144050654123114616) (lf 121508719730829) (lf 121508719730829)) (node (lf 139100905971885) (lf 1144046259633373248) (lf 139100905971885) (lf 139100905971885)) (node (lf 15906709701) (lf 7305703364793423233038) (lf 15906709701) (lf 15906709701)) (node (lf 3506487) (lf 8781532987974186729532) (lf 3506487) (lf 3506487)))) (node (node (node (lf 1597579) (lf 3309953) (lf 1597579) (lf 1597579)) (node (lf 22542605918217) (lf 7084387479601361141788) (lf 22542605918217) (lf 22542605918217)) (node (lf 876623) (lf 1114120) (lf 876623) (lf 876623)) (node (lf 140203907735787) (lf 8560172037099036901396) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 1171471) (lf 1144021518340046878) (lf 1171471) (lf 1171471)) (node (lf 1071961176664227982) (lf 8264916056523206393896) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 121510330785941) (lf 6936669403027247153164) (lf 121510330785941) (lf 121510330785941)) (node (lf 16980599019) (lf 7674638258362913259556) (lf 16980599019) (lf 16980599019))) (node (node (lf 10268893321) (lf 1116999922857476160) (lf 10268893321) (lf 10268893321)) (node (lf 16711622825) (lf 1080969475362652206) (lf 16711622825) (lf 16711622825)) (node (lf 69825498701911) (lf 8191345237617185357836) (lf 69825498701911) (lf 69825498701911)) (node (lf 3178765) (lf 122059750096976) (lf 3178765) (lf 3178765))) (node (node (lf 14966579351) (lf 9297861658262689251352) (lf 14966579351) (lf 14966579351)) (node (lf 12953575583) (lf 1080987070233313366) (lf 12953575583) (lf 12953575583)) (node (lf 57731273252903) (lf 8191237152325639897102) (lf 57731273252903) (lf 57731273252903)) (node (lf 3195205) (lf 114362363281476) (lf 3195205) (lf 3195205)))) (node (node (node (lf 10000343173) (lf 1134990678310223896) (lf 10000343173) (lf 10000343173)) (node (lf 128104447385737) (lf 8265096193911231774748) (lf 128104447385737) (lf 128104447385737)) (node (lf 6376005711) (lf 7674728314962298044424) (lf 6376005711) (lf 6376005711)) (node (lf 132507192074417) (lf 8781713109969049321492) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 1712265) (lf 837764098019508268) (lf 1712265) (lf 1712265)) (node (lf 12953460909) (lf 9371810772940340330536) (lf 12953460909) (lf 12953460909)) (node (lf 122609976631495) (lf 8707601870102859120652) (lf 122609976631495) (lf 122609976631495)) (node (lf 139105067049149) (lf 8191237164420267802660) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 1286173) (lf 1117009268907638868) (lf 1286173) (lf 1286173)) (node (lf 35738222026797) (lf 9298023803242437673012) (lf 35738222026797) (lf 35738222026797)) (node (lf 140202699579599) (lf 8559955861018387841038) (lf 140202699579599) (lf 140202699579599)) (node (lf 3490073) (lf 130857453863016) (lf 3490073) (lf 3490073))) (node (node (lf 15100780697) (lf 9297969744653746339864) (lf 15100780697) (lf 15100780697)) (node (lf 12953575601) (lf 76974940848136) (lf 12953575601) (lf 12953575601)) (node (lf 197919140266024) (lf 8781641049076476379150) (lf 197919140266024) (lf 197919140266024)) (node (lf 3260753) (lf 8781713136357328388164) (lf 3260753) (lf 3260753)))) (node (node (node (lf 13355786375) (lf 864776899690758172) (lf 13355786375) (lf 13355786375)) (node (lf 59927477723149) (lf 9298275991627431346204) (lf 59927477723149) (lf 59927477723149)) (node (lf 16040845519) (lf 127552476479496) (lf 16040845519) (lf 16040845519)) (node (lf 2056403) (lf 96767358402586) (lf 2056403) (lf 2056403))) (node (node (lf 46732801155093) (lf 131953073414190) (lf 46732801155093) (lf 46732801155093)) (node (lf 101716973625493) (lf 9372080988917983051816) (lf 101716973625493) (lf 101716973625493)) (node (lf 14967087323) (lf 8191147079233580695564) (lf 14967087323) (lf 14967087323)) (node (lf 140204578824383) (lf 107763951239216) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 12684861595) (lf 1135030259721961539) (lf 12684861595) (lf 12684861595)) (node (lf 68723570810925) (lf 1080987068354265146) (lf 68723570810925) (lf 68723570810925)) (node (lf 15101305041) (lf 90169483231246) (lf 15101305041) (lf 15101305041)) (node (lf 3440943) (lf 8117504237917893689392) (lf 3440943) (lf 3440943))) (node (node (lf 10773132750418941878306) (lf 8264852999531353325596) (lf 10773132750418941878306) (lf 10773132750418941878306)) (node (lf 1459212463387459588) (lf 8117206978352254140424) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 136905372803241) (lf 7231862348601457147924) (lf 136905372803241) (lf 136905372803241)) (node (lf 3514795) (lf 8191345275000580702288) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 286739) (lf 3375481) (lf 286739) (lf 286739)) (node (lf 6912532487) (lf 7822203199355556839452) (lf 6912532487) (lf 6912532487)) (node (lf 128107132035271) (lf 90169080578056) (lf 128107132035271) (lf 128107132035271)) (node (lf 16980484331) (lf 8191147083631627206676) (lf 16980484331) (lf 16980484331))) (node (node (lf 221195) (lf 864777999202385950) (lf 221195) (lf 221195)) (node (lf 61027123585039) (lf 8265105202209998159902) (lf 61027123585039) (lf 61027123585039)) (node (lf 14430150867) (lf 5682263784414951669772) (lf 14430150867) (lf 14430150867)) (node (lf 1693419988130267192) (lf 103365099356196) (lf 1693419988130267192) (lf 1693419988130267192))) (node (node (lf 14429708439) (lf 1135009370007896122) (lf 14429708439) (lf 14429708439)) (node (lf 8120639541) (lf 9150593961442522431532) (lf 8120639541) (lf 8120639541)) (node (lf 139103322218715) (lf 8781541968785162420236) (lf 139103322218715) (lf 139103322218715)) (node (lf 3195139) (lf 122058944790596) (lf 3195139) (lf 3195139))) (node (node (lf 34636696870927) (lf 5829873772398985314328) (lf 34636696870927) (lf 34636696870927)) (node (lf 9298023808194401632412) (lf 1008922878186094676) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 15637979301) (lf 8560081961807954444302) (lf 15637979301) (lf 15637979301)) (node (lf 3440955) (lf 8781541995173441486908) (lf 3440955) (lf 3440955)))) (node (node (node (lf 7158066364012550996100) (lf 711652313336627224) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 57727649128485) (lf 9150422815860589019164) (lf 57727649128485) (lf 57727649128485)) (node (lf 1695939) (lf 129751499767816) (lf 1695939) (lf 1695939)) (node (lf 140203907735727) (lf 8191291198819703324692) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 11745353871) (lf 864783496760524840) (lf 11745353871) (lf 11745353871)) (node (lf 35737416622121) (lf 1080959579355201576) (lf 35737416622121) (lf 35737416622121)) (node (lf 134705007206549) (lf 84671790792716) (lf 134705007206549) (lf 134705007206549)) (node (lf 17114816731) (lf 8707655926492527198244) (lf 17114816731) (lf 17114816731))) (node (node (lf 12416393353) (lf 1144021520621748288) (lf 12416393353) (lf 12416393353)) (node (lf 11585104751533025091610) (lf 9298167915131978907694) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 69825364418591) (lf 8781650055176219508748) (lf 69825364418591) (lf 69825364418591)) (node (lf 3293453) (lf 1802332) (lf 3293453) (lf 3293453))) (node (node (lf 122608365592719) (lf 6862900447727854010392) (lf 122608365592719) (lf 122608365592719)) (node (lf 17114325179) (lf 1135039062526099552) (lf 17114325179) (lf 17114325179)) (node (lf 128108608643271) (lf 8191246159524894654478) (lf 128108608643271) (lf 128108608643271)) (node (lf 3342661) (lf 8707800059272789360708) (lf 3342661) (lf 3342661)))) (node (node (node (lf 11074117765) (lf 878288799225069596) (lf 11074117765) (lf 11074117765)) (node (lf 8560118005452542083208) (lf 9298122869240100470812) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 7449731143) (lf 8560172030501967134728) (lf 7449731143) (lf 7449731143)) (node (lf 1085498367919587504) (lf 7231862351899992031258) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 1812111379) (lf 1008900883859898412) (lf 1812111379) (lf 1812111379)) (node (lf 132504104607913) (lf 1135017068535447592) (lf 132504104607913) (lf 132504104607913)) (node (lf 122060220809414) (lf 107761535320076) (lf 122060220809414) (lf 122060220809414)) (node (lf 139104127525053) (lf 8707755005684329529380) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 33537051025421) (lf 1008923977362178134) (lf 33537051025421) (lf 33537051025421)) (node (lf 33539064504349) (lf 8486511179185817124916) (lf 33539064504349) (lf 33539064504349)) (node (lf 9371954918371161194654) (lf 6493947546356924235790) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 3490077) (lf 7305793455477668479024) (lf 3490077) (lf 3490077))) (node (node (lf 1843353) (lf 9297996766251510611992) (lf 1843353) (lf 1843353)) (node (lf 12953526449) (lf 7674476113383164837896) (lf 12953526449) (lf 12953526449)) (node (lf 16712016103) (lf 8781695092272004923406) (lf 16712016103) (lf 16712016103)) (node (lf 3359063) (lf 122059079008326) (lf 3359063) (lf 3359063)))) (node (node (node (lf 13355901063) (lf 954848892238331932) (lf 13355901063) (lf 13355901063)) (node (lf 130304812916909) (lf 8264916051025648255006) (lf 130304812916909) (lf 130304812916909)) (node (lf 1712209) (lf 8560280116893024223240) (lf 1712209) (lf 1712209)) (node (lf 8121131093) (lf 8560136011600552755226) (lf 8121131093) (lf 8121131093))) (node (node (lf 99516339626131) (lf 878304193998700596) (lf 99516339626131) (lf 99516339626131)) (node (lf 1098981675520925860) (lf 8264952087519248678956) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 14967070931) (lf 103363488743436) (lf 14967070931) (lf 14967070931)) (node (lf 140204511576254) (lf 120958090969136) (lf 140204511576254) (lf 140204511576254))) (node (node (lf 121506572230805) (lf 131956831969382) (lf 121506572230805) (lf 121506572230805)) (node (lf 106115557187765) (lf 9150620990736868098106) (lf 106115557187765) (lf 106115557187765)) (node (lf 1892579) (lf 96766553096206) (lf 1892579) (lf 1892579)) (node (lf 3211569) (lf 122057602613296) (lf 3211569) (lf 3211569))) (node (node (lf 11342749859) (lf 6346436651858344083484) (lf 11342749859) (lf 11342749859)) (node (lf 954873085387358340) (lf 5682263782215928414216) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 7315742819) (lf 8191093040436098662420) (lf 7315742819) (lf 7315742819)) (node (lf 3506535) (lf 8560289163674697580624) (lf 3506535) (lf 3506535))))) (node (node (node (node (lf 1204357) (lf 3539321) (lf 1204357) (lf 1204357)) (node (lf 11745419427) (lf 6862999529118679597084) (lf 11745419427) (lf 11745419427)) (node (lf 1044949476249747652) (lf 90169080578056) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 139104396091565) (lf 103364025614356) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 1155085) (lf 1008913529518686238) (lf 1155085) (lf 1155085)) (node (lf 131403519221903) (lf 1080987066475216926) (lf 131403519221903) (lf 131403519221903)) (node (lf 14430134419) (lf 7231790286609372577804) (lf 14430134419) (lf 14430134419)) (node (lf 136905574121656) (lf 1343524) (lf 136905574121656) (lf 136905574121656))) (node (node (lf 13745439023113) (lf 954870336271843392) (lf 13745439023113) (lf 13745439023113)) (node (lf 3825541145) (lf 1135039059036438572) (lf 3825541145) (lf 3825541145)) (node (lf 139103053717661) (lf 8560226075896518934540) (lf 139103053717661) (lf 139103053717661)) (node (lf 3514795) (lf 114362497499206) (lf 3514795) (lf 3514795))) (node (node (lf 10551816850382935736334) (lf 6862891440528599253016) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 4362592303) (lf 131956832010342) (lf 4362592303) (lf 4362592303)) (node (lf 16443285669) (lf 7305757407988951777294) (lf 16443285669) (lf 16443285669)) (node (lf 3309885) (lf 129754989428796) (lf 3309885) (lf 3309885)))) (node (node (node (lf 2483101701) (lf 109964250251288) (lf 2483101701) (lf 2483101701)) (node (lf 57727649128457) (lf 9298023790048298139676) (lf 57727649128457) (lf 57727649128457)) (node (lf 1794243) (lf 8117360100739585015816) (lf 1794243) (lf 1794243)) (node (lf 9372026984762366017742) (lf 122055723565076) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 11879440521) (lf 1008913530189774888) (lf 11879440521) (lf 11879440521)) (node (lf 1369129474381430824) (lf 8264979106917989695528) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 1098999269653364884) (lf 90169349013516) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 2072701) (lf 103365099356196) (lf 2072701) (lf 2072701))) (node (node (lf 85232590831888008332066826) (lf 16107765899) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 138001528610971) (lf 7084387492795500675124) (lf 138001528610971) (lf 138001528610971)) (node (lf 140202833862875) (lf 81373390077966) (lf 140202833862875) (lf 140202833862875)) (node (lf 3244303) (lf 1949806) (lf 3244303) (lf 3244303))) (node (node (lf 1302681) (lf 9297870665461944008728) (lf 1302681) (lf 1302681)) (node (lf 9371810785588751483038) (lf 9372081019704308629600) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 131407143526599) (lf 120955809267726) (lf 131407143526599) (lf 131407143526599)) (node (lf 3342663) (lf 129755526299716) (lf 3342663) (lf 3342663)))) (node (node (node (lf 13221798021) (lf 783712100156669963) (lf 13221798021) (lf 13221798021)) (node (lf 33538393350181) (lf 9150593952646429409308) (lf 33538393350181) (lf 33538393350181)) (node (lf 7449731087) (lf 8191246156226359771144) (lf 7449731087) (lf 7449731087)) (node (lf 958547) (lf 108861986488346) (lf 958547) (lf 958547))) (node (node (lf 10403111059) (lf 1116987274916986924) (lf 10403111059) (lf 10403111059)) (node (lf 31339638464533) (lf 1080987067146305576) (lf 31339638464533) (lf 31339638464533)) (node (lf 999917328870719638) (lf 120955675049996) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 1139548160517701820) (lf 120957285662756) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 51129237020685) (lf 1035951072684589152) (lf 51129237020685) (lf 51129237020685)) (node (lf 68723570860061) (lf 1135039059573309492) (lf 68723570860061) (lf 68723570860061)) (node (lf 1843297) (lf 8117261024846317568014) (lf 1843297) (lf 1843297)) (node (lf 3490079) (lf 8191237171017337569328) (lf 3490079) (lf 3490079))) (node (node (lf 2617548835) (lf 9298167903037351002136) (lf 2617548835) (lf 2617548835)) (node (lf 1614019) (lf 8559919828922833928200) (lf 1614019) (lf 1614019)) (node (lf 136904835915977) (lf 7231817312605183361044) (lf 136904835915977) (lf 136904835915977)) (node (lf 3539287) (lf 8191345269503022563398) (lf 3539287) (lf 3539287)))) (node (node (node (lf 9740061028098481635332) (lf 1008913529384468508) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 130303739076749) (lf 8264925058224903012382) (lf 130303739076749) (lf 130303739076749)) (node (lf 184724396580942) (lf 6051171644292049518604) (lf 184724396580942) (lf 184724396580942)) (node (lf 7852433461) (lf 108861986488346) (lf 7852433461) (lf 7852433461))) (node (node (lf 7822122132367603810436) (lf 1008905281906409524) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1396149973103722518) (lf 1080966176693501996) (lf 1396149973103722518) (lf 1396149973103722518)) (node (lf 16846119067) (lf 7305793435686459179020) (lf 16846119067) (lf 16846119067)) (node (lf 8523849825) (lf 130853695766576) (lf 8523849825) (lf 8523849825))) (node (node (lf 12684861589) (lf 136355549110392) (lf 12684861589) (lf 12684861589)) (node (lf 139100906021037) (lf 1008916280579457088) (lf 139100906021037) (lf 139100906021037)) (node (lf 15772442787) (lf 114358739402766) (lf 15772442787) (lf 15772442787)) (node (lf 3391797) (lf 8191345257408394657840) (lf 3391797) (lf 3391797))) (node (node (lf 11611218085) (lf 7822176177757792567324) (lf 11611218085) (lf 11611218085)) (node (lf 98531217821735768159698950) (lf 7674512142180183867400) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15906726115) (lf 103364025614356) (lf 15906726115) (lf 15906726115)) (node (lf 3539307) (lf 127558113624156) (lf 3539307) (lf 3539307))))) (node (node (node (node (lf 1204359) (lf 3416479) (lf 1204359) (lf 1204359)) (node (lf 15503515783) (lf 8486313007608072929308) (lf 15503515783) (lf 15503515783)) (node (lf 1044949476249747592) (lf 103363220307976) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 61030076833839) (lf 7674728321559367811092) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 9887652997285959254020) (lf 1116999920575774750) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 1071961176731410598) (lf 6641602578033813061672) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 51132995510293) (lf 8117234002149041668108) (lf 51132995510293) (lf 51132995510293)) (node (lf 8389615675) (lf 129753378816036) (lf 8389615675) (lf 8389615675))) (node (node (lf 10330428896601853558792) (lf 1035935129564659776) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 12416622745) (lf 9372080991117006307372) (lf 12416622745) (lf 12416622745)) (node (lf 1135028616763703452) (lf 122055186694156) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 3211529) (lf 127556637229126) (lf 3211529) (lf 3211529))) (node (node (lf 10671579279) (lf 8264843990133075312664) (lf 10671579279) (lf 10671579279)) (node (lf 4228341791) (lf 1080987070099095636) (lf 4228341791) (lf 4228341791)) (node (lf 1099005867595432100) (lf 8781496933888400261134) (lf 1099005867595432100) (lf 1099005867595432100)) (node (lf 3440961) (lf 8117459212916736180292) (lf 3440961) (lf 3440961)))) (node (node (node (lf 4630618117) (lf 1035935126880305176) (lf 4630618117) (lf 4630618117)) (node (lf 92919941079177) (lf 131954818383900) (lf 92919941079177) (lf 92919941079177)) (node (lf 1925259) (lf 7231970428395444469768) (lf 1925259) (lf 1925259)) (node (lf 132507192107241) (lf 8191345242015231868948) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1155209) (lf 1116999921246863400) (lf 1155209) (lf 1155209)) (node (lf 132503030849705) (lf 900825489865179176) (lf 132503030849705) (lf 132503030849705)) (node (lf 1761367) (lf 7305649320498383061004) (lf 1761367) (lf 1761367)) (node (lf 68726792364093) (lf 7305793448880598712356) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 8043492070650799079562) (lf 139651400097918) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 137451571470490) (lf 9150422829054728552500) (lf 137451571470490) (lf 137451571470490)) (node (lf 140202833862815) (lf 7305577264003856629774) (lf 140202833862815) (lf 140202833862815)) (node (lf 3277077) (lf 130856648556636) (lf 3277077) (lf 3277077))) (node (node (lf 1843359) (lf 900818891721572376) (lf 1843359) (lf 1843359)) (node (lf 4362575921) (lf 1144052859924365436) (lf 4362575921) (lf 4362575921)) (node (lf 1044962122311188646) (lf 130851414065166) (lf 1044962122311188646) (lf 1044962122311188646)) (node (lf 3342667) (lf 8781641078763290329156) (lf 3342667) (lf 3342667)))) (node (node (node (lf 2617368583) (lf 810733704162213916) (lf 2617368583) (lf 2617368583)) (node (lf 59927477755949) (lf 9298194926834138529820) (lf 59927477755949) (lf 59927477755949)) (node (lf 14027448463) (lf 8707800026287440527368) (lf 14027448463) (lf 14027448463)) (node (lf 2056437) (lf 127553684439066) (lf 2056437) (lf 2056437))) (node (node (lf 1220629) (lf 864786795295408174) (lf 1220629) (lf 1220629)) (node (lf 11363716799950966136852) (lf 1117024660258488360) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 6241869851) (lf 130851279847436) (lf 6241869851) (lf 6241869851)) (node (lf 8523833439) (lf 130852890460196) (lf 8523833439) (lf 8523833439))) (node (node (lf 10478164998020038606860) (lf 1117015862219309152) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 35738221912093) (lf 9298023806540972556346) (lf 35738221912093) (lf 35738221912093)) (node (lf 6510321745) (lf 6936714440123032567822) (lf 6510321745) (lf 6510321745)) (node (lf 3227941) (lf 8191246178216592326704) (lf 3227941) (lf 3227941))) (node (node (lf 15235080355) (lf 6420178592157042720796) (lf 15235080355) (lf 15235080355)) (node (lf 1613893) (lf 6493893499862860808200) (lf 1613893) (lf 1613893)) (node (lf 16712016073) (lf 8559982885914686996500) (lf 16712016073) (lf 16712016073)) (node (lf 3342685) (lf 120960238452816) (lf 3342685) (lf 3342685)))) (node (node (node (lf 1188972293469052932) (lf 1116978478823964700) (lf 1188972293469052932) (lf 1188972293469052932)) (node (lf 1062946280693858444) (lf 9150395795362336374814) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 16174948559) (lf 7305550241306580729868) (lf 16174948559) (lf 16174948559)) (node (lf 16712114357) (lf 8707800036183045177370) (lf 16712114357) (lf 16712114357))) (node (node (lf 7822230220957885309060) (lf 1116999922052169780) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 1564839) (lf 9150449846254446313516) (lf 1564839) (lf 1564839)) (node (lf 53332555767837) (lf 8191237151226128269324) (lf 53332555767837) (lf 53332555767837)) (node (lf 8523620417) (lf 120958896275516) (lf 8523620417) (lf 8523620417))) (node (node (lf 14832607389) (lf 139654083993726) (lf 14832607389) (lf 14832607389)) (node (lf 106115557073053) (lf 9298167925027583557696) (lf 106115557073053) (lf 106115557073053)) (node (lf 15906660549) (lf 127552879132686) (lf 15906660549) (lf 15906660549)) (node (lf 3359031) (lf 7305793462074738245692) (lf 3359031) (lf 3359031))) (node (node (lf 11611185285) (lf 9297915703657241051164) (lf 11611185285) (lf 11611185285)) (node (lf 8486466157489772093634) (lf 8559955857719852957704) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 1126030764565946594) (lf 1212436) (lf 1126030764565946594) (lf 1126030764565946594)) (node (lf 3260781) (lf 129757271130206) (lf 3260781) (lf 3260781)))))) (node (node (node (node (node (lf 155655) (lf 3309935) (lf 8560289170271767347292) (lf 155655)) (node (lf 6912548903) (lf 1080958479038251036) (lf 6912548903) (lf 6912548903)) (node (lf 114912455614661) (lf 7674539163777948139528) (lf 114912455614661) (lf 114912455614661)) (node (lf 1639378441399517228) (lf 130851816718356) (lf 1639378441399517228) (lf 1639378441399517228))) (node (node (lf 7379454317793297612932) (lf 774706006654812190) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 34637904994319) (lf 1080969474288910366) (lf 34637904994319) (lf 34637904994319)) (node (lf 1080987069898670280) (lf 8559928838321111941132) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 2007221) (lf 130852219371546) (lf 2007221) (lf 2007221))) (node (node (lf 14429659287) (lf 131954483085370) (lf 14429659287) (lf 14429659287)) (node (lf 4362543157) (lf 8265105209906579554348) (lf 4362543157) (lf 4362543157)) (node (lf 12839492374438441861148) (lf 8191246158425383026700) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 1729451534465302624) (lf 114362363281476) (lf 1729451534465302624) (lf 1729451534465302624))) (node (node (lf 8117414155484147122316) (lf 1144050657881211000) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 7084401006900703232156) (lf 9298276011418640646208) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 15906709669) (lf 96766553096206) (lf 15906709669) (lf 15906709669)) (node (lf 3522871) (lf 108864268189756) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1335443) (lf 3342721) (lf 1335443) (lf 1335443)) (node (lf 57727112241161) (lf 900822190524940316) (lf 57727112241161) (lf 57727112241161)) (node (lf 647179) (lf 120955406614536) (lf 647179) (lf 647179)) (node (lf 140203907735783) (lf 108861583835156) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 9961593097067773902854) (lf 774711504212951080) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 1450033) (lf 1080958479843557416) (lf 1450033) (lf 1450033)) (node (lf 117112149942421) (lf 7231817308207136849932) (lf 117112149942421) (lf 117112149942421)) (node (lf 16980599003) (lf 96768029491236) (lf 16980599003) (lf 16980599003))) (node (node (lf 10268876937) (lf 1135012668542779456) (lf 10268876937) (lf 10268876937)) (node (lf 16711622809) (lf 1008916279371497518) (lf 16711622809) (lf 16711622809)) (node (lf 53332690001951) (lf 8560280119092047478796) (lf 53332690001951) (lf 53332690001951)) (node (lf 3195149) (lf 127557308317776) (lf 3195149) (lf 3195149))) (node (node (lf 12819095695) (lf 6198817661073102192664) (lf 12819095695) (lf 12819095695)) (node (lf 17114341567) (lf 1135039061855010902) (lf 17114341567) (lf 17114341567)) (node (lf 13208364209916567371814) (lf 8560172033800502018062) (lf 13208364209916567371814) (lf 13208364209916567371814)) (node (lf 3227973) (lf 8117504248913009967172) (lf 3227973) (lf 3227973)))) (node (node (node (lf 11074084997) (lf 1135014318682636312) (lf 11074084997) (lf 11074084997)) (node (lf 6789194545579406164104) (lf 1080980469271134236) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 7449747535) (lf 107761266884616) (lf 7449747535) (lf 7449747535)) (node (lf 132507057856721) (lf 90170288537626) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 1712305) (lf 878304193461829676) (lf 1712305) (lf 1712305)) (node (lf 132504104607917) (lf 954873083440300072) (lf 132504104607917) (lf 132504104607917)) (node (lf 122609976631447) (lf 8781388846397831544844) (lf 122609976631447) (lf 122609976631447)) (node (lf 139104664527069) (lf 8781532974780047196196) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 15944730714125) (lf 1135023663659057236) (lf 15944730714125) (lf 15944730714125)) (node (lf 35738222026781) (lf 1008916279774150708) (lf 35738222026781) (lf 35738222026781)) (node (lf 140202699579551) (lf 8781316789903305113614) (lf 140202699579551) (lf 140202699579551)) (node (lf 3162395) (lf 7231970450385677025328) (lf 3162395) (lf 3162395))) (node (node (lf 1581213) (lf 7822257240352062128152) (lf 1581213) (lf 1581213)) (node (lf 106115557171377) (lf 6493884492663606050824) (lf 106115557171377) (lf 106115557171377)) (node (lf 1621361843598311464) (lf 8560289127390813863950) (lf 1621361843598311464) (lf 1621361843598311464)) (node (lf 3293521) (lf 114362497499206) (lf 3293521) (lf 3293521)))) (node (node (node (lf 10134610055) (lf 878307490923020316) (lf 10134610055) (lf 10134610055)) (node (lf 11068532865974057410596) (lf 6862945487022662680606) (lf 11068532865974057410596) (lf 11068532865974057410596)) (node (lf 14966972559) (lf 129751499767816) (lf 14966972559) (lf 14966972559)) (node (lf 1859795) (lf 8560081968405024210970) (lf 1859795) (lf 1859795))) (node (node (lf 46732801187861) (lf 1116999921649516590) (lf 46732801187861) (lf 46732801187861)) (node (lf 103915996881045) (lf 8264925065921484406828) (lf 103915996881045) (lf 103915996881045)) (node (lf 14832853203) (lf 8560081960708442816524) (lf 14832853203) (lf 14832853203)) (node (lf 140203773386943) (lf 108863462883376) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 14832345243) (lf 1135030264486920288) (lf 14832345243) (lf 14832345243)) (node (lf 68723570810909) (lf 9150593969139103825978) (lf 68723570810909) (lf 68723570810909)) (node (lf 123709958095056) (lf 8117306060842591354894) (lf 123709958095056) (lf 123709958095056)) (node (lf 3457327) (lf 8191291214212866113584) (lf 3457327) (lf 3457327))) (node (node (lf 10773096719422698307588) (lf 8486213928416270598172) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 14295834821) (lf 8190993954647226564616) (lf 14295834821) (lf 14295834821)) (node (lf 132506789159081) (lf 7305649324896429572116) (lf 132506789159081) (lf 132506789159081)) (node (lf 3408231) (lf 8560280156475442823248) (lf 3408231) (lf 3408231))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3408249) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11342766243) (lf 7895990175650529263644) (lf 11342766243) (lf 11342766243)) (node (lf 128106595147913) (lf 6493992579054663139336) (lf 128106595147913) (lf 128106595147913)) (node (lf 15906726061) (lf 8560081965106489327636) (lf 15906726061) (lf 15906726061))) (node (node (lf 1155211) (lf 878307491057238046) (lf 1155211) (lf 1155211)) (node (lf 11142328850567662002214) (lf 9150548917749667250206) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 14698586323) (lf 81373255860236) (lf 14698586323) (lf 14698586323)) (node (lf 16712106216) (lf 107763145932836) (lf 16712106216) (lf 16712106216))) (node (node (lf 14429642887) (lf 1144021520219095098) (lf 14429642887) (lf 14429642887)) (node (lf 4362543145) (lf 9298167914032467279916) (lf 4362543145) (lf 4362543145)) (node (lf 139103322218709) (lf 114358605185036) (lf 139103322218709) (lf 139103322218709)) (node (lf 3227907) (lf 127556503011396) (lf 3227907) (lf 3227907))) (node (node (lf 52228882915343) (lf 6198808653873847435288) (lf 52228882915343) (lf 52228882915343)) (node (lf 9298010295745849426076) (lf 131955624050772) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 16443613381) (lf 8707655914397899292686) (lf 16443613381) (lf 16443613381)) (node (lf 3506491) (lf 114361826410556) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1089541) (lf 756688309610414104) (lf 1089541) (lf 1089541)) (node (lf 31338833158153) (lf 9297996768450533867548) (lf 31338833158153) (lf 31338833158153)) (node (lf 1794255) (lf 130851011411976) (lf 1794255) (lf 1794255)) (node (lf 131407411994799) (lf 8560226080294565445652) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 7600842271574514024582) (lf 878307491728326696) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 35737416605737) (lf 8264952085320225423400) (lf 35737416605737) (lf 35737416605737)) (node (lf 134704470204565) (lf 8117261023746805940236) (lf 134704470204565) (lf 134704470204565)) (node (lf 17114816699) (lf 8781442902787499622436) (lf 17114816699) (lf 17114816699))) (node (node (lf 1269787) (lf 116561655914580) (lf 1269787) (lf 1269787)) (node (lf 105016045559963) (lf 9371954891426951331886) (lf 105016045559963) (lf 105016045559963)) (node (lf 105785658228184424664186958) (lf 8781695091172493295628) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 3326221) (lf 1818718) (lf 3326221) (lf 3326221))) (node (node (lf 1302685) (lf 8264852997332330070040) (lf 1302685) (lf 1302685)) (node (lf 12819226783) (lf 1144046261780856928) (lf 12819226783) (lf 12819226783)) (node (lf 131407277777095) (lf 8560181040999756775438) (lf 131407277777095) (lf 131407277777095)) (node (lf 3162439) (lf 120959433146436) (lf 3162439) (lf 3162439)))) (node (node (node (lf 13221601413) (lf 756690508633669660) (lf 13221601413) (lf 13221601413)) (node (lf 8560118009301034123400) (lf 9371909845535072895004) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 5302181903) (lf 8781532959386884407304) (lf 5302181903) (lf 5302181903)) (node (lf 1085498367919390896) (lf 90170288537626) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 10134659219) (lf 1008913530458210348) (lf 10134659219) (lf 10134659219)) (node (lf 16174817457) (lf 1144024267790204968) (lf 16174817457) (lf 16174817457)) (node (lf 122060220809366) (lf 108861046964236) (lf 122060220809366) (lf 122060220809366)) (node (lf 1139548161054703836) (lf 8781541981979301953572) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 51129237069837) (lf 131955758227542) (lf 51129237069837) (lf 51129237069837)) (node (lf 68723570860085) (lf 1080987067951611956) (lf 68723570860085) (lf 68723570860085)) (node (lf 9371954918371161129118) (lf 6936669404126758780942) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3359007) (lf 7674728336952530599984) (lf 3359007) (lf 3359007))) (node (node (lf 15101075609) (lf 8265105198911463276568) (lf 15101075609) (lf 15101075609)) (node (lf 869299194305118384) (lf 76974940848136) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 15638257833) (lf 84672327663636) (lf 15638257833) (lf 15638257833)) (node (lf 3424599) (lf 127556637229126) (lf 3424599) (lf 3424599)))) (node (node (node (lf 13356032135) (lf 954870333855924252) (lf 13356032135) (lf 13356032135)) (node (lf 130304007577741) (lf 1080958479172468766) (lf 130304007577741) (lf 130304007577741)) (node (lf 184724396580942) (lf 8560289124092278980616) (lf 184724396580942) (lf 184724396580942)) (node (lf 8121131061) (lf 107762474844186) (lf 8121131061) (lf 8121131061))) (node (node (lf 99516339658901) (lf 878307492533633076) (lf 99516339658901) (lf 99516339658901)) (node (lf 1098981675520925844) (lf 1080962878158569516) (lf 1098981675520925844) (lf 1098981675520925844)) (node (lf 16846151899) (lf 8117414146134136815628) (lf 16846151899) (lf 16846151899)) (node (lf 140203706269886) (lf 122057602613296) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 121506572230797) (lf 1117019164512288870) (lf 121506572230797) (lf 121506572230797)) (node (lf 106115557187757) (lf 9298194943326812946490) (lf 106115557187757) (lf 106115557187757)) (node (lf 1859747) (lf 103363622961166) (lf 1859747) (lf 1859747)) (node (lf 3309873) (lf 127555160834096) (lf 3309873) (lf 3309873))) (node (node (lf 11611185315) (lf 6420223628153316507676) (lf 11611185315) (lf 11611185315)) (node (lf 1630279) (lf 6051198663690790535176) (lf 1630279) (lf 1630279)) (node (lf 8255283307) (lf 8707601874500905631764) (lf 8255283307) (lf 8255283307)) (node (lf 3539303) (lf 8707863116264642429008) (lf 3539303) (lf 3539303))))) (node (node (node (node (lf 1335429) (lf 3187075) (lf 1335429) (lf 1335429)) (node (lf 15503515811) (lf 7084360458003596869660) (lf 15503515811) (lf 15503515811)) (node (lf 936859236700815496) (lf 8117306057544056471560) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 16980484269) (lf 8117414150532183326740) (lf 16980484269) (lf 16980484269))) (node (node (lf 1206980094170578948) (lf 1035935127282958366) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 131403384938639) (lf 9298167906335885885470) (lf 131403384938639) (lf 131403384938639)) (node (lf 14698569875) (lf 7305577262904345001996) (lf 14698569875) (lf 14698569875)) (node (lf 16712007864) (lf 120957285662756) (lf 16712007864) (lf 16712007864))) (node (node (lf 31337759285257) (lf 963877535526600768) (lf 31337759285257) (lf 31337759285257)) (node (lf 8120639513) (lf 1144046258291195948) (lf 8120639513) (lf 8120639513)) (node (lf 1135030266232520916) (lf 8707800028486463782924) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 3547567) (lf 1622086) (lf 3547567) (lf 3547567))) (node (node (lf 10551960982613777399830) (lf 900805697581842456) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 4362592287) (lf 136355549610104) (lf 4362592287) (lf 4362592287)) (node (lf 1099008067021586628) (lf 103363622961166) (lf 1099008067021586628) (lf 1099008067021586628)) (node (lf 3326269) (lf 130854501072956) (lf 3326269) (lf 3326269)))) (node (node (node (lf 4630585349) (lf 954870333587488792) (lf 4630585349) (lf 4630585349)) (node (lf 57728185999369) (lf 954873082634993692) (lf 57728185999369) (lf 57728185999369)) (node (lf 1925315) (lf 8191147077034557440008) (lf 1925315) (lf 1925315)) (node (lf 8855513644349823500462) (lf 127553281785876) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 1450127) (lf 1035935127954047016) (lf 1450127) (lf 1450127)) (node (lf 1369129474381414440) (lf 1080966176425066536) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 1098995421161226388) (lf 6493992581253686394892) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 8389501021) (lf 8117414159328276348964) (lf 8389501021) (lf 8389501021))) (node (node (lf 85232590957988797898440714) (lf 16107765955) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 104466222637210) (lf 900822192135553076) (lf 104466222637210) (lf 104466222637210)) (node (lf 140202833862871) (lf 6493920524759159963662) (lf 140202833862871) (lf 140202833862871)) (node (lf 3260687) (lf 122060555403356) (lf 3260687) (lf 3260687))) (node (node (lf 12953313433) (lf 1080959578281459736) (lf 12953313433) (lf 12953313433)) (node (lf 1581121) (lf 1144046262183510118) (lf 1581121) (lf 1581121)) (node (lf 131407143297191) (lf 122055320911886) (lf 131407143297191) (lf 131407143297191)) (node (lf 3162443) (lf 130855037943876) (lf 3162443) (lf 3162443)))) (node (node (node (lf 1105927) (lf 783712106397941788) (lf 1105927) (lf 1105927)) (node (lf 26941055082509) (lf 9298167905236374257692) (lf 26941055082509) (lf 26941055082509)) (node (lf 14027448519) (lf 114358336749576) (lf 14027448519) (lf 14027448519)) (node (lf 1007715) (lf 114359544709146) (lf 1007715) (lf 1007715))) (node (node (lf 14161207443) (lf 1116999921515298860) (lf 14161207443) (lf 14161207443)) (node (lf 33538661720085) (lf 9150593959243499175976) (lf 33538661720085) (lf 33538661720085)) (node (lf 1794139) (lf 122055186694156) (lf 1794139) (lf 1794139)) (node (lf 9335178535360133824700) (lf 122056797306916) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 51131384569877) (lf 131956428857440) (lf 51131384569877) (lf 51131384569877)) (node (lf 35738221977645) (lf 9298276004821570879540) (lf 35738221977645) (lf 35738221977645)) (node (lf 53332690051153) (lf 8781343811501069385742) (lf 53332690051153) (lf 53332690051153)) (node (lf 3457315) (lf 8560172052492199690288) (lf 3457315) (lf 3457315))) (node (node (lf 6644080675) (lf 9298194924635115274264) (lf 6644080675) (lf 6644080675)) (node (lf 1630403) (lf 5460875831733246869512) (lf 1630403) (lf 1630403)) (node (lf 16712081641) (lf 7674539170375017906196) (lf 16712081641) (lf 16712081641)) (node (lf 3391835) (lf 8560280150977884684358) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1188963496369373188) (lf 1035913685531148316) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 130304812884109) (lf 1080959578684112926) (lf 130304812884109) (lf 130304812884109)) (node (lf 22549364817) (lf 78074720927756) (lf 22549364817) (lf 22549364817)) (node (lf 16980582645) (lf 114359544709146) (lf 16980582645) (lf 16980582645))) (node (node (lf 7822230220957885309074) (lf 1008913530995081268) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 1564857) (lf 9297996777246626889772) (lf 1564857) (lf 1564857)) (node (lf 9224371956933029675162) (lf 7674728317161321299980) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 8523849793) (lf 107764756545596) (lf 8523849793) (lf 8523849793))) (node (node (lf 14832345237) (lf 136355549569144) (lf 14832345237) (lf 14832345237)) (node (lf 106115557138605) (lf 131954818678848) (lf 106115557138605) (lf 106115557138605)) (node (lf 15906709731) (lf 1163278) (lf 15906709731) (lf 15906709731)) (node (lf 3424565) (lf 8560280138883256778800) (lf 3424565) (lf 3424565))) (node (node (lf 12148088997) (lf 8264898035527627112476) (lf 12148088997) (lf 12148088997)) (node (lf 127008023060679) (lf 81372987424776) (lf 127008023060679) (lf 127008023060679)) (node (lf 16846266603) (lf 107762072190996) (lf 16846266603) (lf 16846266603)) (node (lf 3178861) (lf 129757136912476) (lf 3178861) (lf 3178861))))) (node (node (node (node (lf 1335431) (lf 3539325) (lf 1335431) (lf 1335431)) (node (lf 8486285992611741450374) (lf 1080962877084827676) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1044949476249731208) (lf 107761266884616) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 13503584176538450182222) (lf 107762072190996) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 11611119757) (lf 1134993976845107230) (lf 11611119757) (lf 11611119757)) (node (lf 1071953480082833550) (lf 6862963506918730334248) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 12544200348022960848916) (lf 8191020978444014092300) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 8523833403) (lf 130852890460196) (lf 8523833403) (lf 8523833403))) (node (node (lf 1261038683667218440) (lf 131954281373760) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 16711622837) (lf 8264952088618760306734) (lf 16711622837) (lf 16711622837)) (node (lf 1135030266232471708) (lf 127552744914956) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 3227913) (lf 130855172161606) (lf 3227913) (lf 3227913))) (node (node (lf 12819095707) (lf 8486204919017992585240) (lf 12819095707) (lf 12819095707)) (node (lf 4228243487) (lf 9150593983432754987092) (lf 4228243487) (lf 4228243487)) (node (lf 1099008067021340836) (lf 7305793436785970806798) (lf 1099008067021340836) (lf 1099008067021340836)) (node (lf 3506497) (lf 8191246189211708604484) (lf 3506497) (lf 3506497)))) (node (node (node (lf 2483200005) (lf 131951597019160) (lf 2483200005) (lf 2483200005)) (node (lf 128104447402149) (lf 1117002669220626460) (lf 128104447402149) (lf 128104447402149)) (node (lf 1053962173398139018) (lf 8560136001704948105224) (lf 1053962173398139018) (lf 1053962173398139018)) (node (lf 132507192107217) (lf 8560280123490093989908) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 1450125) (lf 1134999474403246120) (lf 1450125) (lf 1450125)) (node (lf 12953460911) (lf 8265006128515753967656) (lf 12953460911) (lf 12953460911)) (node (lf 1540282755446358038) (lf 7674584201973245181964) (lf 1540282755446358038) (lf 1540282755446358038)) (node (lf 114852565098911132447113276) (lf 7674728330355460833316) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 8043618172539944263818) (lf 1008922877850550356) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 137451705688218) (lf 9297996781644673400884) (lf 137451705688218) (lf 137451705688218)) (node (lf 140202699612375) (lf 7674512145478718750734) (lf 140202699612375) (lf 140202699612375)) (node (lf 3375385) (lf 127558247841886) (lf 3375385) (lf 3375385))) (node (node (lf 15101075615) (lf 7896017195049270280216) (lf 15101075615) (lf 15101075615)) (node (lf 4362543153) (lf 5239505895649074839560) (lf 4362543153) (lf 4362543153)) (node (lf 1071983720075411622) (lf 8191345238716696985614) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3178833) (lf 8560289157077627813956) (lf 3178833) (lf 3178833)))) (node (node (node (lf 4764852231) (lf 878300893853155356) (lf 4764852231) (lf 4764852231)) (node (lf 59926672416781) (lf 1117024659453181980) (lf 59926672416781) (lf 59926672416781)) (node (lf 14966972615) (lf 8781587002582412951560) (lf 14966972615) (lf 14966972615)) (node (lf 2007267) (lf 7231916395095520575514) (lf 2007267) (lf 2007267))) (node (node (lf 29139004497941) (lf 878307492130979886) (lf 29139004497941) (lf 29139004497941)) (node (lf 11363716797751741415444) (lf 1135039058768003112) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 6376087579) (lf 7231916387398939181068) (lf 6376087579) (lf 6376087579)) (node (lf 8523735135) (lf 8781650068370359042084) (lf 8523735135) (lf 8523735135))) (node (node (lf 10478164998020038557708) (lf 1117015865977405536) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 68723839311917) (lf 1135017069743407162) (lf 68723839311917) (lf 68723839311917)) (node (lf 123710025212113) (lf 7231862345302922264590) (lf 123710025212113) (lf 123710025212113)) (node (lf 3309861) (lf 8560181059691454447664) (lf 3309861) (lf 3309861))) (node (node (lf 124255955353763) (lf 6641539521041959993372) (lf 124255955353763) (lf 124255955353763)) (node (lf 178126521409602) (lf 6936615357632695353352) (lf 178126521409602) (lf 178126521409602)) (node (lf 16712016041) (lf 8781343814799604269076) (lf 16712016041) (lf 16712016041)) (node (lf 3162463) (lf 122059750096976) (lf 3162463) (lf 3162463)))) (node (node (node (lf 11342520455) (lf 1116999920441557020) (lf 11342520455) (lf 11342520455)) (node (lf 1062952877965025420) (lf 9297969747952281223198) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 132506252353737) (lf 7674485122781442850828) (lf 132506252353737) (lf 132506252353737)) (node (lf 2072821) (lf 120956614574106) (lf 2072821) (lf 2072821))) (node (node (lf 1237015) (lf 1135014320561684532) (lf 1237015) (lf 1237015)) (node (lf 1564823) (lf 9298023798844391161900) (lf 1564823) (lf 1564823)) (node (lf 68725987057693) (lf 8560172032700990390284) (lf 68725987057693) (lf 68725987057693)) (node (lf 8389599329) (lf 127555966140476) (lf 8389599329) (lf 8389599329))) (node (node (lf 103914386137229) (lf 139654084452478) (lf 103914386137229) (lf 103914386137229)) (node (lf 139101174472877) (lf 9371954901322555981888) (lf 139101174472877) (lf 139101174472877)) (node (lf 15906660517) (lf 129751902421006) (lf 15906660517) (lf 15906660517)) (node (lf 3408183) (lf 107764756545596) (lf 3408183) (lf 3408183))) (node (node (lf 12148056197) (lf 6641602571436743295004) (lf 12148056197) (lf 12148056197)) (node (lf 7896134315035445444742) (lf 8707529810309797806088) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1941613) (lf 120956211920916) (lf 1941613) (lf 1941613)) (node (lf 3309933) (lf 130856782774366) (lf 3309933) (lf 3309933)))))))
set_option maxRecDepth 524288 in
private def p27972 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x12c0b480d101f545ae73c912f1c5545a600f82008eab1f943aa50b58a321a0485a516787aa104c8825165807a1c428b1c7d90f811cee3fc88190f8101f640c873a80f701f4000807aa2bf0f548af8516a2c312a4251909ca2bf12a42519158a2bb190c24347cf90221f3a8adc211053943fe27290fea2b310fc84ec5fb0bf219a23e5d09d0f95455e13f8afaa16b139485a854ea2ab05dc28c5153805210fa8a8c11301e9453e373854ea29b21340dd8866a2970eac8a4c6a90671451e1ed8668a28b1564283514386420f3a8a0c25d04b6342a89fc7990e5d44f609380f4a2771d0c3b247d990321f623c0c78105e944e6008801f226136a62248da8a26f024c89ac0d120f144ce0189124a2630dac169827f040144be06884f1027944b60188098a25711dc894c2b7224f44243e35125884a44523f8c7f107c5448e38182b2a24300c403c511f8092021a88ec0650816100288dc29b0c754466116904ca22f078413e5115a21e0262889c6bd04ca0564888c605202e026a887d0170c09412e0188235209544362d784090801442e35a8604a2131f8c3b743e1807a0f82883c021002a028a107c3d704260c0c2008403041e10cc22f802d092a133a882c05309560fb2881c1a3034e0c0a2a8c7e30ffd15362a8842f0a99440621884390a95431e3158625087d262608584ce8efb0eb43be4985863a0bba495c09321e5249e4c28989124e1bcc49549898df61c044c450a9a18e25d283fc0770e631cc440b871a9247248c854907f12b92236446889f0e02226a87fc5610a351ef63de842aa1fb1e943e050fb807a43e604c90f788e243d639787990f9143ce1d58336a18b0c7c34948c5874e0f3a38fc80b0e3d21f6862887c8d2f178c34b4861918a21841a98850918b0d541b488c4a1e320643fc48a38cf6179482f488b82620cb21ccc3930732222c3bd88a2924742a449150ef89be063c09a50eda1ce0262875c1bd0392212a3d2c8190f490f861f08096a1d3123426843e187c2439e39787990f5943963d9880b0e69438e3ef88170f7d1dde4088776a1c3039416e478990421e2286fc3af053543760fb8386a1b7053c6ea50d986e641da86bd09705b90aee15d829ea1ab15dc33450d3820a1224260480f901e0b72868c325211d427e06f909f05b942c61ce8131062e41a60809068a1570c3485550af8cca1b4a832c3b10c6d255e4ab89750e0a247a811c67f215d25f604790b0859b0c841d382cd079d246648c90648ec3255c37c897c847308e417a90230ec142fe34182f0a0d3065c17a90690ea5246648c90bea19f056470c50cd82ae32ba862c8730dfe22023bdc3ad21891c5e38b877aa1971a8c37450c986f60c6434182eea18f25e4380891ea18b024c861c6af067d0b1e04782c70c2609fa860c0e709fa04c46ed50bf92561c144b450b781220b0485b50bd8cfe1b4a85dc11f10271c5440949198df21bec48c50b98906194a85bc62d053d42d635186d0a1670c6417750b18c2a09fa857c6110da142b61bd838511921c1446650ab8d1a0b6c407c775101d42a685489630e022462854c6ff0e0a249a6e9cdd3029e385a853c6830da542960a38d248e8720443a147eb90121faa851c679212a0be434850a18cfa0c7c348509fa12e046a84ec81d0e81426e39f811aa1331f3439f50978eea1d0284ac56d0b791dd640e87748efb1abc37647198e321df417a50938236424617a90230e7d423e33b8690a11b1a8c334508b8d0e0bc2844c3b10dde0a44181508782220c0a3a2c14b194d1c5638a8744917f1abc33448b3917e22b438188b299933a2c7798263199126164c089850dee248a842c2651dc5420e1cd90818d3a0caa83fc70313011f3641087cc85431a8c375429f853e0bf4150507d83b6087a39ec8050e7941ee24684b6a0f313ac09e46d9833e066c18146d58db2197436a50778d520cf2562c1070daf123426745738cfe1b5c3318598842f085c2b985ba8b3f197433284b48b37166c32f859e95872b1455f86f9158541d65c08bb90dee2eea839c17709561462838c3a70dd91fc63d585c50e271c4c3f847fb8ff61e9e40587a6a0df0c84127906d85fa0f3a835c3230d2d41a6408878088030f5c2005067864a1a5a832c98512ba1bf4491425184a20bfc37750638c4a10fc249853f0d5a12ee26782ff0dd912ce25986610975418632e866509611d9e4048766821304241094251899e1994374424b84960be4128505f864a1a5282ec0f1096d416e1938696a0b30c9c34a5057843641562b685baa0a719e43475051821a151c1d9904f899e1994376504d8076095c825c0990562412639388190ed9411e1e8803707c51c4604c87290e221e9c1f150458e56410e40287daa0830f4402183e2a07f00d41188078a07b17cc21f475f8fc61d7a81dc4ed0cd140e63638668a06f017c81ac289205140ce278843e8ebb00ec3ae809981120262818c043205f08ac816c05b00f140ae33b8692a053022c05450278ae6085c0ef47af902e1eba812c2f50ee6408e410877ca043017c054501f8e4a407640b8730a03704941814747902e1d1a80cc74910321cca80bc7ff0fc61cb23aec1e70e52202c3ae5015891212fa809c53d0dd9084e109830286770eb4357833aa02311a4057500f83da07e4016500d842616ea805c107099d270e18383111385) (ReplayFast.packedGroup 6 0x43523f5c7eb0eb1453e22a914ea31708d403c8dcb07c9406e096901aa313132c0885187a27e025a8c2c7af0f45460e01e83e28f631ec43938096a3031a04369517f8f5e1c6a8bec0cd029604d28bdd01d014d45e60cf814106724524332865d096e14728bbd0f122e545d634284b8a2e71adc304516b8b5e0ff2819c465206545961f685998d0a16628afc03f03d5455e6e583e2a29f016481a513982c243ba89ac63b0a9a168425e83f4a267076c0165131894e19a2897c15500720272808c161202144462c085950cd1443624e83e4826f13740668136a20b168c1f947918f220caa877c0d1027942d60188096a157102474450a38b5e18da83cc059014d04a612f912c824304840948302a0c711841ff505d80b240a2810c46300d602ba808c0d101e93fc627384e90b0219a2644c099000240a25f2c1d90eb1209635783ad0671208e1448fee800f063c3ef8007014d208601380f2903b17ac14486209033158427284650a9d205e2d78400902301ac3cc480b80b21c9480e9028847300c411c47f187a21fc2404c62b20c50f8604483e0900b110c6444803888611ca3fac25d17c91fce1e891648fcb19bc855471187a21c423f1c465229d1f7e04690ee8f431a2482e43e587a20f921efc3d107bd0f8e1e883e287eb0f4c1fa4137811a04da1f9c3d307e504d604681348157022c05540a78116029a1f8c3d307e1025e04480968137022404d409d811202723ccc46122191c363d0870c8f231e843c8478190221e023cbc7990f2d1ce63cc87388f0720643c1400f9032003a3adc8190eb51f4e3f287d28e9b1f943a641d990120762271c81d09c51e2e40e878a8e9f20843a747d78fc620923ddc80510451c3e405870e8f67202c3d9477f902e1dfa385c8170e151ee640b88028f6f205c3ef45f18fea17c23c2c7f30be1138e3eb84e288571eec21547838f7210aa3bfc7b708550bd63c282f48eb31e0c17a47578efe0bd20ecc75703b11c363ac81d8801f1c34007470f8e1e003a385c70b001d3fbe227808b2041262624a89888b9b17348514fe9812641e209fc093027d04ee049813a8283024c0a041438126050a202c3d708090ff61eb83fc9f5b024480840af812202ba4e1c313138504f6049813c89330f6424c40a3811e028a1f6c3d507d9100e1eb840287ff0f5c1ff4e8987aa44121ccc3970731177e2ef90669cfb126c28c47e1900a1f8273dc5b7043d372e3d2871c9b87118421f4ae389d22b8a6d8c42f0a31201e3f188069aaf15e42c486689a8f1b7c31040a980be022c1e9871d0e661ec403b8079014e02a41f88103073e081411c4711807a098c388406380c2018a644c0891911018e03183028473448403b83150471346623284e50ac2152a3fdc7fb0c0532260188c888e471e643914c8988e61f04393809699071af42834c5f80b6448262ec48f09ed2b8e27386688f0f0bd43d087868e9320643a44427884e3c5c2278ae31b2d2f9612f8cca977f1c74393c8190e4d1fe60fa824a8ee30f6421f444b84be3c02213cf1715c6109c225844f1b6d109e21080c11e2e113c2268ae3084e317c2108441084a03143b886d518ba097435c86050ff220643b68c890c860ef415b8be502b22efc11a8c8697cb320c8998be499130a9c3f44c5d991205646e14771828a158c2728c5d21fe14640d287709963246c49686f91249317e0a28c8b029a054c0ac8d571a8e371404981a122691f6e3ed88050f51109e21080c1084d1e562728518884f3c5c227844d08422b8c6de82a7088203142138c8917d6096c1de8ae51b96190c3ca81bb035e28ca3cac79518ba1b546e186bb14c1109e78b8ae3084d1dc634086d10cca1dc2213c44f084d31762b184e5216a43fa213c25d084e31da603cc071a4a05446584c07829a05647444bcd8d5a1bb2572c031046a026482482b695c702e421047fd95c62b6437c8ae48fd309fc58a4795838e455a3c9c3230d29108678b844308423e3a3b8c4d10dc61522210cf17089e110c6d880b108411cbe40887e888433c5c2258443084206a479244219e2e317c048844b088602cc21081450ee21cbc5e6814d02a6301c89a8bf48ee31dc47f281591a251dc60a287711a2205440ab8cab225e32623b8c145029a054c0ac916a8e5f0ef40a280910e5e344c0a681531cf644d4716472f81221dc4220856109ca453c3974771828a345c0a681531cfa44d4718472f9a32110421286b90c0a44cc400872f0edf1e643b8472f828a346404882a705660adc1418221045602bc65f801d0022007c0348067027a0c0c655827f029208041728c98884302cc78b84431a3210845e68c5d084f109c21286b92221108678b83bd0842110c68c8091054e1104213872f1fd2345c04d872d0fc61dbc3ca82b3056e0a0c110822b015e3b4c008801f0d7644c2397cf17077a1e4a210c4431a32112c2108d131fde1ae489944218886317c68c8091054e110421384210ac213943c98d170062026c396872f0fc61e643b787950f5a0acc15b8283044208ac0578ed30022007c89886b522be0f8c7d647938886346404882a70882109435c91330c0a1fe43fe8819100a1db43c982b3056e0a0c110822b015e44e465f4d1984ba3ca262fc425088611347f8825d1a3202cc62f80310fff026439687e30ffe180a8b8c48d0cd145be11a902ca2db)) (q (ReplayFast.packedGroup 6 0x46a48145309806e0f92954c03d07c94a763d7901d00be4a7405384bd2551372e02c8dcaa60f016c1f9530584be0262981c42504c6180a73ec1451cf94c0612f9124a5ff0f9497ec7db0a05461e08684ce8fbb101c1f646558a0e461c3ee44a181b212621e3c3c705a1127e2508655093d499e1859266a02b041480a52fb806248fa8edc06d23b54be601c809725ef43d440152f5800e1c92979d14f2009450e16b825513fd0b2e1659142a47f0164224923f00ed4bc63e48474a5df009c00b80f8a5db0ce40a052eb8f8a11c2974d0f7012d370e1eb8dc2a5cf01ac23183fea2d711848b55153a2a605028ecc14123b204f2972c5e704954b8e227929ca5c3112423852df831e41e296ec153012d4b6e130809ca5b314f41d986eea5af0614051522189a2488426752d5862e04043c052d386ba0d8c1a88b3495d32ba496889ff0686280a968cae9068e0d3457552cf84d64972579c05922f601e2574ca0115d20d645794cf384b642147794cc599e63312966c17d07192bde9668aff15e20d0c57b52cda59a2bcc1a78aeaa59b0d241ad8ae88fcb0d343f252cb82ee12ac02980faa59343f423852c7807a0262962c44920514b0e224907f80b241fc8144cf384be33ca3a3c7bf08e5001e3a3901d08a6001a960c7270f8211ca7a5c22d04562ff275cc10b00593ab62da840499e733cc7a582611d5933ce12d82571d71331665c8cf304aa3312055c44901554afe022804b01912d7e1b3834d16bd4af62248472a57743f42394cb984be096412e8cb8a1db00f487683e4a57300d495bc05900f14ad60368400a567016492f52b180a203ca8c5c037231517562ea8694a55f40643ef521980a2486407a52ad80c6021a955c5eb088e1dfa954c1890a954a9e26c84450f054a961fb863aa547112483c52a180be0fca285d0430a15443e887809ca53f059c7f4529d80be0fc294dc4f10342152a94cc6bd0a1145f626e917ca52f1f6c28447978f2e1f7294ac7db0a0945e68bc813ca52700c402c905d014e448403b839f02020aa41028238a52300e40aa8096a51f016c1f8528da1fa0f92945c14f251300f404b5287807a12740aa80970e521e9c1f252858402175c85052838dde1ba417b92818cba1a4a93fc21b0b7549f618085bc8e83040c185811b0e7e1d043e68775097e195416e527b874e1bac1e782bf059e15b431b527989e204fa93bc101023d49d635286a7087d49ce2078065102d49c60bd85188fff00ec3ff526f8cde1a3225dc65d0cc214dc25d526d8c4e1bba935d0c70dd549a6080926781ca046a932c46f21c614ba931c42524c31f0c239525f889211cc3e49028a4bb17cc30c525b8d461bb292cc647090d451626c9144a4af139492ac465087d494e01d8263013149462238472a49f1f247f7524d80b6492e8829249a45e200a923c55d08dd196e39787cf0b4e196c25f5245886244042a483b30dd50eae1d590eea487059c2758518a263012c0c080a2895f12bc898524182d243ba91fd23108e145ee8bd871a885710ac8218502a47b05840d090eea35f13c48d7523b84c63c0291cc5f70bea12a42518668a46f45ec3df47c98e721f2291ac77f0f7d48ce01a91cf100648c639187c8a45f1ecc3e1522da02e0262915d0f5013148a626e8782a44f00e404c5225856202ac3b5d01d0ed5488e1eb856f0ada00b4201840108be26228acc3d722b1488622f8400a43f0074043521d83f603da90dc5f30c7148263439208a433033c18141e787c61eac3d6875f0e46079c0048078a42f1c8c03c5185a30a0f8a90ac7a507c5484e2b68668a42313bc27691fca41f1e1c40a520d8ade085610a81dea417017c22780a6a2a300dc1f2807709364542904c1fb05d945662309158a40f0a2405552058282452c09e503588aa40d214ec3010539480e28d85190d021a9433452018d5e0eb437543ab87560502886c041221947fe27a84f323fb15f42c78668a3f7102c74451f9821a134a8fbc5eb0c0547d6228877ea3e746e404e51f1852e0a6418151ef894a46d28f6c49509a147ae1568aa4a3d305b40688140a3cf119c21f51e589ca145a8f1c71d0e4e42d28f0c4c50931477e0f8802c80d31dcc16d406780ce01a41815105889a44128eed1b5087d1f563c387d4a38f0f5c8e351db80de0c0a8ecc3ab0671475e053901f012d475636384ad0a39474e2f99033812640ca8e8c51d229605028d1d1a30cd1473e118902ca39b016403b51cb807a46e404b481788c2205a8e4c275009a028a8e3c5f31b851cf604b873d0e55471612b8098a38719f486251b7a36e3fba8e0c453031e02aa8dfc0f30d1203d28dec03d04ae46ee04c91b9a1ce0f8a8dbc7330e4e02628dac5f70bea19a28d9c0f301ea1a2417651b18c3210fc35a84d70a1146be0d0813ca35b03340a387dea35708042c882eea3530fcc14185a10c6d40e621f851b0bee40e28d3cae30cd217dc21f51a587aa10fa851c5f308c218f4851518f88a6463a8d1c0d30931464e12b822b01fb464c62f40f781fa005407b51a184ae08ac8cfd12d177e44823aec0090eb9372e018823107c6372c890519d833a02ba8cdc57d0b1e0f9c571851d2333183421f519789e619a28cacbbf01311dc636386c115c61dc43345193977e44b28c8c7a52305463e0c780a6a31b06bc05746f1875a1abc37850d58b06) (ReplayFast.packedGroup 6 0x49be186926e826f052c09b47fb8ff60f8a0d6c467035a0ec4057485186f621429ccc04f07d9041e08390e8886310c430c53978e161c6c03c539587ae10fa9c9c4eb1b854e4627581670a354e3e35a851ca71b0e8c15153618d9a4d829c5d0fd24a1438e87185308e1f1c3c39a538180a24e02264c10709924cfa9c4d1bf09614e1e09080f2a70b01140939010a0cb419431a45cf8ada173c80653838ac21462997c051265d4e06173894702424ac273ed2a91cfa4a221f0c3d107c14dfe02780a2a26f05b489b537789d247f29b1c443260d4d8627581710a3943960d084f102ca04f281bc05f089e439481b535f85124132873d0e7225d4be61938692a5d7117c21f52cf8f461eb480e872325254906286843e8fe7097c3f9514787b2451a8aec45b22b9405e11a9017208d47460c080d109d6474492049bd81ce26f28a8c16901a24542211c42308e149ee01a923d84564cca91dc67b0d1d485e8d4871aa3eb13c491e51e38a0a111482192eaa267012420583eca1d708c401a9334a1af08ac99a50c5a21a046a856c453014d419e02580a2a02f485c3d64ccb89b247d24bec45f08ca16e24bac0d10275251e1eb806f226518ce377877d074e0e32318c6310c6610fa40dc7cd1035181e303901701352446081811a91971e243b948b381be435c08c48b1838e0e3a446c67305b9221e2f29066910b19bc16d48518632213e34182ec905f0c8c815479f9d1a48ec665479d8cee1a3a2f0c093128d0e6634e832c870b0ec437742d3875218e2074c08f01d2334a0f9c14d02a63762074c39901d207cc0a291c305a6051c0a685e1070a3bec36693770ec3098c79945e18876146c0de81d111190e160f982d3029a470c0748efb070a221c46a81bd21590e660498e5903e6053c79640e983e60b4c0a78189028a03a49af8f2d086610ec21e856121fe074c2a7854b0a321a0c18c837b0d46123493d8668870715840e942c98f124202161c76112e907ce465839903e6213c0e481c707064dfc45982c912f907ce0f982c326c60e0c43480850bc2092a1ccc79f11964d8407488a7109e20bc45881c9038e06bc456888507320c44080885112221e743a188ab023d24461e0937f09064be2428c34110a11e7e3cf88cb26c23094455c03100b2478c03c48658c824b3a428c8850876024c2198e591df64d7c1a2854f0ef622aa3cfc0c5018601c49b080e9012624442aa81d1039243ac9c0886510522144080831126ea047c1a087150f3e0f0412b8e591e424ddc9af8449265215847964911818624440e390c526ea05d4178c31b0d0e07dc17853759dd6096c77d491190a23bac12b81f71d29232e48888cb26ea4d829c0c1bd03920e64432537fa386255a862c8cd218a23229bacf211dd6030c61290b50e4e1f0495e4911919623860638eea9197088497c9375054e023c0488869126a071c48882ad055e2384465829f070618fc13f537584424be4241887b038e247c1579374a5f34dfc97c8f21100643d404d52f984b6095c7908efb25f24dda9bfc013003603a4153808f012203240438f170816472c7845375854e023c468887b07064dd29bec3a3079d4dee46e81c710ad205e2068816a18b1c0c38288d911aa1a0c86253798e7e047a9bbce9505ce37f29bac1fb04f14dce848811ea6e30c7c177536f835e07242a7536d863e19f417651a9889e46a29b5c3850a394da621e826b0c314d9e3768634a6cb1e043b2828ea6c70c6c0f9873d8d0e0bb2077c1471cb103a607480f101de1cf40478cd31e42024c72c843b039a1464796814f0aba21ca9b0c0911aed4d7e0488d77031e3cba39ec0911aee031c775811301d2049c063843b01de03c40e6851905a6072c0478cd3184a3cb40188059029e1cf404b88650e520abc38f8074928f0ea419b473d829e21cc39e8947070a25f443d40e9811e334c04980e91cb14d76366861885a7024c72c40e985a6044c0748dfc8e7b070442840e9807203340a3873d01d14d6e0a58cac928f4d6c27e84ff128d4d6e43684fb1101231619188c4a1cb4394882535985fe133a9abc3bd0d761c22927d24f10054d560c2934aa6a7096c0ac809aa38b00ec8e246cb8d9619a29a8c22b04ae0ada9a7d14f05121daa9a6d01d0e8d4b7e22992de8ed71dac158534b809a09c40515349a46211da999c05b2666200a993c1df0059187e03587c7264e201c214861ea68f017c8825163a2c6141a91ad23508dd45ee8bd8076a68b016401884730f821efc3e18727203a1c7c85a80a700ee05149a1c1890226074a9a0c3a708ce1bba7f4c0d1227213cc7f4933fa37e12c407a533d803e085c20051cf806a473a99dc06508014ce62b685b8a66f044c03d5335889201642399333a46201e28bfc4732462448262fc8032462317a816c05b205a45fc882533181aa066c09e532f85ce0802996c23d03b60802822d04501354cae2c8857f0cd14ca687b9290a64f118c3e387bf100e1edc298852f031212f40578405050616843115325837a02ba991c557088a11d2990c3cb0ca14c7e22384451f814c7620f845708354c6e2239319a21a43f49235317873a1e1a98ac46900d616d42005313a42a1f02988c44708e94c3e0e491c8a2a7024c27a833322a54a76227929ca61b1034243853722d54c2e2f99257179a10fa95dd2bb07c546a602f901d0f5e))) (q (q (ReplayFast.packedGroup 6 0x52ce2f98f12a49349249b154b180d6118c20041358e9204d2a57c179239152b6224905ca9574c4c23854a98d9a5082a53d2510f92453aa52c22b2099528e2f99256a9430c2c9b9549f8066527611a9332a9370d6c1a48b3aa93300fc91e549780624eeaa4ac03925d128d651a834f14494f4613b80a2a64f03d418e80fa8b6701ac23183d701224f4420089890b664c9a9b5c583234d4aae035846307ae0244955533d846201ea955d3d1267a4daa005c00500164aaa9f1c0d106664f8a2b8c5710b75524e1d99020a1f743ec87684fd239546168c2928ea7eb4fd43df549187aa060c3668e890956466ca47c42f0a395236410932e8f8b3a242c6841c8f771eec3e2537789ce4dda882c05b220902d605a8c24a91700d4118902ca5b700ec96d54899dee098474754878e7647da9c5d38b2081521622384451a5951ee0a38e6a9d3751ec74d50af8cc242ba6e9cdd3029a05646ed54838926133a8a4c143027a059419c46cb89fa38ca0b8c6cd02e11b1636286ca946328c452b86f714b1280e501833715d1280e4ff8141140645241ad8a08a90305d41738386a8ff129406980f4972b2e5c5ca85c3159551f6120823b06050cbe0cf832f285151ee1308efea8f3110c2384df59bea09846f054779ade09846ac54758f4e0f8aa39c153239551c660e8261181951be16882a585f20a928eac283044247529cac0e107c94c7698e9395083550ee22c855f28750a9617b82a4a8cb0c5402c905d014e0814a3251d583a20b42635c55d0ab631aa36cc6d90279005e013801725de070407d51a3a3aa147436091a2a70713940bb9382a8db1aec8a2546b88721472a34c4471b91519e01e9436a8cb04041cf90928f971f2c08d4d81a4a236023cac55f0f29518e068816101e5518601e9440a8bf103c1ff53afa75e0f8aa2ec55508e1516e3d387c32579131e263854aa8b315749705457a03a4172a2ac3a70c7147a62248dbca1df0a448f4416b82d643ba8f4c2930605452e89b91e9229605b2a1fc0b7287d514e0ac814d1cf1514627b843e88df156c237522da45a1822827c5af22d64ad431a9065209d42fe1c690bf070d2616229877e84d309a416846878d0e2612284d0430a11513e0328402a89b098c74a544b8d6a51262b2851a8c0317ac30050cfa19e38faa23cf8f02a638ba8bdc05922f5511626c8502a7b34f64928543fa87e35daa03c2e7280d510e38e8733252550fe01e943f28834c4c95e543f818e3c82892c703224950f61328efaa80f501c997543b89ca4a72a1cd12d177e4732a1bc449277508e622a80590e4a1ca480e871f014e40a411c8076a45b00f491653c984d24f22a1acfdd093a38a2a19d1970285132e2658302a863126c946d28d08e550be0618c24a85b0be4152423982020e7c14582389cfb1c9c3d28e7ca7a301ac1ff417189d605c428d507d85ce4f420b6c16d20f947962af91e4884f109c7755417a82e133aa15c4472775109e2138f20a247095c12f8eda884f506401e8f3304be4c149dd90ed24561cb439384452602126c88487c108ee13ec2aa86b5084e3cbc0d490210506448a213cfcb2842109aa14c167279d509e1d08371229150960bb851e83b308240ec510f82aa1adc887522ba456200aa11c03d257550860be851ea76f11449db541f81a612c2a0ec56109ca1f8aa0dc467035202baa0cc0b119a5505e24680f4a82b44343ed84dd093a052c282541385ca03daa08c25d0d7a1822a07c55d08ed50360ce929ea8171cec3045409891a402c0795407804e4ac2226c5eb089a1dfaa02c5eb089a1e0a9ebc2e702fe013407b80fb0226009c03d822127ad500e1d386eea8031b7c5cd510b82de13ac051910b0a394ffe01b92ba8a17142c3d453fd8b6e1012885c25322154fd604693f4a7f7097435e93f98bd618129fbc6e30d654f860c0851c825704ac9f053f589ba4aaa14ec2ff05394fce06a802ca7e317ac77a53ef97522b542e18baaa7db010495d53eb8bd218129f4c473224e0ac29f3c80321fb43f482053e5848608f418153e382d60502555c2af05562aaa9f0c2e525614f7e09180cf0221498e0c185188ff7410402182590f4e498c3fd53dd804e08029edc29920414dae4c4802ca3a345b40b484eb22624dac8e853d9a5561efa9ebc271265d41f6275851c8b6316c483e53d58f161d5a9e9c0d102d203d29e8c0d102d64ac29e7c4eb027d4ede04693b6a407480c21f53cd82d225d29e5c04704f947a627591e8a3bf07fc8ef53c985ce05d49e3c3cb07214f1621c8618a787067409f5295893a4a5488653c1891a12c2781cf031d3d4efe223844520113c0e1308f0298ab110c2228c54a1cf439c88653bd807a4eee9158472a77309b49ae53b789be1dfa9dac685096d4ece068816b00a20b9c07d519789ea465a9d8c72727594ebe87e8476a75b1f0499153ab883e10029d4c38902ca0cfa9d3c65d0cc616729d2c10d06054e8e366817d21fd351e2288d46976f168c36f8bb6a74300f49898802a73f0f8c986d0fd2645132608584c89fd305847f452d388ae4c32319d0cb0c6532262248c88a5a34b4c9685269861649a23ffc2630ffd4e762239246a227022488952dd80824b72679c34119e5421612f9084a73700d41f1518980da4622442c30d11094cb6023932ca543113c9504ead88c23ab22eac67b0ba9) (ReplayFast.packedGroup 6 0x40c24480e50982426408e5553891a4882aa8d52b21961862aa7c0150279553630d86df21962e6aaa5c50f09611ef62f584550f79552626c85570ca94eae80e92de958701ac23193aa9017202c89647fd95861ff437b87010e062eca595c6f30dea2caaaa3d01d229d1cee39d84748f331e64008840922d617ec1f6848d1aad47761cf81010e312e7e2c791dc95a7550c5698501173d551629f8bccaa872eb4aa0c6f3175d54fe1f384b2aa7b0f641ea851b0971374e5298dd314bd53ee35991469993332466954c587da1672a61ccd51dda095c74b517b8d5a40ea5d1c44922f52b4e5d884fd17452b4622f841893fb1124a7d49f593fa2b4427f84fb13e927f65698ad909fa27f2568cad113ed448e21d8435005933268918cc8a8f710ec28e4cb7888a43f25e3cbc719ce08c465b54399cfe37640aa888aa6b712746ec488b99364d6c68d486b873a222a434c86910d600b2502ca29140a295a568cad10a022b62603cc071f254ff67c9855b1f1d2966a6294c2940b0d4c5024a5594aa295c3798a58a19b01bc23093fc9ba71bfc5304c9d8e5e169a40dc4fb10361afa649c4350a3132366468c931ba60554a3d4c93991a324a58aca3b147e1bfc520490d921a0da41aa8af4921b2c541a88b70842f513c1ff8461042d23664a385ba9103049c20f486190c22364486835111013236a1c90cd191a054464e50cd82924332a1cc1531ba5293e2ae8f909493140427f893e93d700c4a1c452987420ce2292c5250a5229242968a588a5314a42938a4e8a4b27944f1852513d554ee1fb84d0aa73477c39e480582aa2012a9bc803245e4b8aa9ac5fb087d521ea439250aa6700dc8dcd1b9225954c622487a30f4e40743d787c3241654be971852708e154b628784b2aa571aac37455298c7e121a81ec211054507ae0a78d4c83cb0244234903c80eb00d403a400383d6000c0f254e5aa4e3aa4a728c16aa4f549c7bb822b18d9549e1168231186915be2b781dea3f32d4c1a18b7c8a7314e48fc54518cce198c27b45758056077c33386630aea5142a92c3d708ae10fa833c17f20cd548e0c78af2a02f00dc80b51dd87aa48448ee5479a4161f24a3c5521834a06ac9f2551fa8ca01da3d8c0310f624a82a8ec5f308ca4692a8dc14526fd5466217919aaa2f02f420b51ad82ee466a80cd1ad20324b7aa8ad4872621538622c8486a7371a0483d49bda73603844de539b932e039450c429985323eb2833c27720cd41d6a5d814f25e92cd695b871d0f4a4e6a578caf1166a0da41b18b44966b2bc457f836715d52bc61ae836106b22bc2588c39d21012c26584834b06ca0d8c5174b09961228541b48b3e96130d4c1a88a22960f0d941a98b3494e31174243447b88f6159a536c6fb15b922e646888b905522392535ca6b160e29b42968b1094d72c24535852514e12c26293852916110d161a2835f06ae2cfa5ded4e120ea2ef45c24599809216629cbc3d300b64e5aa89c17b23915446035941aa05f00d4817550f8092102c03280869e033c04a86c22b29cb08d476c4f01987e08b46084cf399e63c02a70c6db29c93b8e37d94e08b63095c771423f847e16c29c9c0932725207622a881ca4e3158493852ed86464bb21d5c0d107550b7e33a82dea83b06aca0e41d98ad607629efc06127bd53b633d93c0a3db0434a76410b821647b2054c44f015144d62329134a70305d49c0519b87aa466a107d1db041d187e228861eaa171aac21f5161a2c21ccaa84c8250a99541e2758053095644dc83981b9202149c62729270aa0b062494f55038a4e3e4a226c3d308993c068428f00a45700f491550fda1fa11caa80c043275d53fe01a822b00f14dae2bb936a8fb70f8c3ed8506a9fb1d4c0cb52b984564ae2a7dc47324624732a3ac03728e953e6832829aa9ef18d48328bcca9eb199c32f84b4a97b098c2f594bca2bb10448ae54f380a61f72a78c40d22b9481e22a9206a9df0ff436bd2b50dad53b629c86d6a9d7470c07954e98e4e4c1272fce5f1eaa063c6c154e78c5a0ec4375515b84ae3a5215ec2bd22b5539683a94e5177b1bec5de54e58de62e0a5dec7011779538e37a8b7aa9c31bcc37c8b7ca9bf3d447b5849d1c11537657d8b150dee2c5a85fc2f707860ea485f476b8ed640a28e8c4ab23a1536e0c7917d2032482a317c62f043615c29f1c4f527c516662058065244616628d1cae3234553669bf86170a39535e23286530c6d535621380c8a5d70f5c97554d384ee4b5a931c55f24c553462559382a99f1c94a5d54cd80de415211cc725203a453c11c54cb83424a7a8b0c727297514ee8b0853a8b33166489941838abe139436681830a3553260a790b4a98f027c4fe409d80620272976c5d70d214b4619186790d250b7e18580e505bd3d1e2eb9052825704ac12d82571d6104ae7a382611d41048e25980d10256024c830804700c64b44091830303b600b43429146a5a312cc0689061237e41f4258848f25d92ba65318a5f0df2294a512cae925a2289450a8345142d28961ab834b14495306a608a1a9dc709847714ca58ab6530a649ccef1926052c65254c58ab2156c7ee54c39fbe15747f954c186960d8c51454bf88864ffaa5ec6b7222914ee1ea92568a6b14ec29a843ea977053c04b54b9829a096c04e54b7892a042c06d50ad80b242b2a5ac67b0d25)) (q (ReplayFast.packedGroup 6 0x13f627e885a8fcb04c43f244fd8a36006401480f3027e13f4409889090b720ac8a6885f110621bc185926901ca425c446464d8a36006401480f3027e189c316864d114213f443c882b229a217c42d820b073a0404185909124d113f627e8dff1063039c07088309143193400c802901e6231445088912a7a1bfc33d889c918b006401480f3102621bc342953c9027146c00c802901e604c46e78813108e13fc72d481381be23fc479953d0dfe19ec47e464d9076255444a88f710ea259c471810104160e7418580df060b4094446427b840a27e210ec1bb00e60dfc1be836f06820b3c1d3837704f60c149688b3d12162a0c5168b7312120c2c08080df111a1dcc3bc8715023201c440986630d5a1aac41e8b2105be2db4313926d0c9a55f410e864f283609dc064483d859e18b4a0191e7053d204ea7386eb1642189c16f8b6c901f038471945e789fe037c719430580e60dbc16783a703960ddc13d89cb06fa0dfc0e8955d139a26544e484ff1376147c07b89c701ce38ca13dc1cb04f50b7e10591dc854708148ee427b80e60dbc16783a706ee09ec1868317137509ee0e8807306820dbc1be837f059e0e9c1bb82a3167228a4540827b13910b1e04285e725ca09cc85c42a3868220f44d686ff150a2cfc13dc1010cde427a039c2cf074e0ddc12983b7079e231416681c703a2072c0dd8305104a09ec34c86a305460b1c039880f05be2ce45148ab51392037c2e1810110250b7e16f883d8dfe28ba16fc2df1359203e4078a6685bf040416f86ff167d0b7e06f88130dfe170c55d4073967a272c55c8b67150628b45b980df040e040433984ff06ce22347a487730ef21c5c8ee87150e9a207c159811902be1afc3b6807329d10b1e13d86a30d561ab416783a706ee071c16381cb037620940e888c505be23e4a01862b087e146c4af883d14b123e6356813f0d461aac37188b728920304abe8029003221fc0798c8c8fcb040419642df859e0e9c1668377058e0f3c13d86ad0d5619940e381cb03760bec0e882df28061f9423e88b78c26193a45ac207041627ba44bc101262d1f962a5843f07ae134216fc6a30d561ab432e86650c5a18ac371843f1b86146c014801909aa03cca9e87e5107a296447b88951076238c4a6893f073a0b7a41ec63f018209fa3f2c8c10dfe22d2326c62724da4bac2df42a3859e0e9c41283cf05f2074446282a316c6189c2e590548547184c13d86a30d561ab416783a706ee0b340e382c7039606ec41283cf060a0be40e888c514a2500c326864f0b82172c05c80c12afa0a8c140896f112e22dc41e88f903c21f92528c13f0c4e431c28d887912de25cc1aa8f950d6e1bfc7358a93026229424f0d0bb0d1926b637f89cc902749bc409811a901f29e454189e1135a2a142e18367101d162e021928c84f7184c16783a70dd61bb4163827f04f60304329857b2046431c2c59146a047162c8bd480f8cde037c407926e96df1bfc53f47e5873a04043f28a11040a483c9374b6396da2d8c37f8b6f0d46408a1bbc31906ee0f3aad6c47f2b57176420a421b8c6a086c31c55a98076098404c559d8d6e1574ace55a78be618f431a55a584ae3332580c2891e2527fe1a789fe95fb2bf4580473b8aba1cec8b9536ba6d607927f8d0730b2a3fc2ad1c03d2609568627492750a39567e22490f8ab3b4c04aca559b97562eb43808b78ab3343dc8e25597a266128c25480650816012421d84e9244619a2acad0f72609564e024841307da15e42c484a315c61b1428d5479831251e2ac8c0c71ca1480e5719202ab1f1b3432646478c8e115c2068486ab1b4c1480f9034a687095c9dd4bb3a686029a5bfcbb3176a1c045bf507b8c82497258ecae3094642748d24b1b828e055473f4b199c66053c6ec4aff87ce41ea57ecb1915fe1bcc57e4b198df61bdc58c4b01963a2c043808b1aaa3b08b415b536b89ce10ec217936aa6974844a8e417f82fe4d2aac5c4f32655079e01b81e6a37708ac01a956aa30f0bf417b824e8fb7186435a87da902b00f49ae825323750bd62a0918685bf03940818317040a0bd43c387190e2a20543b9811d24de08c416f432d873a0cb40cb87550f1d188e1de82550565140e36f8d470c4610a42d0852f097a513a211c7a90f4e410c3e184230a0548de0009236a46b155c26c9234a3c7155c26c91e2a32b098c8ca558984be47dc3fb8801203a44fc81a80012609561e29882830db618e2ac2c065081e021aac1c41f26295606249853f09ed1f2690587c9100555fe34e886aaafb116421f557ba55e4b7a26fc235266904d696f818f09be033409a8732aaf312542024571928e15c2abbc45909da10faabac493265551d602c94750e6a4b12ab9c235269d55c622982890dbe188a8abc03722ad405e02c9016a2af455c95b4b05960a1fe4565556f80de16dc200538f895616043048ae3271d55b624784b4aad7016495b873120691ee614487f7100215443dc876f0f8e207415986fd262155a61148003060e0adaab3c5f30c824ee28cac03b232a473aab2c7dd00220ffa90bc05b242e01e2ab1c41f25cd558625380f4930b022c4c2555f862619b4934909721c1557619194b4aab70e9c5e655598cf64be2aabc2df212e499aaaac4ef0a914dc6081811e9d730dec1e744c18cfa4dc2087c10f1d710476081811c8913) (ReplayFast.packedGroup 6 0x1a74339821f1622296c3c685e504f61e0232bc101073a082c44b87570fde1e2c2d38657065518964f1898d13ce277c4ee89e902060c2c105839b27aa42022f3c5e71bf6052c79145e78262179c40187bf203a482c69a814b1af1179e6fc814b1e31147e8ed840489fb395c72a8c031b9e3944a4c8e4688fb0e9c03486ad0dd601ccaad852106fa0dfc87f84f10a7e074416781cb06820ddc24180c10c8608fc23e44c78f162c4223eca391432265c3a080e5146e2c5433d8792832b41ac4d140ff846a2bca034c069216e147a034c2cf00e60e9c1bb834106de0df41bf821d037613f43128069032a0f240e580ff00ce032423e866b289218ac2638889113e179c416466baa1649aa315c021002603ca033c3a700ce18ac9a0462584ee0304409864e898f01a40dd807306fa0dbc09f821d026250e207fc069032a0b3c1d3837700e60d041b7837d06fe08740dd84fd027e07440e580c5017a03fc99086270a36431c010801301e641ac3128131023e13fc2ac897111d2082c263462591361bfc44f44c78262047c27f89812162211208fcddb01de32ba07fc0bd00e603140348195059e08740dd81d103960e9c1bb834106fe0f2407f811e82bb056c077815c823f0df41b7813f07920dfc1d38377023e18f42c2851b0dd6418407b823f911603bc58c411f80c6193c31592730ede047c181823f04f9047e08f86650dc62964266942127be0a8a08fc6ed098e19a207fc5c100e21984335865d0dda1bac290861b0c4e18ac31e92730a964f2c26880ff023e189440d842b062e2782215c9ab0856271240dcb57085629f2312c8870bc64ab208fc11f061622ca08fc62510360e6c08f820b061a0c24410813105b6065c32b8c9d0ea520864d98887134d206e4d4842b13711a3634e832c8c4b275c4d8842b8d3a0b6e098832c823f0e6c105871905b501a616783a706ee01cc1a0836f06fa0dfc10e81bb09fa0f240e583b7023e01a432e86ed0d1a10ac41490c6885718b431580670cd6204c31286270616206c064863f2afa4dec425842b10ed206e316862700e2431c9bd884b10ee203608080af85be4de2033c067015d1a3642e90c68a8b0c5c18a8a21110e27c2034c2cf074e0ddc039834106de0df41bf821d037613f408f88130c5a189c0e8854500d2431a10fc39d0d1a087c406474b934a26444c689a316220e6c105830d27a901a60dd82cf074e072c039837f06fa0d041bb83b7105221749bd884b10ee09f4185874b03c20b7c0344813811e431a3b7c57b04f9151631e90c70f2621f208fc195059e0e9c1bb807306820dbc1be837f043a06ec27e81cb28061bac29086650cba1a64355811f105226944c9898d2afa19cc32786510bfe4e8c21f854513361614258876f1331047e1d386eb0d56500c167837700e60d041b7837d06fe08740dd84fd023e2174abe88b68edf206c80a411f859e0e9c1bb807306fa0d041b7837f043a06ec27e94030dd6199432e86ab0ede047c29083411416215cabe864f0ca24e8c21f8545141e1d042c280dd01ca12e4506476f859e0e9c1bb807306820dbc1be837f043a06ec27e90b710791d2e339866f25da299208fc3a70dd61aac34c9403059e0ddc039834106de0df41bf821d037613f40e881cb023e0084009884b01e60b1c39f9269054621b208fc30b068255f43278277087e151423380c900e21d2c08f92770206278a3a5c73f058f0e6c10fc7890655065616783a706ee01cc1a0836f06fa0dfc10e81bb09fa07440e58195133a279452b8a1b043e037407282c7148910ae16f82db8ee6445c16d42c790e649ac151c51b0b3d087e32687730f122c420cac073079207440dd82cf074e072c1bf837d06820ddc15180dd01ee065444989af14f62a5c28f830b0c9a1de438a8911151a123408d80ff060613448108a8901ee1234268806f09060b1ca9d92bf1042087a0cac2cf074e072c1bb807306fa0a8c07b849b01ba074410e837f06820e74098876f13aa2d4c4b289610202204c3a587530f1a056c0ca819710d6114c26c86a10855204e185877705ba19bc7a38bb08edf087409882cf074e072c1bb807306fa0a8c07b80dd03a20d04abf878d0eee204c4e0888d061a1dbc4e948138eee087434e839d059e0e9c1bb807301ba0d041e481d102020cb4290907124da500c32e862d0c9a2d3458f820b25aa1a4c5a8464d86162232151c64d043a0a8c09882cf074e0ddc039834106de0df41bf81bb09fa07440e589d50d3a20e41d390c724d6500c3558521087e0cb42a28105139d1dbe33d92ec8c9b0874151813100e60dbc1be81bb027e373c16783a706ee01cc1a0837d06fe08740e881bb06de0a8c080813109fa037c5a988f50d3a0cb429090c728050a8e15182cf074e0ddc039834106de0df41bf821d037613f40e88a8b0a36224c2cf926a8a3f0b3c1d3837700e60d041b7837d06fe08740dd84fd0c990a8e12982cf074e0ddc039834106de0df41bf821d037613f409f81d103961b6c1db849b0a3e0a8c44989af14f62a5c070830b111a1dcc3c4908314ea1936a7386ab10790a8e09882a31382275407385011bb50a8e0708ddb1ba214045a98709061619d441382dd0ede1dcc15b82a3056513f609f81d1074e072c1db8029003203cc28d864d0dd61974a9e84fd1076225443a8967127e03840988a491bb5)))) (q (q (q (ReplayFast.packedGroup 6 0x38a424e8b8e858315fc30881f908fa0cb42698b950b0e004c30680190cfe164c02384c70a7e2b8c21f897d0882117436086cd00a200bc00a83fb09360b0451e851f0af60f943d1901d0b7a15147c7814d02a634fc5fa8dd700b2541405345bd9f26054c71a457b8af615147c981531c4515ee7c781531c3915162ad8b908a7f121c22b845b2671147e0268cd289a70cb4263845d0d821b340d680190026164c2c3860d0c2e1844269843f09ce4caa269cfb3008e013468f842b09a610bc73e844103c2510c6bb44d397aa30fca1f825b1871131e2c390530c22161c2bf81f908fa0064009860d2482131c28f850f0a1a1b045ca83fb802a15fc2c383fb09324caa1fdc3fb24fa134a28fc97d09fb414c5ca44c78ac2143c289845d08fa1b340ff8051008e01342c38617098e41dc27e8a25039e336470180ef137a28da27ecf931cda366c6788c3f20323862263c0150a261434366920488bb11f400c80130c1a18442638a7108ba4902263c58720a611f436086cd035a01440fc804d002a184427e846908ce118c99c8b95098e143c160851f1a3e38dca0680ee8a3f28fc51d86f9148513f600c80130afe183433f8ae3087d131e2c38593008e10bc2208051009a00bc00a932b093212f42638d0917aa461467f44c78882131c7df8fab1f0638942ad81532929131e1f187a70f8611048e58145288e51746d8447d8cfe18342c385930026011c2bf8ae3263910ae5898b170df22c2a1ccc45d08c61062196c58720a506b60d686a303fe011c00c80130afe164c2c3860d0c2e19fc995832d21960dfc26b8bcd2ab62b8c3be83b10da60e1c0fc86170c220b441cc43a9808e01342c9858719fe2f2c1828cde8737011c026858717a2349c1828ce287330514026802f0c1a185c30883992396346c68e85590fb50e6602385930b0e311c7d983051ea10dfe21f8dc308b61062196d17b2aee2b4421f41ad835a1a8c0fc857f0b0e183430b867f0c220dfc99541ad8d4615fc306867f035a1b9c19641ad8c1a006400986a3008e07e402680110c2e184415083a7076206b499582d12aee03221bfd0cb008e0134184837f0d460044196907107660ec414c82d101910dfe00c801308b610fc5e682fd0b7a4192184c013002211841ff8493238d0c16361860d0c2e18440fc8235154e07fc2bf858703c219fc184838115820aac1828aad07620cb2184c3411562006400989fb06122b041b88793156e2b7444287730f120dfc57083a7065b0cb492d437f8d3e1be44358ad5037e29a2196c01900261bac8bd925486132a9c1db82ab070e2ab41d483050dd618c492d84ed117d0c16570868f14d90b263539574858f10248b542c18a2a460213dc37b06320b049be427184e24dfa123c34706b22cea10fc8eb0e02239a030c09300c24fca10ec68515fd083608083970e31065635490d9226e429a0afc10324cd04ce081955681c719e4976407389ca146a034d2c10135019e16783a706ee01cc1a0837d039606ec034955b0a7e148403380dd01c604cc4f1898d0e82277a099c07306fa01a4aad853f074e1ab4375862701c60b3c0e5837700ce03dc06e94e70a420f2410e837f06820e7409989a5132626444cf899b032a082c0828304826704cc34e815f1416083418b94b51441083608082c72135057e34e864d0ee60b1c3a08a0e8267288c3a08a4c81c70b3c1d381cb06ee01cc1be806701ee0374034955b0a420dfc29f83c903a206ec10e8341041a038c1ce813102020b6c0cb86590d3a1d4c3a187cf097e046c1858b4a81c7556c290853f074e0ddc0718a7f0e822a42071c3a72ab61ab4375862729ce14841bb80e302662dbca5a8a7c81c71a74aad85210a7e0c2c071864d07361dcc0af8a93151a082c081871882bf193438b881f0ef21d34339955b0a4214fc3a084ff0dfe057c35f8a8f012a17fc33d827d22f615ec3c9420d859e0e9c0e5837700e60df403380f701ba01a435694e72ab6148429f81bb043a0dfc1a0820d043e26a44da839b048e22341648772848f0c3418489b31146269a0adc39902b61d343c7421f843a04c4034955b09e23962057c0bd1805019e03980692ab60df41bf90ff09e2019c03880bd047e02ba106c9bf13560414215413394f62d4c09881010d19038e3a08a72815f0e9c03486ad0dd6189ca73955b0a4214fc0dd821d059e072c039837f06fa0d041bb80af141626444ee8a1310b221545088a0f061604041ce869d065a1d0493b813301c61cfc3a787cd0e3206642618209041a1c3c7f740af874e01a435686eb0c4e06ec10e82cf039601cc1bf837d06820ddc05789e7143a29744cf830b0d3a0b1c13d40af843a0e6c039837d00d2556c29f83a703760b3c0e5837f06820ddc105821f015e26944cd8105032a131c3ab4195859e0e9c0e5807306fa0ddc4c9830d048e0652057c0af0a8a203213dc73f24ed02be080830b015d087e4f1898d13be040ca50406788fa0e9c03983c900d210bcaad853f0d5a1bac313851f0c3606eca73806706fa0dfc87f84f10872087416781cb06820ddc064827704e2535c27e85e7043d091e1868309134617944c7421f8c4a0e7410f8a0b1322284c508830b02022c443c687810406091c45a421f8c4a087c4c9899f133604142eb874a843f170410f8a1d0a8a195a10fc30b02020e742e0865714ba) (ReplayFast.packedGroup 6 0xb048ec439b81ee507c079439980a20b9c139817529190dfe2c38d1e8613177c9424305806e4e7a164c6e524350b0606c932a84730be4177932c835b01648c540bb85820144026802f0b26161c35a80bb035a349c6508cff093a147c695850b061106b605d82c100a200bc00a85930b0e08e40d6814505923eec71f83e316361e8c27e813d034240740c4819d200e42b46e042c9809a01442c382c10592164c00c802f0026005430686b502aa053c8678ddd21ca13f421185bd0bc906b616485870b2602ec02882c10472011c00c80130c1a1ad48e58fbb1c4a4a440d6872b0732410c21f9275228a4cac2768fbe847302ec1608051008e006401780130b26161c30686170c221ad46368c4d17fa0f8c0aa849d0f52147c8218c6f2362116418441ad8b0e164c01781e10d6a369c04b872b0472410c7e191450b463efa05dc60d059202ec0d6830900a2011c00c801308f2472c21f830506fe05540a784fd17d90dfe1608051008e2fe427e8b1a860b19fc160801900260c24164847924ea1b4c30680bb087e06b48e58051060a0dfc27e80ef018e382a1bfc0130c1a00641648479087e472c0a784fd1cb102ee18482c908f20064009860d087e13f418480130c1a006421f84d7035a142c1608051008e00bc2c986b507f602ec624847d189502ee2c98051058206b41fd867f0032004c93a86d30c1a10fc26b83090a1600bc35a830506fe3ee47108e711ea6406405d8da286ff19542ac80c71ea906b6184850b0c2218342c3859305820c240d68051009a0064009837f192a33f467d83a9087e0e6c27e87448753116c22b93391a022edc67a439b808e164c0268bcb00a2325433f860d05820c2400c8013087e49d427e86d3194e0ea406680bb2af631ea1bfc67f05820c241bf86a70da61514063839a8a8b0dfc2178051009a006401780130c1a185c30886b507c61ea482185b9228a46c424e8c9e86ff0c2416482c1035a011c0268019005e004c2c985870c1a184435a843f06fe54941cc93390c4a16e42a246259a4a34a45db8d048a8b0f8c3d187a90f5e410c8a285448b7b11e421f45b980a2013464d8309008e013401786b5093a055c28f8bd31f260c140638ce48a3f13642ac92fe8a170064009860d0c6113f6353958a890f1114237447b8ab238b2220c55b1c790fee58d90db1c410c2616480470b26161c20f42c98c2207e424382c90b0e147c27e42c98b7a0fec2aa82c1009a00bc2c986b506120b2423d8cf71a22344c24e84d925fd0b2624381ad00a2011c026802f0b26161c3068611193232545e083e305921e8c64b850b0f5e441465143098b7a0fec2aa82c100a200bc2c986b50612110423dc61103f2121c0d6857f0b0e1834164850b0b7213f2220cfa71c3a18947d443098b7a121c16081ad008e07e401785870c1a18441f187a30f5e11ec27e85a10cae0c242f3850b088231649838fc88caf16f4160857f0b0e16e41648f228a17116c2f3447ba396053c0ac9287028a1844306858705820fec0d6850b061211ec2f3c21b212a18d2285c051008e184428585e72a9a2fea2f3c5bd090e06b402881f90c22179a285c3fb00a2005470d850b1bbd179e5658b9b046a1b7c70680c71c5916f61fd82c108da159a285c6c3265613cc0de813c890f0fec2aa82c100a2013401785930b0e1ad4243850b08463eec80383e3088a4b22285c2c100a2013400a85930b0e179a243c3fb00a2013400c80130b26161c30686b5090e16f42858d150c6355dc22c92752655142e2aa85631c5e3eac0aa849d0a1644322dec2c10b0e3fd2243c3fb05820144026802f0b26161c35a84871fe90b2600980110c1a549422b82c8890f155424385bd1f7e3894312c4d902aa19522ded2871c6d121e6938ca119fe34ac26c849d25fa44321fdc2c100a2011c026802f0b26161c0f0861107f616f424345e59fce38bc7d58fed02aa127426c853e890f17943128d27194233fc68a910d14e2121c3d18c8708ae116c80e8d091a5e031c4118ce68c4b189453884870882115c22d86571f7618c46e046578cae38947e18da71f424a44392901d018e208c7ab4657a50e3514318c3e3259e54ca312cfe71c5e4a1c7d545bd87f60b04028804d005e00542c985870b7a179e68f85e71f664a1c8e5814f219e43946ee45e79f76349c71f91cb028a46bc58d45bd8d6a108c7dd9007088a0f8c3d387c308dd108e2de8ca119fe34ac24e910d0aae108a2dec5e71f7e16f471245e7a50e0f8c9868e428bcb31b45ea8c4d250e2ff22d1c1ad0c1a184428f85a28b7b0554aa44309802618341848dc30d4e4caa2d1c4650c6915ee2d187b08a8b341c6969347190914fe94b910c88fb156432a43fb8b0e414c1fd445da86a3e921fdc0510b260b0425981f90b0e18445ca85a10a7e0fec5c7845d1c3e11f47d7451f8032004c2bf85870c1a25f421f927509a713b4995447d808e013400c802f002600442bf85930b0e183435a8c4719f2055440295491f363ec44be843f05930b241ff445d808e0b04028804d003200bc30683e30f5a1e9c89f87c308ba11f471944c789de4caa23ecc9b17ee5324928935b264638ec8198e3488bb1274023802f07c61e9c3e187ad227e1e8c3d782c1009a183468d8c6124a24d8c85a92dd1ff23f2c0a28b1b1f220c24230915326550fee2598fa51fba)) (q (ReplayFast.packedGroup 6 0x1bfc48d81c9005210d40a180e7111e240c34e83d510ce151443581310f1a1e3c3bb874d02ba13e4280891501e220cc10188ef09660c3406e888c81e30e740dc80e7125a19cc07892d480cf06dc37f843500520c7c0a281d1105a19ac1d380670376072c4678895027a20ec1b482e9120a1a741ce957f0fca1e3429092d5280649b431689550416238a18fc1d1038e21d2187c3a106320db41e741b78372039c4928987074e06dc18c830f06ee0f3c46b882906f221fc014843506da050448581d10376257c28d889d09fe530c09882e7023d0c3e0738925059e1dba0dbc8fd01ce24940db8367063d06de073892511fa06dc18788430c9a037c18fc1c710fd0c3e07381cb12490ba61d390c2836f039c49281b9130e0e9c21a80290ee61e241748843036e070c44e813d10fe55fc861890a85d3044c3bc871501ce249447e81d1086a0f5400c80290376071c44e851b01e649a441b41b981ce1b6c0dc882d05d21bcc0e8892485d306e436d882d01ce074449442bd886e10d41d094fa84070f541ec87a083734b4436d80e71122248423f891281cf0edc07386db0dee224440d865908fe24ea073c0e7076e1afc0738805076e19cc1ea83d72b59039e073819912f5057e1ea801907b200a4aac867b296a057c18f8838820f178c91d40e781ce041c0dc80e7020e080c1db83db07b20f5c2ef86790b9a4be40cc8659128622ec420896d0f6222fc338830f040e253c483810307260d2438c877321c223ec2ee90a0837322140ccc1990371080e1ea83d90cf6057c42e84b08373177c2eb87448333184c3a0415f87aa0f64288886c82b71d543b441078e0221fc0e4880481e303c4313862d0e1e082c10f40f1840619cc1ed83d70b7e1c3c1058207043e1c5c1d882bc81cf1c041db8019005205141b080e701ba12ec3398805103621f407880f3237e03d4174890b0726041c44e83b30a7a49b40af410787aa0f64098815b09f212c2078c1450976201440d887d076e19cc06e83610e020f5c0dc889d0bca0e5c078810711fa12e44a88307111a242c08287730eea1abc3be87190e9e1e6ca73852103320f04142821e8bcb03741b08145003200a407d894505d2140448583930262056a25dc145003200a425d9559238603ea25dc145003200a4a75415f8e1e057c402881b076e19cc06e83610e020f6c1ec84f9095a22fc4858393097203c4421831102b604c444e881323da18b44a8821f0206082c84944b981ba0d840a28019005223f40798307111a1dcc3c4957f112d057e40d8805076e19cc38083d507b212c483086890976539c47e8951043e0c1c446839504161dcc38c8105113a0ecc80940e781ce057c25c83d507b24ed225cc1450e0210d428e89450a0237fa0afc0e723860514443889306c20edc1ea83d70972179470b838b02be1f6c24084148fb70f6c1ec88210cf222fa0afc3610e0624cc478892f127a416c183888d0f6220d43bc89310e2a057a2f2ca490a02250c23f892e8973039c0a28887112612e428089430bc624ba25cc145110e38ca073c0e723861c041db85e50972251407087db039a201225cc3d507b21a2425c45e5828a10d41ea83d90bc9039e0a2843507aa0f6407393b50a39225e0dc889c81cf1c0c44d8893112e227c47b80e7127d227e23f892f01ce23c244dc70107aa23f4073883789662512418c83111e6037c41b48979286039c47d489387aa12ca448c821125a24a437a891a90e721cc490488b911603bc6748149194d222e7098dd5029a3252444c6770e95221e21a83d507b2147433d84b6910b25ec381895a90ef21dc65842e987b60f6419d82e9117d21f621a8029028220f409e481b90361c0437d898a8bcb179428e48798d020f541ec84b08e830f6c1ea86790bae165a015c02b00321d0243bc87712d61bec4af48778e0a1bf44c3487392fe1bf44ad447f87aa0f5c2f1847f08291ec61ec83d70f6121b633d84b090bb10d41ea801907b200a4441851d0e0221fcaac91c30cf620e242cc6f912ed215e21a867b2a7921560e8851a839f006401480f301f6073caac866a90970e8ca2a42bf857e18e2375d2810dd521160e5808690530064414483d8a7a1df241cc0f3096d20b6416883912d61bcc4b348398df21bfc4c5482d9306261c37a895e8fcb225443a89050fca20ea414c1c70145209e34084b88bbb209c33985dd126d209e2ec85d70d7d2086410898b0dfa259a410c7030dee25aa402c80513061c144b3481f8d02552a40dc9870dee260a409c8050e021bdc96c8986901b35c45808ee4900b1c04381895e8fb7210c38088328f9b0be483647b18a6e13323b7c1d10cd51d2e3519146859b22c4166412b825633a466f82551975087e10f88de8e2f1c5c460474587b60f540158019250a19e42ce47418bbe0802387c70f12e51c5e457870111791c3e4b7870112391afe48989390e0224ea346c97f12ee1bec490467392f625dc38089208cd7256c4bd86ff12ed19664bf86f712f5195e371932a8cab1fac2d34631806241fa312c0372881179634484b68b7b08ac9cb45b9a29e097c80f912c8b470f5400c83d90052049c99f454590ce240c1aa892888cf119c04884ef2a69147e1188b348a17040408c44fd80ca517a23eccab1932052c6884479946a108e1a1835b145d0fee0a992da8753024c27591c68583) (ReplayFast.packedGroup 6 0x208a30ec01926ee079219ec6b10679141e26c85570a0d17963ad915e8bc7125c99545dd806a4c4a2ebc14902691736045803508860f4c3e087bf203a1ebc7f7920b26c64a3c999828b0c3a0a34082822f0f06332c2e645d1811600d402d844307a61f043df87c3203a1ebc38f8fef24164d8c947807904160e7c082822f0f021e1c3a987ef0b4e15a43c192a709ba065a2e6c78109ba53f22dfd1dd0e7d09ee95987c9073e49242d2805b2496200c3e1871f0f8e1c4c13d828f046e1d9403d92d50b91168e2ab93288b2f1d4c3e784be8943139c25184a08a8b44c42558181243914e61de82b68a533a2425581812a325362288c035293913fe222952289ab48c499144bb82b2320a241c01926d50846080821088ff198427b4437a81e0ef4894443580320344029802c885b05844ba4423831e114c0a791d687e72a1c53482ad14ed0f6e04984f522b10f662498495238e23621ebc68522e10f5627580d1240a44dc0de851a82db452c366816c878325d489c84f50a510ec63e6938c874b128c28c437980322f34a8586ec841b0c44106909a821b110c086880284f71f24a9b924f020a0842123c457080e0ffca6683fc84230e7c9b24199aa1a3de411a82311d550476183837881cf00c490b40258bd61ee43014019804a0064073410da45e0fca033c03713f900ae2399237251900660158019004a019caae898280cf108c033848307aa0f5cad54067804a1a2c3b74029842218da00cc025086a006401481d10396071c28b80f500562524423888312ce03843654025804a019c240842280cf12ec01280670846120c1d84067804a108c2418066804b12ec08e802510ee06644394025838e0092033c82f10e5009621183d507ae545c08e842307aa00641ec802900ce324c34084d5004a53ac25b402580ce047428880c3084612ec43b8c9309aa1a0421b83d500320f6421680290762009485c864f0ba218ec25b827b01e5009621b83db004a10b43b8406788460f541eb8067023a12ec211843507aa10b401483d7082e168c43c810d0166152452c893f10ea20ec12380e1027a38a471394791a810c8e6f58ed5250e3302123c5a3047d047608e91c3084612ec08e81c9048e00a426a8019074a03d4864868c848f1a0c1ed83d5078104760e4842309aa0f5400c802907ae07442df80f3048e1aa4a96886f10be219c41586750a8a0c1c19180e50ef21c5427f80710a160474426853910e1091e1ea8029003203cca9685bf0d521a640e8824707aa108c014801901e654b441885bf0d521a640e884bb08fe17342cb81bd0bad165e2cb892511de240c419866d069a21ac46583228b2f165c4e185dd0df62404aaf88488bbb23f448586750bb30b74465886a8baf227444786fb1149091e418890711f6248412389430cea0c1c16e87730f1221ac0de88988b9b252c4a286fb122916fe33f91468b2f151442f834711d915161ac834310c5091e12389208a23108c27fc3d707aa105a26ac3d507ae019a268c7d70e1112e601e91b687630ec44bf4423884612e426884d51112039a26ac4b90846244c49987051271134648989330dfa24f2211c4230976108c25c8933127a1be44178938897312e449b44bb8cfe1d2a25cc1991272108c33f874b127a1bec0e88912884700ac49d43c18c2217642cb43b190b2256a1d2c3d507b2207a1cbcf0319b90e4e01e91f286fb3ba41448d74863f424418f437986b622321bbc2fb0602093a086c43507b210b41eb84cd09a204342a740e781ce00ac494436f887249121b6c35908450c9e1d38eb886470c2c870421780ca085a18fc31712210bd61af8b0685d3139493142cf88b654a215ec04b27a50ae633b8792843f124c17a420388c255ba0e7c3a7054100ae35a802a8373023c66440a9806202a20dbc341140506c6230904e82bf00e4887415d88da3292083c3d3280903c632192d280cf020c20b402b81ce00ac033892101e242842f1891281e3039c033802b01e2246c490815f02ba041a0afc3270d2e244a083c8ef124200640148833020e245407c84fb01ca38ca0aec0e70056019c0788921086a145c083c107122503c60e4802b01ce019c0af8915086a219c28e8501039a219c48a8019005220cc07a880e8057074403381b9086a0f6421683d700560bfc1d383a507420af41e1896b121e22942a7867d09aa24044a9834f2a0500ae015819900cd00ae078806702ba20a446984370c3200ac664415d81e2019c19183cf06fa0ddc0e78857086a146c1b781b912fe0d0407381bb03961a4c32e90710a420574482869d0fc9057601484350282216c47d89071286430444c40f1817e06e4167897f078a019c19186eb059e019c21b842d07ae03c415c85cd0c6d03c607880670057470c01540f1886e0b3c30c83cb00ce0c8c0dc843500524db40ae882501e2070c0d88143296a10d400c8029036d03c61e581b9086e0b3c30c806726da057441284350a36073c07841b781f2145c0c3415d91b624041b2879e81e310d4014814101e21e7c646885281e303c44298355118d03c61b4835310c5019e0db86ff0372039c0338673125a246c07886af0efa480441e94e70a6e158c313888f043e245c387839f020a082c0ae8203039a20ca101c31726e505761ea83d700e2105c35f40f1836e1bfc0738067123606f40738067036e))) (q (q (ReplayFast.packedGroup 6 0x137402f867908860f4c1954137826e1c7474a92b9184904de2ff805f0cf2110c1e987490b2e04dc3508747203a1ebc7f792a1050a15a42d3872f0f090cae239925f0f821efc14282870fb21d242cb87af22fa04dc2f785ed25424b8c2d387e70fda1e2c3e9832b202a4a623d0cd33205e2f5a3cfc7c30e3e2fc48178dea8ce719cc991479b97e243ac6f047539b9e463c70043618ea60d8422193ec8ea7110c98c865b823a37f2105d20b1fde4a84971839f041604140cb865b0ea51d5e0588d668cfb177440145a5819a00dc1dd9531031e4c240708ba287ab543473343bb80be19f21b0ce33023b04740bfc0bf1dd5047608e844302fe0eec89b818908e61efc80e920b23a20d821ddc3d524f60eec038817f023a11b41f780b11aca1f146b843bb87aa016c038817f054e0474221846d07de0eec93d880324be1f043df828921e240743d7920b251e062425e85a50f8a0294729880d25be346478645a580e244c412985a51d1212ac20e85890af2182435a8ae327c116967268f1325be346476243bb823a05fc1dd85a51e2215162a281cd1fe116961ea811d00b605fc1dd8f1129a23a747a085118ab61d921eac3d5017a02c45ed43d5888611cc3df87af25c612f480e920b0312017c92f828902fe047405e83d51806463c61443d5a9a23464627417fa97e02f4288811d030230340bf83d5023a0eec2c5c3dd054e11b43cf8c030ae7017c3268c2f10061efc80e87af2416463c9718189185212f468c4511808648f405e87fb185a0eee1dd8511023a11b41f780bd083a3a2478445118b0a3c241ddd4bf023a06048e480bd072b4f9c6064367823a02c4186c30d1b422f8c6c383670e3a1e948868d4086cf40c46b2431f8f464432186c30d1d1e307c77291bb0f610c36221862517e2303424e858a823b02fc08e830d016235b2186c30d0f9e047440d8361016202f42c9817f10061f0c38f87bf0f5e1f1c389910901ba110c0b9937f06ce094c7ca8beb046a492494782b7056201ec2e485a5072a0eec081831e86c302c46b8430d90361f3c08e8361061a02f428880b11ab648cc5ee45118162200c3e1871f0f4205cc1b3c8030f8243c43e3871322124dfc12986090eae2f6a1b0c79b023a206c05e824b20ce012c0b980b10146094c30986171ada200c3e087c70f861d6c884871f06ce35745ec823513f60adc1b08ade86cf473c1168bdf13f6000c1b38ade861b02f40588d5f1b0614445f0411d817e05cc08e8eed0f9e04741868f0b26fe094c02f80dd10061f2492f95370f8e1f0c082828522121c7c05e8573184d1dd69bf861306b31074565430d900a047605e80bf023a206c3e78173061a09c49bf825306b2200c3e087c721e2442438986090d7a3d2460e8757846a172438082b686b305cc3e7881310360c349bf825301ba3dc44019537249e1f1c3df87c3050a442480e871f185a482c11a810506b10c3677288030f861c7c3e3910900be04342d295370f92041460f823500f605cc02580dd0146094c186411d817e206c409879b023a1d5c13d8c0e8eaf200ca9b924f0f8e1efc3e182852212407438f920b020a03740b9859b26fe094c6068573846a0d6603d830d841a0ada08ec1730f36092c40d811d281e0b763e1871f239e306a08ec81b10261e6c06e8803045a54dc92787c10f8e1efc14382850eb64424389901d241604142cd937f04a6000c2e482b70cde0c343ab877505ba04741a083590ae6531a40dc79b1e61204e3cd8813017a206c40fc1732391206e05f881b1d4e206c8758c1a9037012c23683ef054e200c12587c10f8e1d6c88481730146094c40d8c0d046a184c20e8b04903708b487590670096028c60e8253056e184c001835913f5204e3cd8173017a02fc8e48ed91de2202602f855d0eca30aa402c79b1e711f3e05e87ce8fcb109c5ed47dba82648623e7d4bf18491ee6a5f8c688f6351642e88e8e8f43363c5f5902f1ad51e6e05e80bf0f363094a5f8f088f3f2f6c2138c1e8f373bac3cd927b18491e6e2c68e9489a711942694791816235da3c7c4ef087d1e3605e8c1e8f1349ec7b94781a37635c23bcc2a9164505ae0689433104a22fc9d9848f02d51dde1d9921a8bf700dc99a44d389de17ec21f446788ce134a294c08f0a511dce2138dba8edf3a743878e988ed302346a54765a69253fa3aac015243d1d3e232869d0e9b119481d843e86d7095416b86bb06d50c7615e916d063a213a2cbc08d2451136e320826d0d8649721f8c5eb00be022c22183d324a219ec92f92350f821efc1468107203a1ebc26d920b07e204142cb819680c3062414191348033006403044678032119a3a5c01923311d1600c95a08e830064901471980324902087c019021d1c5e00c953883cb00640f247158032474a29ac0190a691c3e00c94a28dd700648ef46cb8032469a35fc01926151a7600c92748d33006492b4697803240e2349c019218d1a3600c88088d170064807443f803210fa016c01900591a2627384e926551a0e130839287bf4a5c1ef467da55e463a33dd3f524a11936224864c8cf30a2492f45f18ab6188c8938474873b0f4c26e808d0f821efc3a487830f5e04dc8be92a1073a1a842b487910be119d612c80248ce30a0c3384673800e1efa338c5a129ad19b635d855d22c64b82335c4430cb3502c239464da69a) (ReplayFast.packedGroup 6 0xa1c1e9927b001d000e03e8002815f532c2b081a124f2042ca84407d83c204746fe8eeb00be023401f816f09d6110c1e9925f08e60a1c14287c10f7e1f0c80e87af0e3e029c95092e30312041409e80cb184a003e0458033239a003c08b856b17c9000e046803f02de4dfc08e8003025e04dc779805f031a023401f816f07de00cc05794cb0ac243fc93881a124f2032c085854d09360dd40e78f950706044c8e692c30e3a0a2403e8ee105ae03aa09bcdef17fe0d84708412f8006047471c8f7107de023c046803f026e02be7a0844318ce3b6c817803304561c6c38f8af30f5e1f0ca974003811a00fc0b7937f04a6017c045812f09f2110c1e981d7015e000c9f8925f08e61f043df90f10f0640743d78605014e4b8c34d839f0a56041424584e30ea2065a001c08d007e05bc9bf825300be022c275844307a619e492f8473050e0a143e087bf0eb640743d780a725424b8c0c48105027a032c0018edc815f047405741d7811a00fc0b784eb26fe094c08e861b015e3bac02f808b08860f4c92f8473050e0a143e087bf0eb640743d780a725424b8c0c48105027a032c0018e94826f532c34c85610342042c88040af9c12110c3cf8472811b3cb405e80bf011a075c09b811d088602bc0b191c91e224c64a5f8bfe811b075c046811d08860b749f68ee5293e307a046c1d7015e02c40ec808d088611cc3e087a5221a35c20ecc0b10886017c186925f03b24c6440641d980be497c097861b03b2503c3e087a5221a3b920ecc05f0116110c1e98287050a11cc3e087bf0f861e9480e87af0e3e443405392a125c6307c082803303b24adc1059234861b047416ecdf7297e2fc213dd49f04f635b216ac4d90aae458c99141d783ae04dc01f81630655075e01f816326fe094c09b82710caa3bea0eacd5f221a34ca09bc137017a02c45ed80b1017e356493d8d6c83171d9c1474137817e04dc0ea81d7031504de0eb839d026e0b547b582dd0f12173492842dd87e23aba16ac1d7073a3dac30d8ea70ba2503a0ebc1d70739082e11985ec83af49ec74a4137826e075c77541d9a03a1ebc10541d780be19e479a418d8cf231ca09bc18d026e07560ea90eb1d15075608e8071293e1e6a09bc18d026e02f461680bd009e04743978c1b10061f043ad8c0d17e230741168784831b075c0c681d51ee2186c01f87150b0a3ce476c81d91ef107560eb81d51e65075e0eb818c83b3174499141d783ae189478541d780e20d9a0c6c18d017a075c61d85851871075e0c680bd185a075605e85851e72202476c418d814a02f40c6844303aa0104946849d184d07561b38c48831b04741868bf8831702f460d417f8a7649c201fc03f02fd045601b851e811b047469a403f9cb200fc058808d023a045469a808d007e045422184730f7e1ebc94784bd00b640740ec811d0cf2482c0c487531a32381a01fc1d9017a300c05880bd0315000e01f870b03ae169c3f7878705aa08a4001418b8ae62f6a08ad27b0229023672c81d9023a023416e818b031a527c702418d817a30b20c5c5c1017a0a9c0bd937f08da0fbc3fc80b1009e04748e494d30c2e184c87f818b046a0d620c5cbf103162f645ef822d029227ea0c5c0cd183a30a40a483ba826f02f41ca8c1e811b076416e808d02f60caa046c17b26fe094c05880bd026e04747028c2d1afe023476d413782f64dfc12980b10cb60e7402794d30316356409b8d6e83173a54046c033019a0234221902f045616f48dd871d0e362bcc0eb81d50eb61ebc0c6818b2542169c3f7878705aa000a1cec0bd18490b760ec817b05ba0cae8e48f3285bb02c416e81d9017a3c442c586251afd0b7605882dd017a0cac6ac949917b50cae19580bd073a193474f439d873a3c4c3c08c1e86570b740ec80bd011e0cac5ed94bf1ae10cae387832b181a3a3c2d2876e865700fc221839d1e1a0cac60f439d8cfa0e5216ec1d902f6047416e91c91c090b7605880bd023a110c16e87a10e3e49821b0d1bb1c890cae115952285bb047470282dd0c9a381a16ec1d9017a0474047870f00be37dc5f88de10ea61cc48184209a13a10fa08ac03300b60334046844307a604520ecc0af1e5904de115902f04aa179208ac803293a1f043df87c32492003c3d7871f251e01dc08a856b041202341e981d90e1a1f443f785a70bd6041c9db84e1097d02be05f8eeb0cb60b7409b949f015d04de09b82dd0cb60cac1b080b31aed0d861e9844310061f042cb85e90f7e1ebc80e85c108da40dca6d8fef25420a0c2d08f2f29ae3cd2195d49f184904de09b82dd0cb6527c1b085930f190b7609b865b1dd6396416e832a84e305e4138432b86561e4216ec04d0e5e02c40a584dd1aee161c2f74137873a04dc05e8e8b08860b74239439d826e196c1ce80bd0d42527c606866b07a6110c40187c10b2e17a4a4f87bf0f5e1704236903729b6493c9508c2f0ce230a21cec1370cb60d8405e949f0e8e300ca4f8c0d10061f04027949f0eb608b41ce87850e5e02c45ef478584aa0b5c8af439d829613742ff8803088640dc336839c8e8f527c60988030f861c7c8178c1e826f04dc775472f82f24f42335c0b124f62f6a09bc1370f21179616b85e50e39195635e866a8bdb17b432a46a1980649ec72341379cb2196c05e81368bdf19b477f4137826e0cae799814b29b6)) (q (ReplayFast.packedGroup 6 0x80c1d484a3238e030c3af93a323fa1b042f9827924ba189c359892b066e20649ac4359863617240618f151a060d649d18e910e8e1d423b3c2572b3d1d4601d87510ecd0d662c2905306b2340c3b78ea31ac2379c759803904b650da3b7c03b0b62026439691090ede1c3c2b08279119a23543828fcf2a3a3d623b7c03b0b621d1c3b3c0990e4e1f0423a87618ab63f323a9c2611df10c6e061831b0ea51d7e562950f04920bec267431ba266102c03290630afa11841eb848d040616142cf81272a1e092417d831b099e4d2c90886e326de18aa3a9c7530eb317247e347538b92030c7488d031eb236a413d475184ae3b9a3a6c5c9199d19ce0a886728e8f11142248dac8e63156426c92948e1b05341c9470b82b20e4a350d3a9278d1a6e0ac814f1a9d035e03180d7005902360b3808c8cfb05443ef4359a9a20d6233cc6fb14c5048e0238127270a05847f4819f02450dae0ab83bd0d7645143cb836a8ce313ac0b382c08cd717340a1464d89da193232dc03b007237a232ac1511955193626990d48c9302f4687462584ee4d72307c0ef029a375a266c42f2ab618e21acc049024e05dca3f84ab099a0d622f7c0d102c246ca2f6c1ab0fc507663db81d88bcb134c3a641d988d2062405681d90a611746655818f1a251736412921a8b93000c79045a7a74e169a2decafd055e2e1ca718b88856b0ad42e483b70e021c147718bb48aeb13dc2ba84970059169ea2884f70cc216722d2c0d301a213da2cbd0411981162e04980d1005915ce3ad87848a7753e431b4527813e27da23fc69d08fe1b4a270c09323fe10fa233cf011e91107601683f5892e036a105c20b18450fbe77482551d25082ea868f6904623a92102d50d178d047608e8cde8317119c0f2411dab4a32ea030c2fd212a419202dc49d2315000e00183f50b1a018429d92f700b64af2030c20b023a14ec25f80610bfe149c23683ef083a414c3298c5f24922e5c2e18ef080ef1604270405b823a44b4018805b0006078422187bf0f86407438f8fef2416448403b82a9040a04041cf9293062a1d64926818a8a773094293c0c30a4e3baa295c2e702ea4ac2293c4bf023a14ac293814504be000c40187c121e2162c2b9853a8b17047425f825f24563c2229dc53b1e5915ce2ca938e8ad72b8c28e453b823a14ac0938527029e056477d800320fa3962295ceeb023a12fc2218dfd0072032a293c11d097e110c291c25f00d1138e92891910f8112fe1fa84bf1e6513869f184af276512fe2c98002832f05646cc814f032d122e12d8efc87eb3c249d0811c87e3051494443bb895a47ba1cec02301d208021cad29d0e3645ba082c10517890dd62ab944486cf0594199813e865717dc3c74003823a3a54001832b285e0d9a0cbcf931a7247d46a7415b851e056c0cb4367888609ec77543619bca39348fa8ec486b3163c2be91a2865708c462f427b80764d0a075d1c51dc9000e001811c815f406c8434003815e50fc00140af9d2a3cc4057827b1e12000c22180eb285e0cac92340eb81d6098c2c28f3a865717342e840af815e3cc2186cd9b2746371a057c30d0b0a0c34001864908da0fbc195807101d6094c20b9489015e4d749d194b32a565004786432b8186307a186c76101d50b762ad8ffe850f09846b7427b8006082e05b8d76819b03341dd41d98db6486a082c0b31901000e001811c80bf155c7ff4003a742000c082805f19c104be95393ac80bf041402f8f73025e0414753803b03b2098c77885851ee1076604c872d1ede15442c291f71ee104be0828f50821b20348144105823a3a5412b80eb888600ec9dd405f9dd603ac02f8f09020a464c0598c24820b3b640598c1500c2161476d405f80be35da075c05f0006338408280b301d6000c93d8bce820b000c6404061888600c4065405f9e6204bc086811d1e121614799805f1dd6110c12f8579082601241f68e95238a00ec39687252b2a154480e85550c06482c2f481891e5e139423280610a961b8c1eb405f9dd6017c30d844304be3a548e2803b0e5a1c94aca91090ebe4074814920b050a0a1cab48104825f04bc79641d78ab6567a097c12f1ede04bc08e8f510b0a3dc42218ea724a61c9c3e09246839f0564a36412f823a04bc0c68ed8825f04747848585025e3cca0c6c257007604de2ae959e825f110c12f873a80c3017c80e87af20520184905411d8006334a08bc4ed1aad04362368003014a0322082c7af00be0f4c2918527032226142f683f481d7000c66040cb84be4eea057c6cd20f5000e05f8002811b13ac8bc407d84ba3bda01fc72f037a553a001c7911dd602f4057807d0006023401f816f2392032c32687b881973c4c74791bb183d02be03e808d007e000c052846d07de13ac0b7804f29a64dfc047860f087e02bc235407d800600fc38a8f2f011a00fc0b791c9017a017c74a85111849000e05e8002801f17a48854003811a00fc06580a508da000c02f811d08860fbc08685a100fa0b749f6800f04f630c203ec16f009a028c0fa807c8197000c2e0824b00be11b41f7810d0b42166c03ec5c1083a4e6491d86531729000e001865b1dd6003e02f808d007e05bc275844308e61f043df87a5203a029c0c4813d0196003c60f804107c5003e221805f08e61efc80e80a70f5e4b8c08292a10f861c7c3e0925f050a) (ReplayFast.packedGroup 6 0x1c946048be3000e053477d43e18be61c3c27285310042006c2f08c1f0b1e15f418dc4bd0d824fda117d56717ce51c4a1b4205816a0474015809103ca02dc38784e909ce0814117844504f647f4618422f816a00ac05b811d01221c3c0f284e909ce0814222803b2575081661b91bd23fa312a08ec22f0e9a08bc05a811d090616bc23095a70c7a17cc83286bf0036428c141847119ae11146408059258a40743df846e823b047418d822f006a336411884870f861c7c3c5411d87c208bc10280b503ca139c27480b723fa0472102c02b045e0c6c05b81e5040a347c12584d700d611142f98ce1090e156c3e387bf22121c4c3db82b1050611a21f0c70b06350f1e3e1848686370c6c11780b5005603243208cd9046231dc2248059006a4adc38d901d20520a0c2988cd6863708bc05a80910e1e3472117c5c9016a0f1c117831b0b0a3c1218dc63d006a17cca1f85b0845f0f1c05a85c90a7e1114117831b07c2079439b827b21d636121f0c27b26ee3d3218dc445006a559c18d83e08a7f0f1c05a802b0a8614fc2d180c88e6f3d7c39b8dae8b47172404881e50e1e13a427391fd1f3d14fe1e38035016a1724ab3831b225a1ca438f80b70a7e08c495b8d728a8702d4015943f0b4603221e3c0b500560f1c2a180c88ebb399c96f8d8c8e6f01648d045b1902a16c48dc4543816a0f1c2a1844503ca1c2c13d93771dc91c2e22280352575150e05a81e509ce13a4048870f078e168c2a1825723fa3d522a1c0b5078e120c048870f0332150a2d1c0910e1e46f477743c7aace02dca1f83c70b46428c2c28283291244b4392901d295a35c22d1d5670b4643ac2228287806a0a1c9dd45a3888a00d474d83e18ab643e21e3c0b7078e1c3c00d84712ace0f84118854321d60a1a2a1c75d233d14c6387801b0042139423085f3243618dc37185b5097a1b1c2c78685083e145c29b9062897b139433484c520c61264251841e88e311842d795a7080a1b8c26290d487c33a6c89687270f824af46dc43c7a87e559c7c995a90e521c7c01a83c704624adc6bd43c7ab521c9480e83c7295a0a0c8518f3e878f36942c28dc6816b02d474a42258c821184112428f888a438c238422f888a508a05ac0b51e59089614a81e52042150c90d41d9864a0f1a05ac0b50056309205ac1d921d602d46bb41d999a602d43a881d9088a155c11290a3050608bc14792f120b90a3e01d83e121f108be2ab84d921460a0c23085af2b4e1b6c01d863d0be641942c284450a4250fc6b8805920ba108c39987371ca61c9c3f09291013214c46fb8253031244e492d93c4844b076466980b50ea200ac06484610be619041538db909b2155c222803b0c36168c99192fb0f7e1f0c80e87890e3e52b40c88193256e08bc112811b22760a3a0ecc0b50056076406443e184ae35b20ecc55d016a334c30d8f310b0a0a9ca1f8d710076112402c923f25c21f043df87c30e4e407438f94bb014e40a495b8101073e08940ad40b599a600ac38581d9016a0f8461941d98e1613642ab84450ea2334c01d84610be612f4798939f04f6076423887c10e4e52ec77284e11ca112f6222806b08c216bcad384050db612f4932470b99a600ac3cd80b70aba1c2c619479b8ea2334c05b8f2f2a220a0ca528eea8f2f151c202478f897a14ba3c6c55d0ec91e2e95b8c768f13112480e87b72b0e02aa3c3c6bb05a91e160158bce8f0717247e6470ba38a171e87a8476878f09b41e344698a4211a40488fad264a06240d381bb0a620de455f863b0df6171a0ecc4d90aae111414a86410e16015c9918fad03b21efa26ac4d525711e0602c870a8ea71774238470d806a4e7a385c4d5207d1a6e22293bc8b2f00e46f3457580861fc229fc5c91f9d00ae059802a87c34ec48e2439380864e7a191ce911df20954773431b9d221d4c667402b817a00aa0f5cd3b1b4a0dac6c941978aea13dc24990cc82cb127429f402b9e420c6c0158165032e4e8cab383231b4207ac6c3432398ea31ec65b8c84832f05943a8802b07520c6c3c080c31b42065c0f5d1bd1ac9065e0cb8f490e1a35320b2c02b06360c8cab381eb28c24e8c7608fb1072605920f5c1eb19f10c8e061831b1e1207ac9ba946683d7112423987c10f4a165a0b2c03b03ad00ae3a8831b0f0200ac19180c31b6a368494383e102ca35948de81eb23950f8669b91bd1a650c8e01587810ea20c6c1f080c306451a0e0a792f525150c8e19186830892530c9de468388921acc72792c125150c8e0b2832285c71acc76a416582ca01140938fe928c64e1406891bf033e066c17193c1219a0c0a1f0c31b1e110e4e12b8ee480571e0418d802b07c21c2c1c98d671aaa36640a6868287271a6c6b2828707251c2e18d87811b420f861f080c308921c2c3c393bc8e1711243858ea71d6a096c9de470b8b6243ea1f0c0c30f05065e2d88d5d04b6356a015c31b0f021e1401580c31b6a1c2c06e938509364aa43d387c307c24c8c0cb470b8e164a1c2d88d328e17439c3858d388f0f16c4754825b1d6d00ae2248323008a049c7f493850312126c0154323889243f419147858f020c6c0618da10f073ebc7a8818d1d811e0618d8cf919821acc63b476f889232022e3c5a10b8d1d462e48f168d67112487e4359829e395218dc58506360d64205806508c244cc88e959720c6))))) (q (q (q (q (ReplayFast.packedGroup 6 0x150c26a8d9e82af001c08e8157032f013c3974157800e047404791c70746055c01581972a4e02c428380350aed065e003811d011e471c1d18157006a02c42a181971ae2137c78741979eaa360c3c08f5682af023c8e3846104ee17cc32084db20f653dc36485af0b6a16748cb8669009e123c0cb83f9273104760ab811d02ae172478c800707be0a542f9808f08ca10fc26b8715006a0f8c0ab85c906463be429a90d708d2398229acd85045610da14ac5f3011e119421f84d30c8209bc14a43df87c6055c2e4847107be3c642c285c91ae63c6c26a870d1e990f7e1ef8f188a4f36b47ae84df1fb511c605f800687bf35cc78e87811e3505a67ad8f4d273e3d720abc00702d2055c1a9c08f2695055e01583df000e05a438a83e30432055c1a98715011e471c26b8c2718660954238822d086d11c65f48c0b08d30544336416980560f7c00383e302d208641258157011e471c230833d183a30cc12a8c2b045a31ac23f8567156a2a9456c83550a4d086604791c708c217cc851863d043105a60038469097a05a2234c08f238e0e8e23085f30c7a16bca7b416987c6055c1ef802b06a600ac0b48255083e309c635856716061aec5c98615172105a60b48c3487272094169833886a72f7c3598c3c8333023c234416998620e4c61b4157800e023c0ab934b08e2001c04783df02d20f8c0ab91c709ae00ac1d1863d04960664259841f158e0d4c3088acc86a7023c8e3833d156617cc29a8ac909f6160c55183531df914d629a81d1159e1bdc55e454d83561b9c2a64471800e023c8e3815709da134c8fe802b000e023c8e384d707be05a41f183a30c7a06642c183d5809605cc05143a387be05a41f18007011e471c26b8461005617cc2d183a280df01bc29d43a38496107c5658199aa1a539411883d508ce05443368d8c82af00ac1ef80070b4e16141d1819902ae05a40478461238e11fc125833d0ace29642d8415782ae11c22d8cad9156a16c427b865d05e6184c5578aa506ca3bea2d8c66105e62abc1a78efa83330e8c00385a70b0a414c52c8567011e11848e3816908fe00ac1ef824b009e0f8c0cc801d00ae1a542d89349207d16c612585b10e16539234ac04f28a2023c356837909ee12bc17b86610c260bb49bf81c101f10666230847f032e1ab423b87bf203a066411885b0833316c4a86875d033116c656d8ad90de62b5a1d1c00707be05a41f185a7009e0e8c2f9808f238e11842c785850b6201bc29d83f92ada4e621d1c5f307be001c2c2808f238e05a41f1858f08c2013ca28808f0b6201bc29d83f9273212bc356869d074516c623081970d5a1a7410d83a38c720a6c17b83a30d2a2ef22d3c169000e023c8e385b10c7a169a385c3d508ce0544238458384a6079c2c145e1883e418a2d8c3e302d20f7c003808f238e11842f985a70b47428c10cc5af06d6086429d419788c2065a288c629158511c6a7281990f0e119a1b5c4610b5e569c20286ad2b010a5685e93c482d30a5400381690c2607ae0b1937e82af5434118815682d30a5431e8007011e471c27883df00560f8c1b5847102d207ac283cda31ea63ee4237c0590a210dae01a846f0a86549c99a850683d70dac87581eb1b050dae7c18f571c4a0dac7df416982d2160e1298f0f1e1643ac6c184371b2515de99a8cb71b7d150e01a853f8aba4eba0b4c04b02d2028a14ac00707be12f42f9808f238e13cc27a84f100560a5486a824b0a7e19fc342861904a611bc2388f0b083e2b342808ac68a7f0f8c003808f238e0f7c8cb856d011e471c27884610be613cc29d85318602133c86641579eee3d240ab8e0e897b118416ac5f309c10a5623085f3000e023c8e384f309ea13c41ef84d7005612f49e290d50cfe1ad48cb856d0c6e0a0cac182d5052a11bca3a85079b3209546c444bd800e023c8e384f107be00ac12984690ff211bc04f89fb08e354341188f5688df079c11881e72a1a53943868f7887c702c400343df800e0c7604784610c8209bc8e393c50d3a42f216ac5f309c213cc8cb90d50ada18dc14182d50892016481487330e6a1f6438f903f1f7e141c7dd42d59b460b546d24295806a0f8c3d490430d6a0f7c283849b093a0c74721851f1a8508963208461052a0894810921b0766496a234c5830aee0f868cb91c6845f0ea473b420580d646720a6c0590845001e0038f20816b406471540078b92001c7648007198202d40a68483000e00ac0648585287e3a3a0a6c0070056305400380b50056053410280c903ca4ddc7474205805602d4003814d019200c4048870f2576111474c414d88c200ac2f986412ace05341f0825320f61b1c3609489040a15f48fe822f15c6128c0108013298a12641fb906526cd0f8601580b7006244b43928727203a1f042348205286e0f82234c14d005602dc32083a91abe3934a5692df050614c4762414d816e559c32083a908c217cc1ee953304a641ec363859d2306472c2b687a30c6e407414194ad1a9205346ae43e1890e35a208ec5c900563142003c02b0b9204740038c5086370ef42ad912a800f001c08e8784845f471c2c78ae2840b559c32085f30e1e139429880210036163c2be85e10635001e08e80b50056001c24180c90b0a50fc60f4007805608140648205007602d408e802b0c82559ca1f83e128e208bcab383a90132) (ReplayFast.packedGroup 6 0x17cc98a8ab30ee20d54566402f883e27ca006c007011e471c0b4802b0012315c004800708e20034833805b1da23b647528de907c6358c3978059009e00ba02dc007001a00241f1872f009e00d46ba8f070a3e3c9a017c05b1d7d00360048e93001a0f8c004802b08e2082c01a80091f1e35d495b871d1dd215cc6fd400d82ae0394017802b07c611c4004820b0496001c04791c707aa0cf42308253006a00247c7817308fe35d495b871d0e421d243ad9109001a078c1b6856714b20adc4fb8f6502a2398a006c00d1e46395c33e8f2482af00ac1f184710012082c78391571ae900be0178007011e47fc8e3402f80120f8c238802b041600bc78380351aea4adc38e87a51e4600d4886851f1c5d00be0038163011e471c27a84f1001200ac105824b0be6012c1ea85a502ae1854017842d0782209419c82f70bde073482d87fc805f118427881b5033e46fc2f78bcd232e0be42da911a801317240cc8e91005606642e48c510b9206640048007005e05bc2c2802e832f441c94f416f8906023c3878747017e17cc78d816f045600d431e8625266a065c6ca416f9e9a156c3a9402f8b9206647488199000e023c004870f005617240b7827725ae00bc02781d518aa4aec62141d584ee4b5c027802f2ace023c38780b10e8e3c6c95d8f4d08de367a0b7c19900561724610802b0b92001c0048199017e092c047870f006a07543a3816f1e3a08c40f390fd1e3607a40bd877483cf1d1c7ae8e612a4636120b7c5c90332001c04780090e1e07543a38035005602fc12584eb02de3c7411881e721fa3c6c0f481eb29b2184c1f38aca83d317240cb8f7c83cf3d746c292b70e3e0f1a0eac5c9001206640ea844521fa187478241d5800e00240cc808f0e1e1e0a0ccc007011e002438791c7074600ac0cc8c0d000e023c2f98009272604741f181990e1e3a2ca86829503aa11140f38e4d1abe4d3496f41e7aa1a0c720eacec50bf635a20ccc02b000e0024047870f0332079c13b92d7009e075460f41e783ce001c0478009005606643878c1d18560a54116825503aa0c6c62541e7800e00240158199023a30ca0ead0fd088a30a20ccc0070012023c2f9939308c21c3c0cc834120ce09dc96b8011009e02c40ea823103ce08c401a8f0d088a394ca918d7083cf54042ba85550b4252a4200821d0809075601a85f32726023c38781e7045607546d38fbf09fe39ca0ead33525761114186419987c607a41188007011e17cc0049393023a00d43878295043206640ea8ef704de4adc38d8e5327563c32137c31b1b4908661188035043209ba14ac007011e471c9bb800884df360c72f844915e5086601a851f1ad907a6003808f0be600249c983e3006a1c3c0f3822b1afa397427f8f3e83cf04747b741d584aa3bda0ccc231006a079c95d84451f260954777419784aa0c6a08ec08f238e118438785f30c8209bc83d87710b6a53da004c0070b92002408e81991d96419c6f3940f0f821e9488681971d790666003808f238e06640b4c16907450666003811d20ce002401583e30332305c5ec8bef08921cbc0279319182506661f180091db2001c08e9067005602fc397802f009e0664a7293351acd06661ef830503aa443426f8de2823b17240048e91000e047438a829503d2066410c41e9801200ac60680091d2e002476c83e3000e023c8e3811d052a135c15a83d503d2543404791c7052a13b426991fd060a0c7601b93351ab107a638a81e8856b023c8e3871509ae094c0f4950d086e3a320f4cf491ab611a4724411d823a00240158c0c823b001c04791c7074604720ccc08f238e01ac0cc836a823b002474b81e9000e04749bf80091db200ac1f18471049607ac1ea831d0392071ca8682b50aae37b40198322856b11dc55f8aa515aa1f1c55582ab0c224424389862d056904760048e97000e09bc1f1825303d2002425e811d26463b5a08ec7c70f7e442480e8e99023a0d4e96f8e46863b3d247558d5b0ce639220f4c00700120c7476c81e91d863aa401b84df0ead0c8e75584df1ad10c166f28ea11abe0af601984de83d300242ae8e8f006e4eba08ecd5b023a35720abc0d109e613d40b9804b08c20e4c9e681b527120af208ed50d0a710026003808f005617242f9811d20ce055c232871509a610fc276800903d2314c5f98c050aba47f4a0a8c4283d30024003811d02ae05a438a802b0b9211c41258197083200d40f48fd71f3a147c18241e9a0ce02c40bc8323046243ac4f98d3d0296354a004c009005631840158007023a055c07280090e5e00bc29f8c468013055c0728007001205a62f9808f08ca193421f40e586a6001a004c0091fea0f8c78580350a3e36d2004c035000e17cc047815708ca10fc26b8715023a419c01580bf02d20c8c11893350a86360c69d8d510aba1d94a07814b00121f043e187d90eb61c7c282933d01ca07a2191c3231eae369c02c878c86470c8c88683df8f4e1f0ca074323806a35147078f4b266905a60158007023a055c2f9808f08ca10fc27684d304ee01ac56185b50cd21b2430c8629204215042f041578056309400385c9006a055c0b48fd5088a156c1918fd70b0a52ac7ce4323806a08c424387c30e3e4adc182c0b11b5505a60ab85c902d2161478d83051e0905a6003811d032e055c01a80070b9202fc0b480b10a4e)) (q (ReplayFast.packedGroup 6 0x2cdc1aa8b4885a72964acd42c9943e28cc4d08a4714960c1c244414188c204f40a0894721be1732160c46102724f6a15ac82505a60cda14ac1bb0a2240820d4c09103a606a40d3819d191a43cc11793fd06f228c2148c06b012211842f993250c5252c4202841f0ace14cc8d2426f8d1e2ef2127d3fd175909066468dd284772904513834f143108be23c8a1514460d2450b422d819206d49ed421d961e2c343808af884331184064806b0a224632109cb2d16562cba0d5d0f3035606940ea83030cd21314866420b96d62a042968b6083d73e3c6cb8ced28c23dfa0f4ca5903760614230862720a210120f3c0f50042134a0f1c461098a13b420286270aa5060652c818083bf3e3c527818483ab13bc9fb41c38ab615746358d251eea412c80341b788c2189caa28404833f11843138796826b014409a419994b206165bf8ee317621bdc5bd416f9e923e4c8f1816e830306048fc8b68830306041ad834f16b1060659c8349168101a67c78f93088a478c0348cee82df122c677416b84360a6c31c416982623e3a0aed49b16aa0d0c5b8413182623e4a088c1111f1d02ae23085f3000e02ac067830323e216dc31b40ab812201444a39103015500a61bb8029049d050e9be83a7243504e61d983af0c7104d601381db270d00a610980288263156cacd41218d024232088d4530caa344206ac881027100260048f20802f34442ac8d12801b465c09e400988c2001c1358009001a061c00b80ed03ee0b9401591db01d21c5a00bc007001a1184320826b002e0a4c1e2921b03921b9437390bd14b204d477d4017800e0024006818700a2030c230826b0b2615fc06a8017079a070c8ed8110802f001c13584610c820024006818701aa01442c98591018615fc00b82410476476c090811181f24184079c3d700d9005e028846105a208040d781c1003e005c050832921de4f0408840a1a9da01b2006c009001a323400380c30c82164c098400d8c82001c02880f303e209ac23081f70056035417291db005a4da42c9800d0396429c83080f4801b1904003805101e607c4135846103ee00ac06a82e523b600b42c982d1052243bc09080a109921f6c00681bd080a17544ab40f3800e030c230864104d6164c079814305261b9c90d4157817642f434e8023040105265848a0913fe2802079c00701861184320826b0b2601440a1829324360f1441286e5144a4cac7c980d30ab603cc20f81cd1721050e02880d501e6107c09cc203024104c620f8a3c823b2ebc5d586fb16f103967c9855b14a50356028801d004e033ca3e820105ca0c0c8778e7a815701444a380a18606476c26483ff27be107a036c41f07fd002638a800880b7016c57b82f5168a0d2c5ae400981261184320800704d6164c2bf80c3001201b426080e50156005401380d528fa46ac2c883cd232e1d2c050814503920544acd40a1800e1184061800900da039432080ab01aa51f41358015004e46ac1e682d10506024c2bf8591232e1d2c34384c1016e164c2b381d3031204e4050890d1ba5039613581f7005502ae260809308c219042bf8591232e42cc3a580e5035e02ac0a140e5812611843a58641028202ae4128bbc80db118432080070afe03942c89197023a001c23080e5012601b412091db0d1501b600384610c82039405580c3001202dc135859300da001c23080930afe16448cb874b01ca02ac0a280c304d6164c0e48130826b04d40a48b5306ae2df2098c13102a3156c2ae8d2523963ee2098c41f026105261b2835f168104d65768b0f06b62be2098cb4716060d945c9406d9f2611140a281c700da0b44141855b08ea1f043df8727203a4b140008059012e2f2208ec293033e19aa072c64104d6005401380d501b20804995824128fa43bc16440ab800e030c0048093016e11842f9864104d6164c2bf8591232e1d2c1609331028204f441283350312086c31c830305060f340de80a115e206dc0ae8a5706ca286a050cf93088a156c03692f1015501b66cc8d931a724a1c63c400988c2190400385930afe05840048293033e16440b5921a80571904149802a80b70edc1a28af680130344028826b001203ec079841f158a0ffc00f806d28fa0802015d21b074e0b42006c4610c8200341498776801b4e948ed90628013034404982eb05ca465c1d591db0dd5001e0048759000e023c2f98461001a00ac31e85af2b4e419435f402b800e003404791c709d217cc9c9802b20ce09dc0c286cd005f00bc19f802f05ee0e848458390805f0e3c1c68319211500ae004802b184600342f98007005e4e4c29480091f1e04c401783e30012001c0068529011e1c3c050822e805f00240158007001a04742f99393011e1c3c8e3805b067a3a4c072802e8263395c0a48dfa81cb082c125841f006a395c55981311aea3c942298af2805f082c125802f1cae02866ba8dfb026a3c92017c181005d016e003808f238e17cc0069393067a00247c7802b023a082c125805b07de2a7c0508347069a0d545508a9d10a22aa2050c17b13d9016e0728007011e471c2f9800d27260cf40048f8f00560474105824b00b6001c00685f327260024015811d0416092c20f806b011e080c98a92e713e6077ca5b80a10059039600680070302023c8e385f327260cf40048f8f00560474105824b005e016e20f8461011e) (ReplayFast.packedGroup 6 0xac34583f91721042600385910d1d03e66228c5b18b21cc45fa40f394be1c1451940ed81da11f4077847b1c5503b62ae855b023e429422040e395fa06143fe80e30b7a0abc77186ff1715038e07185590aba3d9a071cf750ab63d92056c56705a501a65d78bad0dee2de202dc3cb07120eb4357800d87961a82004c009017a002404791c7000e00342768068801b001c2c9841f015a1844003800904ea023c8e391c902c60cf40b980b1261e071c05f85910406038c260869100b60bdc7a493fd05360032071c0ad0c22001c0048275011e471c8e48163067a05cc98781c7017e164407182ef05ee2f340cc40e380b63d249fe821d030a18b417c40ad800e17cc0048275011e471c8e481630b2215fc23085e508fe1862014ce2d1fca05947d440278c5a524c5e6400d85f22c0a004c029000e009c02385910b2615fc00690b30012184c30881c7061a02cc0e58c8d015a02141008023238e0cf40a481ea815b001c2bf8591008e0c340329063010e52dc0f68868801300a40038009004e00340598051191a071c3e6887b0be6118442585910afe0a6c2f284cd238d020e0328047005a178c8e3400d8052009c03280070b2215fc00682ef05f60c3407486eb07ea471a028c5910afe0c32006c029004e019400380470b2215fc00686130c220c340c38f4700a208040418023039a471c079833d1449014623080471e8e15fc2c8830d0c2201940f680852676418c31394b700a1020e3088613000e16442bf85f30652080407680230356078c034c4d326550146493802c801b00a42308027000e16442bf85f300d2070482c8081010607340da8203015a02ac0ab901b001a4f143f182b500a102b62c8857f0c2e0c341204069804e02cc01480070b2200242bf8069000e164c259846100ca17cc07c80e3021e090c042868b2676418c056849502122624a5b932b09e20cd409f410f800e4cb4032804700e211842e485f3010e02ac0ab853b278a0fdc0a08c8d059103e600385910afe11842f982530c2e0c3464682b5045d038e0498c8d10f502b60328047010e418c0f6810f27c900a6014802700ca001c0238593001211842f980ad03f60b940e581f703e2021c2c580e30c22071c18783cf26fa02cc0e881bb074e18ec1fb854d14b207ac5028c0714d60d4410540e388c20b940a140ad8052009c00385910b26072c0e38047073500a60148027000e4284032804703e2162c17280ad01c618440038065008e16442c9857f0be6049c07681ab03c64cac25881e681db159c0f481d2815b00a4013800700ca011c0f880ad01c703b407140ad800e009c0148461008e02b42c990bd0d3a4184010913c81c703a401640ad83f64972014c029004e001c2c8857f0be602b40718611061a07247a380f300b6209419e89191b8503ce491830703bd038e0568029000e11840b081c901c6055c85e85df12ae1a72071c4610be60ad402d8f8f20a6293cacd40ad805211840138065000e011c2f981ef0c2e184c2c582b5035e0724829805103aa16442bf84610be6179421d80ad265501460c081688053009c00380470b22164c093839a804f001c2c880090afe009c014830d030e323402890b301c6001c2bf8591061a184430980c903a206ec03581e503160a640db833702924ff452a40518052001c2c8800900a20bbc0f881ff05f6032406ac09100d610740f240518052009c308800908c203240b78291035100a600480270052001c2c982188053001c2c9800908c2032403581e5031600a406980cf099e01b2014c0c900d6024402886eb22464ac41168134804f009c0e38028815b13142a54029800e15fc0148591004e01a6186818680530024064806b0122009c003802901da1baa014c5f308c20024064802702c20ad4056806b01220704034805b005101a6003805108c217cc2c885930afe1d2c3a7869d0b4a03cc07c40299f1e17cc2308007001203240138161056a02b402882c10382072403492ef01f208040698029064a4cac0ea813080d3001c2c985f308c20024064802702c20ad403581450afe126c07981d500d102b601381c7004e001c2bf859108c217cc186818703fa07ec0f781f5001203240e0809100d64634160802d052e033c1819053065102ae00a93dc8143461c1908028804f0284003859300120324048806b0156009c06a80ad0dd503560558007001202840648027191a17cc23082b5012216442bf80d50e961d3c23f40d582923bea013c09108c217cc2c8857f232e06749e1874b266204f44128305002a009c06a84c121662ef206ac201064a0c845de40ab8be6002406482c1000e16442c9805101560354172839a8143001c2bf85910b260c340fe81ef00120324048806b005a0284056d4b70bc1028600480c90be611840f2800703de02440fe806b005a125c2bf85910b26094c186818b09ee1ab431c80ad050618d410d82c1056a185c0fd81f5015603543ed80a106520744127823b07ee374c0888c070386082c1aa8bac849f4ff4127954117550c3604983e0860f019423086270d1a1012182c3930d5e0cd410d8302821304e4084416f8012001c06481b5204218a4a588593083d050e0a183ce80d33e3c0b7806885f32dd41558b2685eb096c66942eb9f1e3e4c676869b1efd08be1178f8f149e11dc3e08727013633b211dc23b16be))) (q (q (ReplayFast.packedGroup 6 0x1244098813307920f0c0df914923b60cfc375838e82670e443758065019104c6139817d26ba10f4a3585930862001c06193c7083e07fc2b894ee81c709cc2c8857f0b2610c40038131087a46d409a879307920f0c8ed81330396074452c80e2826b001c098952b0b2209ba099d00d2af21a2a098c2730c3102b62c8868f0159016e1e582f70d2204c416882f100b62ef2098c2f705fe0f2c8448bbc825b10bca7b411789de045a01fc163007d047e188850a821f0dcc0ca410988861d1a07cc093086903ce18c832681af114428140b581161ef2004c1cb001102be32f86630da5005e5558779157d004e009801681431054422402b808e090c0f680d727c9008e5c18a3306aa2d6a00bcd05192e052c6544007800e1d42009c0ef1bf1002602392ad010e0c648b440078012161c00340098be6118400b80130012008c36086c7000e15fc33484c509ca1c3c01091e10a1e03cc07c854b219a414c80d81a52a420c0c0dd80e90651008e0048007002e0ea42bf85f32746507419b81d509ca158428b90ff035e0f5c68c401788c2004c00380090afe17cc00b802b0d8e1b043b88ae30cd2008c0328047038e072c0e8851928fe123486483ff010a185c100402b8012005c0158083838e2152015c0090d12001a014c60f0ba231fa00bc0290c22002401486c7000e15fc36086690056020c00480070026011c00b905301420ea483b86c708760084048806508c217cc30b89570a26143c0e68a2501ea12640fb8239010e0fdc29d40a18042255c289850f039a250441f887b01ea038470a4029800e1644041802b0d1e00a430990a88053001c2c8868f002e004c00483a924ba118401480852676189c49340298142249c491862d039200a44308f4881430cec4934083800e00242f986891b8501b66708d871ec6519c7a8402b800e00242bf85f304e61b349ae859115c6471c7a392cd0efa249a014c0290056229c15588a880570abc15688c28053232445682a911b9005e0618013800e1644004857f00262b8c05a4013800e164c004841f0afe11842f9864110ca24d43b84009800e005c2c88009021e1a440098029078600ac2f981cb01424f946e181a500424622015c4610b2617cc0e580a10732370c25981d1037600848f086570a9d00a600380c30b2600a4015823d08c2019405985f30142370c010806d0d86184499584c501f202bc29e816a80db17cc03280a11b8600840fb827324ba0e441c481c5036646240f18108805709cc2f980a11b860084011932f0966478499586c30dc6249a014c00704e615fc2c8804708c217cc01481f7047a00ac30880f301420e2499585ed117e132caaa402b800e011c2bf8591061a09cc01481ed03ee17cc30c86c30106008421d85ed067e0e1c0408085035e4624107402984e617cc050839d1b85004e00380090b22005c08786910026159c0038461018602cc1e180290c2209cc01581f700da0c1c3bd82cc80db001c1398a5903da07dc23083c3018602cc01486111162047c4b1895d0de625a2015c3c3000e011c23080650166030c13980bd0afe164418685f303960e640e381bb0052184401580e9060e07c40168989047e1494797402b808e01b4230806501664cb4055838f015e0a6c3be92a4805309cc2f980290c31004e2b380130055047e8e386b10105004e3088007001209cc00b8a590b22043c3488013060e0612036c0650406406c043402b800e002413980170b22043c34885f30c321b0c01581ed12ae020a015c0090be6001c13986190d86005c52c8591021e1a4405980c3017a15fc186859312ae04748e380830db61df426b81f129020e1c0a2806d0055043e829824305c20f24096832882134cac19893e481c70e640e384b3173a374c5d689d10a02203a05dd543175501b65bc8b0b055e2b5200bc06d002e001c00480e3017503e609c86e70aa503ce23084c509da152c6e185490036067a071d4af000d02ee0c580c8814313b4263406d802e0024003857f08c217cc2c984db2656164426285e5003601b200bc007001252bc003800901c6005c139857f08c217cc2c9859101e61b0c05d861106f641c405082010c6a19a400f802307b201b2079c0070b26002400b827324ba0a5406480e3802e002423085f30c82136c83882be802f159c00b402b80563d3c72f828f1ea900ae8e58ce323964a5464840178056005a05ac5f31b86079404780c880570144003402789e613d49954017802e001c0048593004e1b0c308802b2656471c2499563016903565d28b9d169e04cc4e840b5800e02ec39780c88053496c0b54027800e00241398029000e0024139925d0026471c2c88017016a009c07980e303f207b41bb80d481e74284348838905ee1ac419f40b5800e52bc064402ba0a6255a014c2e702ea0e42009c01300460c2449140178ace02fc0048109002e17cc3208461000e21940a280290c720a4c2bf8591061a136c9958957238e125c08e938101d900a6139925b0efa4374015401782121904004802902ea005a014c0f314a5005e00384610be6190400484db265604244ab91c7092e09cca7b84d70afe164418688650d6a08942c9810f01f200a408f80170ab239e405a8db2823f123c24b85f308c21904a7b8957000e164c08e925b00561a2c1fc845d1719043e2c981510c82255c230811d24b6) (ReplayFast.packedGroup 6 0x1efc05e901d229e30f2086c55b1d863ac499187bb26ad03b613b906702f255445d78b171666074485f8b85207a0abc57040e3806a35b401a800900863a2c0038cb7088a3d4c99187bf203a02f461880590219018e0038f348087018c68e80350012010c03180071ffe3bbc6bd8447000e0a2474c8257238a566439691090c460acc9fe87030d9a0a7c59840638ab6111407180eb01da018a081cbaf28062de2076c6b30ab61114acc8ccc81d700d477540e3800e00d4004804301c63a9c6608d59088a156c23a87bf203a1f1c40387c10e4e0a2481a8c891a8e000412985e926ba4aec09540e3888a156c74f80e30ab63dcc69180e580761d9a021c009006a001c02180e5088e3a640758d8b190a36fc2ae959881d73bbc66b818d1e6d03967bd8edf1a5a40240c68dc880c7566463b4043808632dc03140438012356401a800900c6010c222855b000e0324753828908ea1efc80e9207206a4704000805d196a06440c4855b1d4e1b7c22292e92b3e0514129825b29864ca4072812701d61bc4319842d1c9503ae5d789db03a208345c240e5888a156c9948dea808711142ad80071dba010c071cd912b32322a021c0071a46010c2ad87671ee5018e031800700124c7c23a87c10e4e3a3c01a80eb199900d605f80351a1e00d40718cf91a3a030c24385dd179d038e01a8009198100d6a1f8034810f001c7f140359f4a50fc7868007006a035400480c30ab64c7c7db86df010e038c6c990f72b51038e01d855b2912567a06ac6cd277205f413683cb278e54ac8e18bbc819f098487c40879d62357c609803108e64ba4acf87c706d20d742684085a1962eba01ac0c31e4200240038035010a50fc5e78cd70e1a3352042c085088e50fc9ff8bc2810b50fc6634035800600240038063263e021c01a84750f821f1c3df87d90fae40743db8085019e33a467d8bcb18f633f435d84d900b21b7c85683750e0e1c24962852f03260644869831305161f52067c4750f821c9c01d9489013100d67e08f851f7a313c6808ec70d76056401a9548810f3334003800900c64c7c747826d00764ba40a2863300c63c4c78686df0ace2eba042ceb11d8a3b0c0e78cba803f001c5de90a901921bbca9586e905fa0bdc33286ad20aa09248d2846b0816543c805944e801b09b41e595510c32163c5de85f70d22428417b800c8013007c00491c9000e071c98790cb065a0102040cbaf152a14b45d2406d80da281c577834d15e901b6036836306a22cea036ca2b0696287a014c0030ec1007e00f806d005101fe58986fb15f501b60bb8135008e049ca3f80090d824caa014c009003e04d406780072196021c0148085010201fc076942703a2071c0dd800721960b0c9e786cd0c2e1a2c21594b700d902ae020891f0e3100a600f808700121b1c36686c1019e001c8658029284e07440e381bb039615fc57186690a3212340368617085501b603693fd05ea4dd4670406d974a2a545d789d114a62d9429681030d3e0d4416d4041823a010438286fd1775010608e8b850df22e02014c01f010e002436680cf000e432c2c981310156155428981bd279e016c445829f00da0fcc02080291f1d01069d78041007a323a036cf4900da02b61ae835116b502ae004801f0c2e021c36680cf000e432c215937519a5021e00485870d8e1a3a00fc135019e002400380ad03a2007c09c8087015602148658132815704e42c38a590f9a001c86580070c2e4154215937527de0dfa043c1cb073200641e193e4803f02b40e581bb038e0744004942703c2432400f90af010e0b2c17f8593104e296426780d4810f20bc52c90c9000e432c30b90bd085602ac353813b01c63234a6080e4803f02b40048007026a432c1e48587211e007c0428132803f001c00490cb015a074413983c9219204d42c3908f0856072c067829f008e08042c9801f010e2964a9f813d16520aa456a413da9be2e7209cc6770b0e1a3a056c0070012432c05685870f3a002209ac0c9019f161c2c98009019e0ae400390cb0186107c099cb971736074437c8b90819f033c00441318d9a1b043389076819f001c13580c3019e432c20f80ed96ee2e5c37d8b9a81c707440dd81c7027e044457440cfa1a251bc84740ad94b2159c08e40a19c82053c6ef40638aba156c7dc405b94be19e451940098b0e0022015c0031df1002601595130b2600ac00486890105002602d802b0012001c8298bbd21521ba4332865d0cc61b2c2358007177a55440f781fd0dde0bdc90482530dd2199437883b328520bfc85480c900ca00b406d817705d6008e0ae802280b709ac003955120a62ef2015c0ad000e41aca018a5903a202ea009c6ef0dd20bdc32e86908013038ca5782730b22164c003801326ba05f4a359551087a46d491d8415177a0f0c1e580c900560022009d4af00b6032405683c30396018c9f280130033033c2954013815a0f0c13994af01c6016c064806327ca001c15d804703da00640fb85910f26164c1e180072806071c1c7833f0cca45d40e8801280c702b41e494af01c6016c06483c300c6011c2c980a08027001c2ff8dd3002603b456984bf042636cc7f582891ec9016e13980070b224f241e5805b0dde04c482f8bbc82631bbc1e58bbd079609a4a16869081c752bc1398591278a038c9ae817d28d610f48da85f70a36)) (q (ReplayFast.packedGroup 6 0x56646f541439b7a1acc76e4141aa2a478c129951a827b01942058049027a0b9c11e80af20c64154201413d881601242cc9165086615b488e413b80063d6209cc25f244d04d62138d7682670914ac24131800240d202dc3fd256a016a095cdb52b123fe208ccdf70246394a087c5cf22390216899840b010904360018f168207545479a40fb857a37f2076c0031a0500960128d2281d7566474840e19a6656246f840d78f3206c206ac0650922123410b802c815f2624a0480fa8157056482284ba813f09f4468408784b2097c65f4085a2220194342906307b602060328ac5296e1a2ca8740698b8e04a202dc989282d010e6db8ed70cea3ffa01ac4090b5e118436b82c68047167c1eb401388c6102403584010b5a163402785b2801b13ec8764009805e1614011802f0012003430b81c926fd003600480070046432c01783dd001a1b7c043400d8026002400180070046432c006802f03a200d405980430d8e143c34791330c1a3d847c6846b077a02aa021c567001100d60048003000e008c0068445005e032404885670a1a164c02d84630e95004e00480230d9a159a004c0070ab6004c36f86e10dba000c01190cb001a00bc01a80690d8e010c05980090d1e01046de81c70376072c4288a5301022a544e88b4f1312063c06f929f2596377a021c57d008501a6003855b001a008c865800300261b7436f80350dc202bc0218071016600243ce8bab0082071c0dd81cb0f9a4e344288a53152a27442dd8b29169e037c080831717520b7c39f811880871e745d580410376072c3e6906f152a27442dd8ad502020c5c5d485c3040e1fac2d540358d921a3c1a08bab00820e041bd83710376072c5298b4f16ca2a544e880df061619bc2ec4023805e1614003855b006a1b7c009800d000601a4021802f000e414c987807f0dde1bc4a01955105fa0bdc04f8085049202f4011846715822b743808ade808700bc003856720a601fc37786f128061ba417e82f721521ab482a80850b260724021851d003e0924011846307ce2e547c540cfa3360f9ca3d4035800e00bc2ad800d00d200d4067808f261e159c0bd80bd20a60744125807f0dde1bc437480430a520bf432e948f05e641541f38023172a3e62067c007005e156c0068069006a000c829807f0dde1bc4a0182f7215202142c980430392008c00f84631f1901a6034802f0b26156c003803502fa414c03f86ef0de2500c17b90a90716524484540698ab6001c2b3803480b73d84686827b1d9d00d65d6801300b61bcc8358baa801b00bc2c280350dbe00342ad8068810b164c39e4013975e500c865801280d300bc1ee800700d202148658087839207340de81d114c6276c54d8b85062204042b384f90a1e2e8407087cb093d02160038069018600bc042905300fe1bbc37894030dd2554417e82f70cba1ab41359055049a0bb40e480230a3a0f9c5ca8efe810b001c2b3806880ff07445de4069810e02140344035806a170403f4035806a09ac12980bf088a156c0038d2308ea1f043938099225a00ec0618c1880d30b1402dc0690027004cacd4035805e02fc006855b000e554403f80cf01ae1b1c2c980d50a261a3c69181bd2aa202dc06181d1006a016c075826102a602b41ae83631be2043c5a140eb98823aec8758d9c81ab02fc06a40d7800e00bc2ad800d017e164c2b380d5872e2c2a067c593072e2c2c0e894dc80ff00bc00684450ab616140178007017e3e6469780c318e200c42c980cf1db100d603f8034801b00342c2802e801b00bc00380d504da55442ad800d0ace0f2c06b811c814303ac0508ca281d703bc694814b1965035e05b902b054a0762043c103175e0edc86583852b36177c1684043aa561ba4356843e807f1f1c3df88070f6e035a017cf2f1e4200bc003803f0dde500c86583850166069c8109283082e2e5c5cc870116ed00fe031855b0dbe00bc5d78043016600fa021c55b00d6118c99282832622118c035855b08a21b7c3e387bf0c3e201c3db85a11a8e1014214878e807f105c5cd4035aaa22c5a017c03f1e4a00fc01a8007010e010c36f80eb01da05ec8e4802f1f1e0ef414f837d021903b636f837d000e03b47c783bd021a0e141d88b84821b2ccca018b2481db001ca57827720ce05e407680bd0c6615645998c591da242fc115903d15c1021e01f80871ae9038ead490490c45021e01f804301d6021c0718cd10512114436f911904ae47149af84b90e5a1c9411482232212201c80e82b32ae2188490383b90ad216a40c887ea81c700247494087807e3c1a021c087007f00fc6bd80e3000e010c01f8fff017a49443df901d229e30a2071c0351eda00fe02180090ab6111403180e3017a00bc01f810d1ade0ef423a87c72212356412a82b704562f6a086c02f017a05ec222855b0512043423a87c70f7e442480e92072382062409583bd0be20acc6008253032d04ae05e8c1c821b4bc48a7403f806a002401f8cb71d1500fe01a8ee4805f05ec366827720ce18949e285f70a3600fc01740e380c61b7c2ad8043001200d400380e3021a03b436f84450ab611d43e387d71ade4d5c6bc40ed84ee03b4aa88baf162e07441558b84821b1b7c222855b051203b408684750f8e1efc3eb901d229e43f40959357017a305a095c0bd1821043614486df088a04342f88f812646) (ReplayFast.packedGroup 6 0x3f82055d1f514b23f747f08fdf09b202aa04fc1651e31021e00180e11a15011e7c4873b1f2900360068eea807f11140a5400d9e4200fc023800d000202140868133081e04940e681c10b96019499d944f2aa636c202ec25b089500fe059803f017a334a01fce951aee3c848e2872d22120214043805d0ea2003479a8289007e4e8c3118efa807f039412b8f35238a1cb4884828905660edc392901d240e06242aa803f02fa1b34a54851b03a610bc56284fc810f0174041c64f000101763a88045800249cc015403fa38a1c9c3e08045007e4c442ad8db6808b03949fe82dd0512038a01fc1851b91007e043801f1a2d003605e80b31e123cb4669800d250e37f2006cf2d00ba05d409380451e42000400680ed00ca021401f840f0ba6020a042c02b0001020e99d944f08be13244c4955301e90036790800d00020214003915b010502162c3802a801b3c8402e8175024e00343f98dba801b00f4224800d05ce50c407b400d889200f40c3825f001901766698f2100ba001c9ba92c70e4e1f04a338d80810700f4a158142810345047ca825f19d5017602e8ff70fe6335202ec0831e4201c402e80811f2901760b086bd00ba05bc082405d82b20172041c7f519e6336a040c7f319d9017635e805d02de320202ec03d2602148a006c00d2b2900fe02281272b0900ae32980070ca1007e04382571da500660e480ae801b003491640019dd61d4400c80070002161405e8593226615f401584a3003e117c9d1911d173e09e482b900d1171007e000875100321614015803f2266128cacb8593016602f400f802f8d8247f2015c0010ea2006400380d5024e0544a87845f021d007e041801e80031d4400c8007005e02cc000829f1aee117c27285611e6a0a244728b29065610fc2fa836f098a1a5c8da81c70d8e2c943818b30800302f479080190166001c015829f000233346408d1b051215749ce8b290f7e07440de81cd203a2c9453b89b7206a040402e931b0419000600c8007005e02cc7908081005602146b88f0b088e1574994939d0f821efc393901d206a0004a5d8118810b3c8400c8007005e020401584471e5a00f42ae932925d2053c6fe81231cb102060158cd3088e02cc0408db50aba56646b240818a4202047d784470aba06349ce93290f821efc1b08727203a04c4a5d408185c6063474a402b816636f469194611f6d00a632d91c5012e3b440aa8de880330064799402584ae3e5414082f3077a054c16b9143038e2baa00cc0bd004a060400c858d0b2a414c014802b2b2e44cc2c084a3010205f4362851b0106073403f950f117e07d496640819e921ae489984a30b0247ec2c690530b2a0204368850f0a2a0484354804103964324a8781f500d9020689984a30b02565c2c690530b2a2ee40418bbd170609fc45f8705121a05aa015c02b005204ea015cf63005300a435a8181003200942c690530b2a00ac20595972266020c2c084a3177a42a48ac86690d56469422f86ef04a20bf42dd944e80573c8401486b90d6a060400c80250b1a414c015817d21fe027c05d81d100fe1df404092cc80533c840c08019004a00a408691330b02128c3629133094616348fd959702fa414c4bc90ff010602145de877d0c6602060fd838a8053060400c80250b1a414c2ca87510816565c8fd91330b02128c01486d10a1e1aa4351804105861f340dd91590d3a50a42dd845f0102513a05dc51b2b36556c05d409f8d6a155437f87030dea146c5c0955b1775006677580190d6e3cb201fd05b0bbe543a00cc03f06820604012858d1e4207840388751013e1e7406f8019039a072c08e86a30b2a1b3a00cd50f044208f408f82e7003205d409e80f70d021b3c9f281692a421aa435183b5070e0a0c12982b10eda442487887c70c0a109423a411fa2661a042cf86ce813f000c04f80df8aba3cb204fcbad02d6159c0de81d1039a2a645c189d902020efc04f91c316aa037c16c9097023d027e290807f0a6e2e9c9b89099098500fe36a80298fea1fa2012c0bd004a33840c0802500523a9c131809f0b3249cc929872d0aa247dc7b940298052009409d40299ec600960c08f210052055c0c580b30816565c89986850946009412c8cb9037231d40be859922b2564c2b0803e804b02cc04f859924e60094640418b80521d320abc029198200a479080b304b2346c3b7873a825745dc3e040e180063414059818a80533c840c0825f013e00a40958157016647ec2cc927301c2489c396855123ee3a7a095c1811e42097c04f80291d2e06040598f2104be027c014873b08923592014c25f238a1cb42a8812b0052166493991f71e6900a68e2872d0aa2000c12f91f72606180cacc85e900521a647e9412b807656740018fcb016604ac9398598825700ecace812a8317000c39d844918f9060605e8eeb03023cca0c3c6b31db50616222855b2b31060678487f319a500fea428cc3198e156c144803f08e905be224865882bf055435b912f02be1cac214850882d729840e48bac82d30f241e1830282cb056488984250a45058669094671b7502d61e8928b09ba44fc05a4151824e05420aec0031fa5055e0018e9081ab01242c2840b226601942c784b5091a035421983fe82a3161420591332a1e164c03284a70afa4034201922106021d7a0a5c44928d1052622285572652)))) (q (q (q (ReplayFast.packedGroup 6 0x12c04480d123ea015c005802d264e001426b81db0db102be01b8447251a529c0578db507a219ec24e8d30815f1fec01b8447251a126c92887c30e3e1f0487894a707a235e433d93fb1a924f5c6a740ad854e1dca053c06300ee029c5e78447007a02b4057825f0bd64c14aca91150e5a201c37a881c815f018c61640ad80c611b415387e4814f529c23682a7084e3204a53803708da0a9c2138447019635fa031cc2500c601dca538d77014e5062055cc9b093a346a053c4e300c5027e22492bd0bf61efc154945680c711b403140999ff24a1c71d407780ee3baa002c3d10cf64e2c2f58d691a92332c002808880ef02fc03b408980964542041c449088e371203bc009287e334a036c2311d4d01968d68e88808b10142628b9e801b118c1029021034606f40d7800d0a3100260048eea805f1614047845f09ca469420490ab273215e42fe817b0ac21a941514009984a02fc004402b9b7a400c8758edc801302dc784800919a604340228d770062186c22492b3257a27f499a87bf062a089c80e821120f1002678480b70011003603580910946036c267802d07d24b9a004c009001a334c017802b1b6a36f401884471b764eec2c993a328ed00ae0068009005e01dc01585931e6500be6bb8cd31e5a1584224802f07964d12004c00d001235dc6698f2f007e00c403680650b1a51340eb4065879617fc236864b00624eec129806480db00c477d826503ad019602c8031266a497c8ea9344805f00c4a1e93ba80130024799802f0b0a1b34136803f079605f49668cd30062026c2aa92e90b2605f4366806501de01b40418d3480db3a24255948f019d01969b08333094647f2017ccd5007e11cc3e087bf0e4e407485a814508da29641e5809880133ccc6698f2d0b0a00fc236802f0012155403293fd08e61f0439381f3216901969bb9072801300c497484750f821c9c896859304a603bc0a28df50956163c2be856b20ee184400480ad10a201b2017c02f2a0e00c401f92e908ea1f04393912d0b2637d4044839702a60192017c55524864e44251802e81374ddc28d4099807e11b42b38db500b22ecc97d408980621124acf92e91bea3a6c0a990eb1d19021e231806b204246340d181b500a62624ab084ce810b118c0358091053a02148d2945124fe520c202408580a617d431784050b262624023c215005900367758c251e12011c05b800c8093163c024400d817e0032015cf3121d63a52006ccd3001a00aa032c447050e3572015cefb02b242d4012c7270f824942006c00d0056334c2f58341088e01943ff84730f821c9ca6492911a9600946ac40658062111c02c80651e624af4959917f13fa1f043df828b051a08dc393901d299241a40534065811217ac2ff861b0a4213e4236864b0ace0192015c00d19a616346bb8e950062098c09b400d80ee334c1a08447010a35f423987c10f861c9c38f94c9216a4a440a2802b1a6a014c6ac8d4b001a40fc06893e30226015c07a80f9095e07742b7408580620d0422380591e6211cca4b90eb266a27f43e087bf04ce08dc393901d0ec64a4405387430202046a041cde121d6380a03bc5851e6501268da84e0808f02dc7848d77008e3cd2004c46d00123e4a023c049000601dc78b80459e62011c02240778062016422480768103001c7994077a57a4acc03b87bf266a40741138237014e064c0c8936480ef00c402c8449257a4acc3e087bf13fa4cd4393901d044e5324053839f0202056a032c55712b204ba024c0bf19a5011e3228465058e16bc26287990c6a1b8c6ab40458c8a102406b402b804a352a014c221280d00966b780771a69007e20485792732023c163803509a60f5a006d25124624cf2000c00d004a02140158001003e04ec0068025010a00ac0008f63003f104c2bc804907da128c01480b30b1a3a240be8585017a007c0848003008e03b4acc80451d99011e2aa9592808b56642cb9594805305f436290fe803f3c5405e8cd1016635d42c2858d017a007c2098e890cb60264392901d24160624209804907da128c2bc858915c619a41b38e57031e3c92000c001010a00ac05e80ed0c92000601480011dd100a60008085005604ea000c0850056043400680850b1a00340428585000200a43968551017a007c7918085001a16148b98f288003000400680850b0a020a000c001010a0114232802502ea049c00684130092045c2c485db223e1d5400d80f5094e0822022c045010a16340064045817a011467080451e420214006802b0b0a02f40234045810a02cc0158f2102122964022813a808f000c6858cbd04b2021a022c00301d500960128085005700342c2927301050096012813b1ec60096006802500ca102c0158045008e020a022c045004900ae0068001005644cc251840b00ca176c2e5950f289e049491040478b0a035409381510afa447c22f900d223900960128085001a16142108003008e02f42c680811f0e02f407680031fa2000c35c8609100244fc8e281391bcd011e0018585017a459c040804722ce161405e80030102021c04d8fd9248e43d49a9409ba2ce161405e80030102027c0434025801a02142c2809b017a16342c48d0f198a3e3c0558e31004a3b4a055c65b01321cb42a886b90c11026e324800d010a16148b3805d017a3e3c055811101361cb42a88fdd2822) (ReplayFast.packedGroup 6 0x1ce0038057080e16142c785f308b60154255857d15c601cc28b4065891e019203dc67f00ef15b42ce40738bce018492d406b881a06c2034c5e70dda017c17e90948093115ca7984a70091019e2758093087e0eec0b640658b1e12d201ac795273600d2025c45900d5005e00b87dc807f1634025803e8053044c01440638202083202fc4390259010e02195a680af0b3c00340558c7e001a027c4a91639007e00f8ef2809b4214896404b8b1a015412387dd098a165425a403b807652f2023c22b00b2115414482570ed5010e22d8006807f115c2038055048e1f742c0848d099e0c042dd92b4806b157c039403399a600be060801280574e4492186c7096e1244046400380063caa012c0c119a5008e0018c22803f0f442f590470f561e8c2a8877f0c02135ca254017a9ea008a009c0031e4100360018f628013000c6874005802e004a001c00508da000400140058186000e612801f000a0024006800304be00c45729497224a01a2001c00319a5003e267821f0749000e0028f09000a002400780030a8a1e4407d801e8007003c05880050012000c6bb8449003e137c875847300661efc6f08065203a4744026400f801e007c0028009046a1e4422492b309be11cc14280330f8e1efc3e19109203a1c7c951807b02020014004800d1df6083412e82b6801f007c058800d04e205e49bf82531aee1124875847302563a5a001c0050012000c00780b1004a367ca538fa2804b003c0588025000a0024001800d00564d540178ef904ba521a012c0050012000c006815d0bd649443e087bf21e240748a780251ac100be001800f1e3d009612c8602801f00340028009054e00bc0588025006a111c01f9355101a01f4007823527d1003e002800f1e1d00fe007800d0bfe166a01ac057004b0094017800d02f64dfc1299486804b0014004802f016200949aa800d011e00d411a817b26fe094c0218047007e11cc3e391090a723e5a023c45f09ca43fc8d286b527d5010e2a887c723d211ca01ac00f000a00246e6804725650096017800d02f64dfc129948701620092017c0b10056015c002800900c64942015c0b1000a0024015808308e61efc80e8f3d229e36d2015c0b100be003400280091e6a111c1388efb27f615443e38472804b003c015401f9e62003e012800f19a5004e0338ae6801f003c0868013003e10242c69399005e00d4021817b26fe094c2ad81030019010e002800900860032017c4092732007c01a801f002610242c6802f000a00240068f35009636d433a8ed480974e6424d800d0aae0502017c005001200347a18e9904b208ac9a78d7a8027003c00f80130219007e00f802519a5007e007801f011e043422f804f08120fb42c48579163a0434017801f803e1634007401f821a012c00f800e809702c404280050012003402b807704b208ac0254085809e043420485890af20fb4058845f011e00342ff808502e64dfc1298f35000a002400691f70fee551c6bb40858b3e12d42fe848f087d01de0028ec0804b0254086800500120a9c23680c9001e2044006800500123cd40128128801b0034086406b89e210fa006c00d1849019e8f58af8801708d40054065811e05fa006c00d1e6501161fb8548801b11b4003800d001e001400480450b0a019440f80671aee4acc14482bd1c0d019e02392b31b7101962368007001a017e00280091e6a35dc8dd8e94808f35f41448f44808b11b40028009054e0034064402d854e332413e950d04962a9a006cf330162003c2c98045001e0224023846d000e118c0488005001200b400682a7277e530ca4b8d28805b118c04880050012017c006c00d247212a48d2857d15c50036035846301220034a588405005a40848c69325043e1462016c98907d64834016400d88c60244032846d00d6409c033918d001a1d1427391fc80cf001c82b405f854e530c03b404781120114007808509f2001400482a7049654342368007008e017c043828300cd021e0358463231a081499280a113ed011e0038047000e014c1f392aa808f014c0358463012215f404f84051312011c043409f80a602448139057005a463499280d3013d02160448045010a003a04fd1fd0d3a27d2042c005001254340428f2f0292334a042c4f924a21f1c3e187130e3e4cdc236800700a64aac002800907ce014c0358463054e404404284050b4217147984085810a021a044c585001d01de223949719a90116022800e80cf348ca528edc808b11b4a888585000e01ac231809120ae0112031c7bf203a453c6b84057800a3eda025d34f1ae1003e0028f08801700ccab54005984a01dc0058063000a012c02b8067001e0432026c3531d31003e22484730f7e40742fd87c121e208aca2d930909363cd47998e95009a003c79792df1cb1003e007939280cf01dc0058cd3089200dc04f93ba809701dc005945b2612126c031846d054e012c02bc00b00ee016492f85fb04660a14a2d8067089211cc3df901d20f2040479685bf2189012e93894d4801701dc031846d054e04d2002cc25014e018c03b8037088e4a3424d92510f8243c423682a7084e529c05687fb000a012c26b84eb0015012e0bd851d0d6a4fe412980a3009a3592005c3d10ed24f62002c0af294e36d401b8447251a126c92887c30e3e1f043d287bf294e12746a08163011e)) (q (ReplayFast.packedGroup 6 0x7c0118037800a3cd2011c00100121c9480e801f0aca3ccc02b8f34803f016481a88e0801740d47754009801200dc2088f308013002402180010902007c041800b004600347e240238002120400f8039046a4adc38e872725221c6c00580830086101c7fb8fd1200a50ec03c80231ff9007e0048043000201040638f71000a00e47b58f7302aa007a022c04d1ffd01062e08043008a05140778153018e490c9c884eb1ee23d24002832f2b1e0a8491d804103760dc409f4045808601140638f71000a3dca026d0191d0d01160008037080e15ec78b403780123c2200fc0970e4a1ebc8828f51080e3d62004c0430002022c1ee8009287e01142b28037009a3bd422a91cb028a007a026c0ad000100dea1f83dd001200dc7b9809f200900de022943f08aa01341448037287e022c2068f711eb21c44054810709ae39f2022d43f250e0f740048ff908aa01341448f6a8087000402c80dd008601140068fb70132031c7b991a11dba0194a398f96808b010c2038411018e000402c80450b26014402d8f3500bb015422d85f301cd016e11a806c80a33b248d08f58808b3f3c7b7900300aa116c2f980e70b265432021c001008a1044021404d8072417431887330e4e1e949ca9288808b031c0008f09250e3bac22a828923763cb44058e9500ca4dd2021c0c71e62002c775403dab123d4201bd0012b123dba019c1530a4900b61308e9480533a9c6198f59232a3dba012ced70846393a002c5ff001a00cc04a8025004e09f466480131d2a3bac8e2872d0e521544884871f018a309402c822b00ea41349a88283050a0edc014824b005a12143048703000900a6009915d0c8615940de81c9140e3cb4537815500c50096019800d004e01bc6128eeb0b1a020c798400d9e120026012804d010200a40468043001200f40228f31011200240068025005247d4046804d0102031c0219053006e3dac732814f2395011602680af010100de0bb938321fe01143874029804a0134040800d018a00a402e805b006e0144035803d00f6023c059901d0112028e7b692df1cc9023e6318c090d06318203dcc651ff63a0c0a68ff480d70134063808080a3009402680810052031c01b803d00d601ec6e58051011308d495b91910e3901460288ea680f7009402680810052031c01b80c5186601448de8c1480d70034012804d010200a402d8f30806f013404080c501822f3c68e806b195a00dc96f8077a42a1cca035c00d009a020406080250052016c68f80c5179e0144044405b80b6191a02ec025005201542f9804d01020034052856500d601ec03b4029804a0134040800d018a03046908c6700ba40046e5943f1db600a47b840438b5e010a046c04d1e65010e0788042809b00340128013011e0134062808c809b0094009800d018a0024a1f80dd1866023c7b790471b961eb40268ea6801300940068009002603040628bcf202e347c047c0a700b9023661290171e61022608a8cc080fb116c8d440259e123c5c03e8025006501f678b806f0066003406e844f00fa097cad18725184a407407e946513d501f6019943f1dd501be0628012804b3ccc02a8024804f031c0094025800e116c2f980b6801b3c24006800708b601542f980b100b2009c38a802500de025406385631c1202cc8d48e270c8e38dc11a918b1156126c0a28795047d01be012800d000e030464d4025801a009c38a8089001a009400340279bfa02c4006806f00fa009c9438ff2804f4064943808f00b217cc003845b1ed639fc049843f2342009c76a407d80de0034003845b0be601f4044c0ef239501be058800d000e116c2f98089011a001c22d80550be6029468e8d1b015613640518d03011e33840d6806f1a3d022603e8089018233b468e85d7195902de8d480b38f46460a058c00d000e02be0628c24801b003478440ad846a06b4455849b248603ba006c00d1e65029e2b194f08147021c18f40a1893a097c0af400d800200cc04f88e1000200cc006809f84be54ca006d43f0019002600480c701823382004c009017e0032011c0ef019a3a12000cc25018a50bc00080228123158ca7040658d9a05f4344944880c31614829405f800e158c2b2845b0be6469434e806500be001c22d80550be61614030405f80aa017c003845b0b6a163c8cb91fd18ba124cab240658902001a008c40700ca1f7400883ff092647f43568bbc80c3179c0308378811b03040034045800e116c2b1805529c217cc21d80450036031c252808d0c5603cc09083830a8e3ab2046c0070ac601540e5895680f71b043638057000e031420d80c700aa02348aa807b094a4caa046c4e72426017a03bc055000e05dca129449095a10ec02f808d00ed023e063800680f7001c22d80550be601ec2ce853b0cce14c2046c0070be6116c344843e81131594a5486cd02fa512427393b4802f158c232809323ea0684278929b09a617b48a48079002a005c0854087889e0f4c045877f0bd246a203cc45b0aca013e049924300fa17e4027405da9e2016e40b80110b5e103422d81cd0392016a014c0290f5a411a014d13f07e200dc89f8723225a4adc8e6825300520172026c03700b244fc391912d009a4a248e6807904a605140148df2810b12bca794083806204a411a8bbf256d01be22d85af00de205a03ec09309d610fa022c0450c69) (ReplayFast.packedGroup 5 0x473c2c98ed4802b0034005801108b60b52003c0070aca01ca008c0051e65000e001800b800a0202004c013018e002400080590072002c007d58d1dd5002e01b8009801e3cb4005801509e2068422c85630a9e00049488725203a024c0048091018e1a4c00892f31ee10046049860b0095002e00092910e4a407400a800f001203740638f33002200740058f72803b00049488725203a0072008c09308b6003402b80550be6074402f8061234a161427a801100d1002e02c800a802b031c0118015001e0374045802b1ee239947b5800509ba4a447b98725089a3d6401f803b1d4d00ae00a8f33001e000402c8039000a563409c825f1ff21cb42a8917280470054077800f0002003401182a700564a24392901d229e40140508ff8805700347da803d1f6d008e00a800f018e00347b88e651ea23dac05a8f72802b008c00a8725203a000401580c7014500ae0048023002a1c9480e80ef0002453c022805700aa00a60e48a3c80470054392901d001200042b180c700ae3bac00ed14f1e690056077800f00024a4404e92891f5e164c76a8257018e3daa007c009000215940118035002a00a400e8189009a1ccc393800f00663a12007c001006a00240118015005200740c4804d0e661c9c2b2800f02e200ac2c98efb02a600b404e402b8aca003c0b880dd0055003e2b292430936000401a800900460054014801d0312013439987a50072003c1f28fb4801f00d400a8ffd08a600240118029200a00740cd81670aca4e4404980010312013439a87b3001e128402084571fa2441480080c70b1a3dc476d828904ae08ac91240418d3a031c8888f71008e3b6a014c56508b6003402b804f1d09007600a8035004615940008059003a00a474280330e4a407481a9590806703bc01992891cd239bc0be86cd013500ce96e83fb1cde164c72740298aca03749c88167248650a494f86810de21aa406c8989096e00a48fe8ffc80531aa42928153005205c47994029a3fa3e5200ece87200a3ffc0b8816728524a7c7cb86f1131200ca00ac0350aca002400080dd000a01049c892430d02031c0218725203a01340c4929f01b212dc94f801501b200742b2939128521aa400292430d02024c0388669222215e491180292b123cd2026d079215a11547ff404382523baa020c005006a008c000805900720114ac69590806b008c004800100b200e406e80c7006a39940208e85000a56347434041818e399422c856500ae49640208e872ae63a0a01ac4590aca1394049939102ce490c94d94cb006a4cc434084a321d2005400e92230e81008e01c81470046025a020d3a326e9008e0008725203a))) (q (q (ReplayFast.packedGroup 4 0x14037800700123fdca688010802f3cd40028f3300623cd4001806f000e003400b8563002a01542f98057080e006400d8fcf1d0601f4a67401b9e6a00342c9805a80333cd400188ab00ba0d6200ac56322b9004671d80051c71001e6128011000e3ccc02c80312b1a0052008c019002216147844011802200647844011800e164c0098f2f0062016422a80090022101c00d8ed91d92441481687b50e461ce4a8f401b800e004c7978011080e006a008c00700163a242c980110026012474a801b9e62522c78b40118062004200cc031000e005403b914e802b009c77540119e5a41d472c400b801237f2003cc251e6a00c4004800d0022015400a80191c6a3a040038ff3029e52ec26e8725001600a402b400b8016116c0068407010e3f3200cc0150022002c00680310012114c00c8dd9031e031c2c28e0901fe38da00cc015002217cc005845b001a00c42c28023234a008400d80e9259601ec00c8e5925be41d439a8fcb0e3e007200cc05308b6101c02b801907fd008e008800d0016161400a85f300aa116c0188059005613e4211807b28a2008c73a80e70462164c01240238876161422d8055004500ae21d8011001a002c2c2801508b60154018800700f6514473f92df0e6a1c7c00e8fcb0047101c04280570d3a1ab4829807e803b) (ReplayFast.packedGroup 3 0x3beca5c8e588017007c0014005801a002c7b88005287e3ed2002c00b00de0014003800929a238e2005c0130016000c2f5800500de001c00784ab23ca1e5417486b5028a3bec1328606801f0034775943f1e11003679995890005001600980c700de00340028c66801b00340378003000e0024018800f1c723dc48fa914f22c23a12007c03100b2003c001400d800601bc6308ff70b723daa002c00300de562461940038006031c0378c25002e000c03780070ac63cd40068015000a015c20380111fea3dac7e5823500b90046018800300de001c2b18f35001a005422c800909ca53447048e37072a389a002cf35001a)) (q (ReplayFast.packedGroup 1 0xc4002800300de001c0048f2d1bfa3bac8a787330e4e52ec8fa8e58800b01bc612806f000e116400280090062002c3998727018e37f4775818300ce) (ReplayFast.packedGroup 0 0x10172004a000cd77005e334c00980c70002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27972 : (runProg 6 (evenMask 217) (s27972,get4 s27972 0) p27972).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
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
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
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
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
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
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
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
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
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
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z852 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z951 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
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
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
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
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
  have Z1387 := (m.upC 26 1 [30, 18] (by decide))
  have Z1388 := (m.upC 26 1 [30, 10] (by decide))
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
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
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
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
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
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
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
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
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
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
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
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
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
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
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
  have Z3214 := (m.upC 62 0 [63, 60, 46] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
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
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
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
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z4050 := (m.poolC true [11, 13] [4] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [4] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [4] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [4] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4133 := (m.poolC true [13, 22] [4] 0 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [4] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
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
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 50] [4] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [4] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [4] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [4] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [4] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 28] [4] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 50] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [4] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [4] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 28] [4] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [4] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [4] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 47] [4] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [4] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [4] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [4] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 28] [4] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [4] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [4] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [4] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [4] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 35] [4] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [4] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [4] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 47] [4] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [4] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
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
  have Z4574 := (m.poolC true [35, 55] [4] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [41, 55] [4] 1 0 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [4] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 61] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [4] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [4] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [4] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [4] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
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
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 50, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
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
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z6421 := (m.poolC false [20, 43] [24] 0 0 (by decide))
  have Z6422 := (m.poolC false [20, 43] [24] 1 0 (by decide))
  have Z6423 := (m.poolC false [20, 43] [58] 0 0 (by decide))
  have Z6424 := (m.poolC false [20, 43] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 20, 43] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 45] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 46] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 20, 46] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 20, 45] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 43, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 46] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 33, 46] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 34, 46] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 45, 46] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 45, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 46, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 43, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 45, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 46, 53] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  intro h8 h21 h36 h38 h44 h56 h72 h80 h85 h102 h108 h114 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u50 := (R u114 Z2541 114)
  have u57 := Z2912
  have u121 := Z2913
  have u25 := (R (R (R (R Z6421 u21 21) u44 44) u85 85) u108 108)
  have u89 := (R (R (R (R Z6422 u21 21) u44 44) u85 85) u108 108)
  have u59 := (R (R (R (R Z6423 u21 21) u44 44) u85 85) u108 108)
  have u123 := (R (R (R (R Z6424 u21 21) u44 44) u85 85) u108 108)
  have u64 := (R (R (R (R (R Z7617 u21 21) u44 44) u85 85) u108 108) u128 128)
  have good : Claims4 f s27972 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3817,(R (R Z7827 u44 44) u108 108),(R u1 Z3 1)⟩,⟨Z930,Z5090,Z930,Z930⟩,⟨Z1814,Z6765,Z1814,Z1814⟩,⟨(R (R (R Z2774 u38 38) u50 50) u56 56),(R (R Z7222 u21 21) u85 85),(R (R (R Z2774 u38 38) u50 50) u56 56),(R (R (R Z2774 u38 38) u50 50) u56 56)⟩⟩,⟨⟨(R u72 Z184 72),Z4182,(R u72 Z184 72),(R u72 Z184 72)⟩,⟨Z1147,Z5251,Z1147,Z1147⟩,⟨(R u72 Z2055 72),(R (R Z6894 u44 44) u108 108),(R u72 Z2055 72),(R u72 Z2055 72)⟩,⟨(R u121 Z2978 121),(R (R Z7378 u44 44) u108 108),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R u27 Z518 27),Z4468,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u91 Z1390 91),Z5463,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2348,Z6999,Z2348,Z2348⟩,⟨(R u64 Z3277 64),(R (R Z7585 u21 21) u85 85),(R u64 Z3277 64),(R u64 Z3277 64)⟩⟩,⟨⟨Z715,Z4722,Z715,Z715⟩,⟨Z1542,(R Z5747 u56 56),Z1542,Z1542⟩,⟨(R u114 Z2577 114),(R (R Z7105 u21 21) u85 85),(R u114 Z2577 114),(R u114 Z2577 114)⟩,⟨Z3575,Z7691,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3881,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z989,Z5124,Z989,Z989⟩,⟨(R u37 Z1878 37),(R (R Z6809 u21 21) u85 85),(R u37 Z1878 37),(R u37 Z1878 37)⟩,⟨(R Z2830 u56 56),Z7251,(R Z2830 u56 56),(R Z2830 u56 56)⟩⟩,⟨⟨Z290,Z4248,Z290,Z290⟩,⟨(R Z1198 u85 85),Z5316,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R Z2143 u44 44),Z6913,(R Z2143 u44 44),(R Z2143 u44 44)⟩,⟨(R u57 Z3123 57),Z7502,(R u57 Z3123 57),(R u57 Z3123 57)⟩⟩,⟨⟨(R u80 Z592 80),(R Z4540 u56 56),(R u80 Z592 80),(R u80 Z592 80)⟩,⟨(R u91 Z1425 91),Z5529,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2382,(R (R Z7019 u44 44) u108 108),Z2382,Z2382⟩,⟨Z3357,(R (R (R (R Z7605 u21 21) u44 44) u85 85) u108 108),Z3357,Z3357⟩⟩,⟨⟨(R u80 Z754 80),(R Z4917 u56 56),(R u80 Z754 80),(R u80 Z754 80)⟩,⟨(R u91 Z1580 91),(R Z5813 u56 56),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2594,(R (R Z7130 u44 44) u108 108),Z2594,Z2594⟩,⟨Z3620,Z7737,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4108 u56 56),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1026,(R Z5155 u36 36),Z1026,Z1026⟩,⟨Z1958,Z6837,Z1958,Z1958⟩,⟨Z2889,Z7281,Z2889,Z2889⟩⟩,⟨⟨(R u80 (R u72 Z394 72) 80),Z4308,(R u80 (R u72 Z394 72) 80),(R u80 (R u72 Z394 72) 80)⟩,⟨Z1236,(R Z5369 u56 56),Z1236,Z1236⟩,⟨(R (R Z2194 u44 44) u59 59),(R (R Z6952 u44 44) u108 108),(R (R Z2194 u44 44) u59 59),(R (R Z2194 u44 44) u59 59)⟩,⟨Z3192,(R (R Z7524 u44 44) u108 108),Z3192,Z3192⟩⟩,⟨⟨Z669,(R Z4606 u56 56),Z669,Z669⟩,⟨Z1500,Z5601,Z1500,Z1500⟩,⟨Z2421,(R (R Z7046 u44 44) u108 108),Z2421,Z2421⟩,⟨Z3433,(R (R Z7624 u21 21) u85 85),Z3433,Z3433⟩⟩,⟨⟨(R u80 (R u72 Z814 72) 80),Z4984,(R u80 (R u72 Z814 72) 80),(R u80 (R u72 Z814 72) 80)⟩,⟨(R Z1627 u16 16),Z6714,(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨Z2647,Z7159,Z2647,Z2647⟩,⟨Z3690,Z7761,Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4142,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1112,(R Z5188 u56 56),Z1112,Z1112⟩,⟨(R u101 Z1996 101),(R (R Z6863 u44 44) u108 108),(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨(R u121 Z2933 121),Z7334,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z472,(R Z4382 u36 36),Z472,Z472⟩,⟨Z1344,(R Z5414 u56 56),Z1344,Z1344⟩,⟨(R u37 Z2294 37),(R (R Z6975 u44 44) u108 108),(R u37 Z2294 37),(R u37 Z2294 37)⟩,⟨(R u64 Z3221 64),Z7564,(R u64 Z3221 64),(R u64 Z3221 64)⟩⟩,⟨⟨(R u80 Z698 80),Z4665,(R u80 Z698 80),(R u80 Z698 80)⟩,⟨Z1516,Z5680,Z1516,Z1516⟩,⟨(R u80 Z2465 80),Z7086,(R u80 Z2465 80),(R u80 Z2465 80)⟩,⟨Z3508,Z7658,Z3508,Z3508⟩⟩,⟨⟨Z883,Z5061,Z883,Z883⟩,⟨(R (R Z1734 u36 36) u38 38),Z6738,(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨(R u114 Z2689 114),(R (R Z7202 u21 21) u85 85),(R u114 Z2689 114),(R u114 Z2689 114)⟩,⟨Z3754,(R (R Z7800 u44 44) u108 108),Z3754,Z3754⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3830,Z7835,(R u1 Z10 1)⟩,⟨(R u27 Z951 27),Z5100,(R u27 Z951 27),(R u27 Z951 27)⟩,⟨Z1847,(R (R Z6772 u44 44) u108 108),Z1847,Z1847⟩,⟨(R (R (R Z2779 u38 38) u50 50) u56 56),(R (R Z7231 u44 44) u108 108),(R (R (R Z2779 u38 38) u50 50) u56 56),(R (R (R Z2779 u38 38) u50 50) u56 56)⟩⟩,⟨⟨(R u37 (R u1 Z201 1) 37),Z4202,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨Z1158,(R Z5270 u36 36),Z1158,Z1158⟩,⟨(R u57 Z2067 57),Z6898,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u121 Z2982 121),Z7383,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R u91 Z550 91),Z4502,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u27 Z1396 27),Z5487,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R Z2354 u38 38),Z7005,(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨(R u64 (R Z3288 u56 56) 64),(R (R (R (R Z7590 u21 21) u44 44) u85 85) u108 108),(R u64 (R Z3288 u56 56) 64),(R u64 (R Z3288 u56 56) 64)⟩⟩,⟨⟨Z724,Z4730,Z724,Z724⟩,⟨Z1548,Z5751,Z1548,Z1548⟩,⟨(R u114 Z2581 114),Z7112,(R u114 Z2581 114),(R u114 Z2581 114)⟩,⟨Z3589,Z7699,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4050,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1000,Z5131,Z1000,Z1000⟩,⟨(R u37 Z1885 37),(R (R Z6813 u21 21) u85 85),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2839,(R (R Z7265 u44 44) u108 108),Z2839,Z2839⟩⟩,⟨⟨(R Z323 u8 8),Z4258,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1202,Z5325,Z1202,Z1202⟩,⟨Z2160,Z6923,Z2160,Z2160⟩,⟨(R u121 Z3138 121),Z7506,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨(R u80 Z603 80),Z4548,(R u80 Z603 80),(R u80 Z603 80)⟩,⟨Z1446,(R Z5568 u56 56),Z1446,Z1446⟩,⟨Z2392,Z7025,Z2392,Z2392⟩,⟨Z3375,(R (R Z7609 u21 21) u85 85),Z3375,Z3375⟩⟩,⟨⟨(R u80 Z759 80),Z4923,(R u80 Z759 80),(R u80 Z759 80)⟩,⟨(R u91 Z1590 91),(R Z5843 u56 56),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R Z2618 u59 59),(R (R Z7138 u44 44) u108 108),(R Z2618 u59 59),(R Z2618 u59 59)⟩,⟨Z3637,Z7743,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4120,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1037,Z5165,Z1037,Z1037⟩,⟨(R u37 Z1962 37),Z6842,(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨Z2898,Z7308,Z2898,Z2898⟩⟩,⟨⟨(R u72 Z402 72),Z4326,(R u72 Z402 72),(R u72 Z402 72)⟩,⟨(R u72 Z1243 72),(R Z5375 u36 36),(R u72 Z1243 72),(R u72 Z1243 72)⟩,⟨Z2211,(R (R Z6959 u21 21) u85 85),Z2211,Z2211⟩,⟨Z3202,(R (R Z7532 u44 44) u108 108),Z3202,Z3202⟩⟩,⟨⟨Z677,Z4616,Z677,Z677⟩,⟨Z1504,(R Z5615 u36 36),Z1504,Z1504⟩,⟨Z2429,Z7054,Z2429,Z2429⟩,⟨Z3443,(R (R Z7636 u44 44) u108 108),Z3443,Z3443⟩⟩,⟨⟨(R u80 (R u72 Z818 72) 80),Z4995,(R u80 (R u72 Z818 72) 80),(R u80 (R u72 Z818 72) 80)⟩,⟨(R u80 Z1644 80),Z6720,(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R (R (R Z2673 u36 36) u50 50) u56 56),Z7165,(R (R (R Z2673 u36 36) u50 50) u56 56),(R (R (R Z2673 u36 36) u50 50) u56 56)⟩,⟨Z3696,Z7770,Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4150 u36 36),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1132,(R Z5204 u56 56),Z1132,Z1132⟩,⟨(R u101 Z2000 101),(R (R Z6867 u44 44) u108 108),(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨(R (R u121 (R Z2945 u89 89) 121) u123 123),(R (R Z7346 u44 44) u108 108),(R (R u121 (R Z2945 u89 89) 121) u123 123),(R (R u121 (R Z2945 u89 89) 121) u123 123)⟩⟩,⟨⟨Z480,Z4414,Z480,Z480⟩,⟨Z1352,Z5431,Z1352,Z1352⟩,⟨(R u101 Z2310 101),Z6982,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R (R Z3258 u123 123) u128 128),(R (R Z7570 u21 21) u85 85),(R (R Z3258 u123 123) u128 128),(R (R Z3258 u123 123) u128 128)⟩⟩,⟨⟨Z702,Z4670,Z702,Z702⟩,⟨Z1520,Z5691,Z1520,Z1520⟩,⟨(R u57 Z2499 57),Z7090,(R u57 Z2499 57),(R u57 Z2499 57)⟩,⟨Z3542,Z7663,Z3542,Z3542⟩⟩,⟨⟨(R Z907 u50 50),Z5071,(R Z907 u50 50),(R Z907 u50 50)⟩,⟨Z1753,Z6744,Z1753,Z1753⟩,⟨Z2700,Z7207,Z2700,Z2700⟩,⟨Z3787,Z7805,Z3787,Z3787⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3861,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u91 Z967 91),Z5110,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1856,Z6795,Z1856,Z1856⟩,⟨(R u114 Z2790 114),Z7235,(R u114 Z2790 114),(R u114 Z2790 114)⟩⟩,⟨⟨(R u101 (R u65 Z233 65) 101),Z4220,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨Z1181,Z5290,Z1181,Z1181⟩,⟨(R u121 Z2100 121),Z6905,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R (R Z3100 u123 123) u128 128),(R (R Z7492 u21 21) u85 85),(R (R Z3100 u123 123) u128 128),(R (R Z3100 u123 123) u128 128)⟩⟩,⟨⟨Z560,(R Z4514 u36 36),Z560,Z560⟩,⟨(R u27 Z1400 27),Z5493,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2368,Z7010,Z2368,Z2368⟩,⟨Z3322,(R (R Z7594 u21 21) u85 85),Z3322,Z3322⟩⟩,⟨⟨Z742,Z4907,Z742,Z742⟩,⟨Z1552,(R (R Z5770 u36 36) u56 56),Z1552,Z1552⟩,⟨(R u114 Z2585 114),Z7116,(R u114 Z2585 114),(R u114 Z2585 114)⟩,⟨Z3596,(R (R Z7712 u44 44) u108 108),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4072,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1005,Z5141,Z1005,Z1005⟩,⟨(R u101 Z1896 101),Z6819,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2847,Z7269,Z2847,Z2847⟩⟩,⟨⟨(R u80 (R u72 Z381 72) 80),(R Z4274 u36 36),(R u80 (R u72 Z381 72) 80),(R u80 (R u72 Z381 72) 80)⟩,⟨(R (R Z1224 u8 8) u56 56),(R Z5348 u56 56),(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨(R Z2164 u108 108),Z6927,(R Z2164 u108 108),(R Z2164 u108 108)⟩,⟨(R u121 Z3150 121),Z7512,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨Z621,(R Z4560 u36 36),Z621,Z621⟩,⟨Z1477,(R Z5582 u56 56),Z1477,Z1477⟩,⟨Z2406,Z7037,Z2406,Z2406⟩,⟨Z3382,(R (R (R (R Z7614 u21 21) u44 44) u85 85) u108 108),Z3382,Z3382⟩⟩,⟨⟨(R u80 Z806 80),Z4932,(R u80 Z806 80),(R u80 Z806 80)⟩,⟨(R u91 Z1597 91),Z5850,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2627,(R (R Z7145 u44 44) u108 108),Z2627,Z2627⟩,⟨Z3644,(R (R Z7749 u44 44) u108 108),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4130,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1041,Z5173,Z1041,Z1041⟩,⟨(R u37 Z1972 37),(R (R Z6849 u44 44) u108 108),(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R Z2910 u128 128),(R (R Z7320 u21 21) u85 85),(R Z2910 u128 128),(R Z2910 u128 128)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4354 u56 56),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1249,Z5383,Z1249,Z1249⟩,⟨(R (R Z2220 u108 108) u123 123),(R (R Z6963 u21 21) u85 85),(R (R Z2220 u108 108) u123 123),(R (R Z2220 u108 108) u123 123)⟩,⟨(R Z3206 u128 128),Z7540,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨Z681,Z4640,Z681,Z681⟩,⟨Z1508,Z5635,Z1508,Z1508⟩,⟨Z2433,Z7058,Z2433,Z2433⟩,⟨Z3462,(R (R Z7645 u44 44) u108 108),Z3462,Z3462⟩⟩,⟨⟨(R u80 (R u72 Z823 72) 80),(R Z5038 u56 56),(R u80 (R u72 Z823 72) 80),(R u80 (R u72 Z823 72) 80)⟩,⟨(R u37 (R u1 Z1666 1) 37),Z6725,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2679,Z7176,Z2679,Z2679⟩,⟨Z3721,(R (R Z7779 u44 44) u108 108),Z3721,Z3721⟩⟩⟩,⟨⟨⟨Z141,Z4160,Z141,Z141⟩,⟨Z1138,Z5221,Z1138,Z1138⟩,⟨(R (R (R Z2033 u8 8) u36 36) u38 38),Z6879,(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R (R Z2033 u8 8) u36 36) u38 38)⟩,⟨(R u57 Z2952 57),Z7356,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z501,(R Z4432 u36 36),Z501,Z501⟩,⟨(R Z1357 u89 89),Z5441,(R Z1357 u89 89),(R Z1357 u89 89)⟩,⟨(R u101 Z2317 101),Z6988,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R Z3263 u123 123),(R (R Z7574 u21 21) u85 85),(R Z3263 u123 123),(R Z3263 u123 123)⟩⟩,⟨⟨Z707,Z4702,Z707,Z707⟩,⟨Z1530,(R Z5703 u56 56),Z1530,Z1530⟩,⟨(R u121 Z2525 121),(R (R Z7097 u21 21) u85 85),(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨Z3551,(R (R Z7670 u44 44) u108 108),Z3551,Z3551⟩⟩,⟨⟨(R u114 Z918 114),Z5075,(R u114 Z918 114),(R u114 Z918 114)⟩,⟨(R Z1787 u36 36),(R (R Z6751 u21 21) u85 85),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R Z2722 u21 21),Z7213,(R Z2722 u21 21),(R Z2722 u21 21)⟩,⟨Z3799,Z7815,Z3799,Z3799⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3868,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u91 Z979 91),(R Z5117 u36 36),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1867,Z6804,Z1867,Z1867⟩,⟨(R Z2803 u102 102),Z7244,(R Z2803 u102 102),(R Z2803 u102 102)⟩⟩,⟨⟨(R (R Z270 u8 8) u38 38),(R Z4240 u56 56),(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨Z1194,(R Z5308 u56 56),Z1194,Z1194⟩,⟨Z2112,Z6909,Z2112,Z2112⟩,⟨Z3105,(R (R Z7496 u21 21) u85 85),Z3105,Z3105⟩⟩,⟨⟨(R Z586 u16 16),Z4526,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u91 Z1421 91),Z5506,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R Z2377 u102 102),Z7014,(R Z2377 u102 102),(R Z2377 u102 102)⟩,⟨Z3341,(R (R Z7599 u21 21) u85 85),Z3341,Z3341⟩⟩,⟨⟨(R Z749 u16 16),Z4912,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u27 Z1560 27),(R (R Z5784 u36 36) u56 56),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u114 Z2589 114),Z7122,(R u114 Z2589 114),(R u114 Z2589 114)⟩,⟨Z3613,Z7728,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4094,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1011,(R Z5149 u36 36),Z1011,Z1011⟩,⟨(R u101 Z1901 101),Z6825,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2856,(R (R Z7275 u44 44) u108 108),Z2856,Z2856⟩⟩,⟨⟨(R u80 (R u72 Z388 72) 80),(R Z4298 u56 56),(R u80 (R u72 Z388 72) 80),(R u80 (R u72 Z388 72) 80)⟩,⟨Z1229,Z5360,Z1229,Z1229⟩,⟨Z2168,Z6948,Z2168,Z2168⟩,⟨(R u64 Z3173 64),Z7519,(R u64 Z3173 64),(R u64 Z3173 64)⟩⟩,⟨⟨Z656,(R Z4580 u36 36),Z656,Z656⟩,⟨(R (R Z1495 u85 85) u89 89),Z5591,(R (R Z1495 u85 85) u89 89),(R (R Z1495 u85 85) u89 89)⟩,⟨Z2415,Z7042,Z2415,Z2415⟩,⟨Z3390,(R (R Z7619 u21 21) u85 85),Z3390,Z3390⟩⟩,⟨⟨(R u80 Z810 80),Z4977,(R u80 Z810 80),(R u80 Z810 80)⟩,⟨(R u64 Z1615 64),(R Z5869 u56 56),(R u64 Z1615 64),(R u64 Z1615 64)⟩,⟨(R Z2641 u123 123),(R (R Z7154 u44 44) u108 108),(R Z2641 u123 123),(R Z2641 u123 123)⟩,⟨Z3663,Z7754,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4135,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1108,Z5177,Z1108,Z1108⟩,⟨(R u101 Z1986 101),Z6857,(R u101 Z1986 101),(R u101 Z1986 101)⟩,⟨(R u57 Z2924 57),(R (R (R (R Z7325 u21 21) u44 44) u85 85) u108 108),(R u57 Z2924 57),(R u57 Z2924 57)⟩⟩,⟨⟨(R u65 Z450 65),Z4362,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R Z1328 u25 25),Z5401,(R Z1328 u25 25),(R Z1328 u25 25)⟩,⟨(R u37 Z2278 37),(R (R Z6967 u21 21) u85 85),(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R Z3210 u128 128),(R (R Z7548 u44 44) u108 108),(R Z3210 u128 128),(R Z3210 u128 128)⟩⟩,⟨⟨Z691,(R Z4659 u56 56),Z691,Z691⟩,⟨Z1512,Z5656,Z1512,Z1512⟩,⟨(R u64 Z2438 64),(R (R Z7082 u21 21) u85 85),(R u64 Z2438 64),(R u64 Z2438 64)⟩,⟨Z3486,(R (R Z7653 u44 44) u108 108),Z3486,Z3486⟩⟩,⟨⟨(R (R Z852 u21 21) u25 25),(R Z5052 u56 56),(R (R Z852 u21 21) u25 25),(R (R Z852 u21 21) u25 25)⟩,⟨(R u101 (R u65 Z1703 65) 101),Z6734,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R u114 Z2685 114),(R (R Z7181 u44 44) u108 108),(R u114 Z2685 114),(R u114 Z2685 114)⟩,⟨Z3743,Z7784,Z3743,Z3743⟩⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),Z4172,(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,⟨(R Z1142 u85 85),Z5235,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨(R u72 Z2044 72),Z6890,(R u72 Z2044 72),(R u72 Z2044 72)⟩,⟨(R u121 (R u114 Z2974 114) 121),Z7371,(R u121 (R u114 Z2974 114) 121),(R u121 (R u114 Z2974 114) 121)⟩⟩,⟨⟨Z509,Z4452,Z509,Z509⟩,⟨(R u91 Z1380 91),Z5457,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2329,(R (R Z6994 u44 44) u108 108),Z2329,Z2329⟩,⟨(R u64 Z3270 64),(R (R Z7579 u21 21) u85 85),(R u64 Z3270 64),(R u64 Z3270 64)⟩⟩,⟨⟨(R u80 Z711 80),(R Z4714 u56 56),(R u80 Z711 80),(R u80 Z711 80)⟩,⟨Z1538,(R Z5734 u56 56),Z1538,Z1538⟩,⟨(R u114 Z2570 114),(R (R Z7101 u21 21) u85 85),(R u114 Z2570 114),(R u114 Z2570 114)⟩,⟨Z3569,Z7678,Z3569,Z3569⟩⟩,⟨⟨(R u114 Z925 114),Z5083,(R u114 Z925 114),(R u114 Z925 114)⟩,⟨Z1801,Z6758,Z1801,Z1801⟩,⟨(R u101 Z2738 101),(R (R Z7218 u21 21) u85 85),(R u101 Z2738 101),(R u101 Z2738 101)⟩,⟨Z3811,(R (R Z7821 u44 44) u108 108),Z3811,Z3811⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3818,(R (R Z7828 u44 44) u108 108),(R u1 Z6 1)⟩,⟨Z936,Z5091,Z936,Z936⟩,⟨Z1815,(R (R Z6766 u21 21) u85 85),Z1815,Z1815⟩,⟨(R (R (R Z2776 u38 38) u50 50) u56 56),(R (R Z7223 u21 21) u85 85),(R (R (R Z2776 u38 38) u50 50) u56 56),(R (R (R Z2776 u38 38) u50 50) u56 56)⟩⟩,⟨⟨(R u72 Z185 72),Z4184,(R u72 Z185 72),(R u72 Z185 72)⟩,⟨Z1148,Z5255,Z1148,Z1148⟩,⟨(R u72 Z2056 72),Z6895,(R u72 Z2056 72),(R u72 Z2056 72)⟩,⟨(R u121 Z2979 121),(R (R Z7379 u44 44) u108 108),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u27 Z522 27),Z4472,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R (R u91 (R Z1393 u89 89) 91) u123 123),(R Z5466 u36 36),(R (R u91 (R Z1393 u89 89) 91) u123 123),(R (R u91 (R Z1393 u89 89) 91) u123 123)⟩,⟨(R Z2350 u38 38),(R (R Z7002 u44 44) u108 108),(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨(R u64 Z3280 64),(R (R Z7586 u21 21) u85 85),(R u64 Z3280 64),(R u64 Z3280 64)⟩⟩,⟨⟨Z716,Z4724,Z716,Z716⟩,⟨Z1543,(R Z5748 u56 56),Z1543,Z1543⟩,⟨(R u114 Z2578 114),Z7108,(R u114 Z2578 114),(R u114 Z2578 114)⟩,⟨Z3577,Z7693,Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3890,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z990,Z5125,Z990,Z990⟩,⟨(R u37 Z1879 37),(R (R Z6810 u21 21) u85 85),(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R Z2831 u56 56),Z7252,(R Z2831 u56 56),(R Z2831 u56 56)⟩⟩,⟨⟨(R Z298 u102 102),Z4250,(R Z298 u102 102),(R Z298 u102 102)⟩,⟨Z1199,(R Z5317 u36 36),Z1199,Z1199⟩,⟨Z2148,Z6915,Z2148,Z2148⟩,⟨(R u121 Z3132 121),Z7503,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z593,Z4542,Z593,Z593⟩,⟨(R u91 Z1427 91),Z5535,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2386,(R (R Z7020 u44 44) u108 108),Z2386,Z2386⟩,⟨Z3359,(R (R Z7606 u21 21) u85 85),Z3359,Z3359⟩⟩,⟨⟨(R u80 Z755 80),Z4918,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u91 Z1584 91),Z5814,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2600,Z7131,Z2600,Z2600⟩,⟨Z3632,Z7739,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4112,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1029,(R Z5156 u36 36),Z1029,Z1029⟩,⟨(R u37 Z1959 37),Z6839,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨Z2891,Z7283,Z2891,Z2891⟩⟩,⟨⟨(R u80 (R u72 Z396 72) 80),Z4314,(R u80 (R u72 Z396 72) 80),(R u80 (R u72 Z396 72) 80)⟩,⟨(R u72 Z1239 72),Z5370,(R u72 Z1239 72),(R u72 Z1239 72)⟩,⟨(R (R Z2195 u44 44) u59 59),Z6954,(R (R Z2195 u44 44) u59 59),(R (R Z2195 u44 44) u59 59)⟩,⟨Z3193,Z7525,Z3193,Z3193⟩⟩,⟨⟨Z670,(R Z4608 u56 56),Z670,Z670⟩,⟨Z1501,(R Z5604 u56 56),Z1501,Z1501⟩,⟨Z2424,Z7048,Z2424,Z2424⟩,⟨Z3434,(R (R Z7625 u21 21) u85 85),Z3434,Z3434⟩⟩,⟨⟨(R u80 Z815 80),Z4988,(R u80 Z815 80),(R u80 Z815 80)⟩,⟨(R u80 Z1635 80),Z6717,(R u80 Z1635 80),(R u80 Z1635 80)⟩,⟨Z2656,Z7160,Z2656,Z2656⟩,⟨Z3691,Z7764,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4144,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1114,(R Z5189 u56 56),Z1114,Z1114⟩,⟨(R u101 Z1997 101),(R (R Z6864 u44 44) u108 108),(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨(R u121 Z2939 121),Z7335,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z473,Z4396,Z473,Z473⟩,⟨Z1345,Z5415,Z1345,Z1345⟩,⟨Z2299,Z6976,Z2299,Z2299⟩,⟨Z3251,(R (R Z7567 u21 21) u85 85),Z3251,Z3251⟩⟩,⟨⟨(R u80 Z699 80),Z4666,(R u80 Z699 80),(R u80 Z699 80)⟩,⟨Z1517,Z5688,Z1517,Z1517⟩,⟨(R u80 Z2470 80),Z7087,(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨Z3530,(R (R Z7660 u44 44) u108 108),Z3530,Z3530⟩⟩,⟨⟨Z904,Z5065,Z904,Z904⟩,⟨(R (R (R Z1735 u36 36) u38 38) u50 50),(R (R Z6741 u44 44) u108 108),(R (R (R Z1735 u36 36) u38 38) u50 50),(R (R (R Z1735 u36 36) u38 38) u50 50)⟩,⟨Z2690,Z7203,Z2690,Z2690⟩,⟨Z3756,(R (R Z7801 u44 44) u108 108),Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3854,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u27 Z954 27),Z5102,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1848,Z6775,Z1848,Z1848⟩,⟨(R u114 Z2780 114),Z7232,(R u114 Z2780 114),(R u114 Z2780 114)⟩⟩,⟨⟨(R u37 (R u1 Z207 1) 37),Z4206,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨Z1167,Z5278,Z1167,Z1167⟩,⟨(R u57 Z2076 57),Z6899,(R u57 Z2076 57),(R u57 Z2076 57)⟩,⟨Z3052,(R (R Z7489 u21 21) u85 85),Z3052,Z3052⟩⟩,⟨⟨(R u91 Z554 91),Z4504,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u27 Z1397 27),(R Z5490 u56 56),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R Z2355 u38 38),Z7006,(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨Z3317,(R (R Z7591 u21 21) u85 85),Z3317,Z3317⟩⟩,⟨⟨Z735,Z4732,Z735,Z735⟩,⟨Z1549,Z5752,Z1549,Z1549⟩,⟨(R u114 Z2582 114),Z7113,(R u114 Z2582 114),(R u114 Z2582 114)⟩,⟨Z3591,Z7701,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4052,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1001,(R Z5134 u56 56),Z1001,Z1001⟩,⟨(R (R u37 Z1888 37) u38 38),(R (R Z6814 u21 21) u85 85),(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,⟨Z2840,Z7266,Z2840,Z2840⟩⟩,⟨⟨(R Z324 u8 8),Z4266,(R Z324 u8 8),(R Z324 u8 8)⟩,⟨Z1203,Z5333,Z1203,Z1203⟩,⟨Z2161,Z6924,Z2161,Z2161⟩,⟨(R u121 Z3142 121),Z7507,(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨Z605,Z4550,Z605,Z605⟩,⟨(R (R Z1469 u21 21) u25 25),Z5569,(R (R Z1469 u21 21) u25 25),(R (R Z1469 u21 21) u25 25)⟩,⟨Z2395,Z7027,Z2395,Z2395⟩,⟨Z3376,(R (R Z7610 u21 21) u85 85),Z3376,Z3376⟩⟩,⟨⟨(R u80 Z760 80),Z4924,(R u80 Z760 80),(R u80 Z760 80)⟩,⟨(R u91 Z1591 91),(R Z5847 u56 56),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R Z2619 u59 59),Z7139,(R Z2619 u59 59),(R Z2619 u59 59)⟩,⟨Z3639,Z7744,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4122,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1038,(R Z5168 u56 56),Z1038,Z1038⟩,⟨(R u37 Z1969 37),Z6843,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R Z2906 u128 128),Z7309,(R Z2906 u128 128),(R Z2906 u128 128)⟩⟩,⟨⟨Z406,(R Z4330 u36 36),Z406,Z406⟩,⟨(R u72 Z1244 72),(R (R Z5378 u36 36) u56 56),(R u72 Z1244 72),(R u72 Z1244 72)⟩,⟨Z2214,(R (R Z6960 u21 21) u85 85),Z2214,Z2214⟩,⟨Z3203,Z7533,Z3203,Z3203⟩⟩,⟨⟨Z678,Z4620,Z678,Z678⟩,⟨Z1505,Z5630,Z1505,Z1505⟩,⟨Z2430,(R (R Z7055 u21 21) u85 85),Z2430,Z2430⟩,⟨Z3454,Z7640,Z3454,Z3454⟩⟩,⟨⟨(R u80 (R u72 Z820 72) 80),Z4999,(R u80 (R u72 Z820 72) 80),(R u80 (R u72 Z820 72) 80)⟩,⟨(R u80 Z1646 80),Z6721,(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R u114 Z2674 114),Z7167,(R u114 Z2674 114),(R u114 Z2674 114)⟩,⟨Z3708,(R (R Z7776 u44 44) u108 108),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4152 u36 36),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1134,Z5214,Z1134,Z1134⟩,⟨Z2009,Z6869,Z2009,Z2009⟩,⟨Z2946,Z7347,Z2946,Z2946⟩⟩,⟨⟨Z483,Z4416,Z483,Z483⟩,⟨Z1353,Z5432,Z1353,Z1353⟩,⟨(R u101 Z2311 101),Z6983,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R (R Z3259 u123 123) u128 128),(R (R (R (R Z7571 u21 21) u44 44) u85 85) u108 108),(R (R Z3259 u123 123) u128 128),(R (R Z3259 u123 123) u128 128)⟩⟩,⟨⟨Z703,Z4672,Z703,Z703⟩,⟨Z1526,Z5692,Z1526,Z1526⟩,⟨(R u57 Z2503 57),Z7092,(R u57 Z2503 57),(R u57 Z2503 57)⟩,⟨Z3545,(R (R Z7667 u44 44) u108 108),Z3545,Z3545⟩⟩,⟨⟨(R Z909 u50 50),Z5072,(R Z909 u50 50),(R Z909 u50 50)⟩,⟨(R u114 Z1754 114),Z6745,(R u114 Z1754 114),(R u114 Z1754 114)⟩,⟨(R u37 Z2703 37),(R (R Z7208 u44 44) u108 108),(R u37 Z2703 37),(R u37 Z2703 37)⟩,⟨Z3789,Z7806,Z3789,Z3789⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3863,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u91 Z971 91),Z5113,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1860,Z6796,Z1860,Z1860⟩,⟨(R u114 Z2792 114),Z7238,(R u114 Z2792 114),(R u114 Z2792 114)⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z4226,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨Z1183,Z5293,Z1183,Z1183⟩,⟨(R u121 Z2102 121),Z6906,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R (R (R Z3101 u108 108) u123 123) u128 128),(R (R Z7493 u21 21) u85 85),(R (R (R Z3101 u108 108) u123 123) u128 128),(R (R (R Z3101 u108 108) u123 123) u128 128)⟩⟩,⟨⟨Z565,(R Z4516 u36 36),Z565,Z565⟩,⟨(R u27 Z1401 27),(R Z5503 u56 56),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2371,Z7011,Z2371,Z2371⟩,⟨Z3326,(R (R Z7595 u21 21) u85 85),Z3326,Z3326⟩⟩,⟨⟨Z744,Z4908,Z744,Z744⟩,⟨(R u27 Z1554 27),(R Z5772 u36 36),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u114 Z2586 114),Z7118,(R u114 Z2586 114),(R u114 Z2586 114)⟩,⟨Z3602,(R (R Z7713 u44 44) u108 108),Z3602,Z3602⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4080,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1006,(R Z5144 u56 56),Z1006,Z1006⟩,⟨(R u101 Z1897 101),(R (R Z6822 u44 44) u108 108),(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨Z2852,(R (R Z7272 u44 44) u108 108),Z2852,Z2852⟩⟩,⟨⟨(R u80 (R u72 Z384 72) 80),Z4286,(R u80 (R u72 Z384 72) 80),(R u80 (R u72 Z384 72) 80)⟩,⟨(R (R Z1225 u8 8) u56 56),(R Z5353 u36 36),(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,⟨(R Z2165 u108 108),Z6930,(R Z2165 u108 108),(R Z2165 u108 108)⟩,⟨Z3155,Z7513,Z3155,Z3155⟩⟩,⟨⟨Z630,(R Z4564 u36 36),Z630,Z630⟩,⟨Z1483,(R Z5583 u56 56),Z1483,Z1483⟩,⟨Z2409,Z7039,Z2409,Z2409⟩,⟨Z3384,(R (R (R (R Z7615 u21 21) u44 44) u85 85) u108 108),Z3384,Z3384⟩⟩,⟨⟨(R u80 Z807 80),Z4934,(R u80 Z807 80),(R u80 Z807 80)⟩,⟨(R u91 Z1598 91),Z5851,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2630,Z7146,Z2630,Z2630⟩,⟨Z3645,(R (R Z7750 u44 44) u108 108),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4132,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1095,(R Z5174 u56 56),Z1095,Z1095⟩,⟨(R u37 Z1973 37),Z6850,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R Z2911 u128 128),(R (R Z7322 u21 21) u85 85),(R Z2911 u128 128),(R Z2911 u128 128)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4356 u56 56),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1307,Z5388,Z1307,Z1307⟩,⟨(R (R Z2221 u108 108) u123 123),(R (R (R (R Z6964 u21 21) u44 44) u85 85) u108 108),(R (R Z2221 u108 108) u123 123),(R (R Z2221 u108 108) u123 123)⟩,⟨(R Z3207 u128 128),Z7543,(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨Z688,Z4648,Z688,Z688⟩,⟨Z1509,Z5636,Z1509,Z1509⟩,⟨Z2434,Z7059,Z2434,Z2434⟩,⟨Z3463,Z7646,Z3463,Z3463⟩⟩,⟨⟨(R u80 Z826 80),Z5039,(R u80 Z826 80),(R u80 Z826 80)⟩,⟨(R u37 (R u1 Z1672 1) 37),Z6726,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2680,Z7177,Z2680,Z2680⟩,⟨Z3722,(R (R Z7780 u44 44) u108 108),Z3722,Z3722⟩⟩⟩,⟨⟨⟨Z155,Z4162,Z155,Z155⟩,⟨Z1139,Z5227,Z1139,Z1139⟩,⟨(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),Z6881,(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56)⟩,⟨(R u57 Z2953 57),Z7358,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z506,Z4436,Z506,Z506⟩,⟨(R Z1358 u89 89),Z5443,(R Z1358 u89 89),(R Z1358 u89 89)⟩,⟨(R u101 Z2320 101),Z6989,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R u64 Z3265 64),(R (R Z7575 u21 21) u85 85),(R u64 Z3265 64),(R u64 Z3265 64)⟩⟩,⟨⟨(R u80 Z708 80),Z4704,(R u80 Z708 80),(R u80 Z708 80)⟩,⟨Z1533,Z5705,Z1533,Z1533⟩,⟨(R u121 Z2529 121),(R (R Z7098 u21 21) u85 85),(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3563,(R (R Z7671 u44 44) u108 108),Z3563,Z3563⟩⟩,⟨⟨Z920,(R Z5078 u36 36),Z920,Z920⟩,⟨(R Z1788 u36 36),Z6755,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u101 Z2729 101),(R (R Z7215 u21 21) u85 85),(R u101 Z2729 101),(R u101 Z2729 101)⟩,⟨Z3805,(R (R Z7818 u44 44) u108 108),Z3805,Z3805⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3873,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u91 Z980 91),Z5120,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R Z1868 u108 108),(R (R Z6806 u21 21) u85 85),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨Z2806,Z7246,Z2806,Z2806⟩⟩,⟨⟨(R (R Z271 u8 8) u38 38),Z4242,(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨(R Z1195 u85 85),(R Z5309 u56 56),(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨Z2117,(R (R Z6910 u44 44) u108 108),Z2117,Z2117⟩,⟨(R u57 Z3111 57),(R (R Z7497 u21 21) u85 85),(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩,⟨⟨(R (R Z588 u16 16) u44 44),Z4528,(R (R Z588 u16 16) u44 44),(R (R Z588 u16 16) u44 44)⟩,⟨(R u91 Z1422 91),Z5507,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R Z2379 u102 102),(R (R Z7016 u44 44) u108 108),(R Z2379 u102 102),(R Z2379 u102 102)⟩,⟨Z3351,(R (R Z7600 u21 21) u85 85),Z3351,Z3351⟩⟩,⟨⟨(R u80 Z751 80),Z4913,(R u80 Z751 80),(R u80 Z751 80)⟩,⟨(R u27 Z1564 27),(R (R Z5785 u36 36) u56 56),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R u114 Z2590 114),Z7124,(R u114 Z2590 114),(R u114 Z2590 114)⟩,⟨Z3615,(R (R Z7734 u44 44) u108 108),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4096,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1016,(R Z5150 u36 36),Z1016,Z1016⟩,⟨(R u101 Z1902 101),Z6826,(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨Z2858,(R (R Z7276 u44 44) u108 108),Z2858,Z2858⟩⟩,⟨⟨(R u72 Z389 72),(R Z4300 u56 56),(R u72 Z389 72),(R u72 Z389 72)⟩,⟨Z1232,Z5361,Z1232,Z1232⟩,⟨(R Z2169 u108 108),Z6949,(R Z2169 u108 108),(R Z2169 u108 108)⟩,⟨(R u64 Z3174 64),Z7520,(R u64 Z3174 64),(R u64 Z3174 64)⟩⟩,⟨⟨Z665,(R Z4584 u36 36),Z665,Z665⟩,⟨(R Z1496 u89 89),(R Z5594 u56 56),(R Z1496 u89 89),(R Z1496 u89 89)⟩,⟨Z2416,Z7043,Z2416,Z2416⟩,⟨Z3413,(R (R Z7620 u21 21) u85 85),Z3413,Z3413⟩⟩,⟨⟨(R u80 (R u72 Z811 72) 80),Z4979,(R u80 (R u72 Z811 72) 80),(R u80 (R u72 Z811 72) 80)⟩,⟨Z1617,(R Z5870 u56 56),Z1617,Z1617⟩,⟨(R Z2642 u123 123),(R (R Z7155 u44 44) u108 108),(R Z2642 u123 123),(R Z2642 u123 123)⟩,⟨Z3666,Z7755,Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4136,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1109,Z5184,Z1109,Z1109⟩,⟨(R u101 Z1987 101),Z6858,(R u101 Z1987 101),(R u101 Z1987 101)⟩,⟨(R u57 Z2926 57),(R (R Z7326 u21 21) u85 85),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R Z455 u89 89),Z4368,(R Z455 u89 89),(R Z455 u89 89)⟩,⟨(R Z1329 u25 25),Z5402,(R Z1329 u25 25),(R Z1329 u25 25)⟩,⟨(R u37 Z2281 37),(R (R Z6968 u21 21) u85 85),(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨Z3211,(R (R Z7549 u44 44) u108 108),Z3211,Z3211⟩⟩,⟨⟨(R Z694 u16 16),(R Z4660 u56 56),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1513,(R Z5659 u56 56),Z1513,Z1513⟩,⟨(R u64 Z2443 64),Z7083,(R u64 Z2443 64),(R u64 Z2443 64)⟩,⟨Z3489,Z7654,Z3489,Z3489⟩⟩,⟨⟨(R u65 Z859 65),(R Z5053 u56 56),(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u101 (R u65 Z1704 65) 101),(R (R Z6735 u21 21) u85 85),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R u114 Z2686 114),Z7182,(R u114 Z2686 114),(R u114 Z2686 114)⟩,⟨Z3746,Z7787,Z3746,Z3746⟩⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u36 36),(R Z4174 u56 56),(R (R Z166 u8 8) u36 36),(R (R Z166 u8 8) u36 36)⟩,⟨(R Z1143 u85 85),Z5240,(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨(R u72 Z2046 72),Z6891,(R u72 Z2046 72),(R u72 Z2046 72)⟩,⟨(R u121 Z2975 121),Z7372,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z510,(R Z4456 u56 56),Z510,Z510⟩,⟨(R u91 Z1381 91),(R Z5460 u56 56),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2341,Z6995,Z2341,Z2341⟩,⟨(R u64 Z3271 64),(R (R (R (R Z7581 u21 21) u44 44) u85 85) u108 108),(R u64 Z3271 64),(R u64 Z3271 64)⟩⟩,⟨⟨(R u80 Z712 80),(R Z4716 u56 56),(R u80 Z712 80),(R u80 Z712 80)⟩,⟨Z1539,Z5735,Z1539,Z1539⟩,⟨(R u114 Z2571 114),(R (R Z7102 u21 21) u85 85),(R u114 Z2571 114),(R u114 Z2571 114)⟩,⟨Z3570,Z7680,Z3570,Z3570⟩⟩,⟨⟨(R u114 Z927 114),(R Z5084 u56 56),(R u114 Z927 114),(R u114 Z927 114)⟩,⟨Z1808,Z6759,Z1808,Z1808⟩,⟨(R u101 Z2740 101),(R (R Z7219 u21 21) u85 85),(R u101 Z2740 101),(R u101 Z2740 101)⟩,⟨Z3813,(R (R Z7823 u44 44) u108 108),Z3813,Z3813⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3823,(R (R Z7830 u44 44) u108 108),(R u1 Z8 1)⟩,⟨(R u27 Z941 27),Z5095,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1817,Z6770,Z1817,Z1817⟩,⟨(R (R Z2777 u38 38) u56 56),(R (R Z7224 u21 21) u85 85),(R (R Z2777 u38 38) u56 56),(R (R Z2777 u38 38) u56 56)⟩⟩,⟨⟨(R u72 Z186 72),Z4190,(R u72 Z186 72),(R u72 Z186 72)⟩,⟨Z1154,Z5256,Z1154,Z1154⟩,⟨(R u72 Z2057 72),Z6896,(R u72 Z2057 72),(R u72 Z2057 72)⟩,⟨(R u121 (R u114 Z2980 114) 121),(R (R Z7380 u44 44) u108 108),(R u121 (R u114 Z2980 114) 121),(R u121 (R u114 Z2980 114) 121)⟩⟩,⟨⟨(R u27 Z531 27),Z4488,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨Z1394,(R (R Z5469 u36 36) u56 56),Z1394,Z1394⟩,⟨(R Z2351 u38 38),Z7003,(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨(R u64 Z3283 64),(R (R Z7588 u21 21) u85 85),(R u64 Z3283 64),(R u64 Z3283 64)⟩⟩,⟨⟨Z717,Z4726,Z717,Z717⟩,⟨Z1544,(R Z5749 u56 56),Z1544,Z1544⟩,⟨(R u114 Z2579 114),Z7109,(R u114 Z2579 114),(R u114 Z2579 114)⟩,⟨Z3578,Z7695,Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3891,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z992,Z5127,Z992,Z992⟩,⟨(R u37 Z1880 37),(R (R (R (R Z6811 u21 21) u44 44) u85 85) u108 108),(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2834,Z7253,Z2834,Z2834⟩⟩,⟨⟨Z300,Z4252,Z300,Z300⟩,⟨(R Z1200 u85 85),Z5320,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨Z2150,Z6921,Z2150,Z2150⟩,⟨(R u121 Z3136 121),Z7504,(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨(R u80 Z596 80),Z4544,(R u80 Z596 80),(R u80 Z596 80)⟩,⟨(R u91 Z1429 91),(R Z5538 u56 56),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2388,Z7022,Z2388,Z2388⟩,⟨Z3372,(R (R Z7607 u21 21) u85 85),Z3372,Z3372⟩⟩,⟨⟨(R u80 Z757 80),Z4919,(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R u91 Z1585 91),(R Z5819 u56 56),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2604,Z7132,Z2604,Z2604⟩,⟨Z3633,(R (R Z7741 u44 44) u108 108),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4114,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1031,Z5158,Z1031,Z1031⟩,⟨(R u37 Z1960 37),Z6840,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨Z2892,Z7290,Z2892,Z2892⟩⟩,⟨⟨(R u80 (R u72 Z397 72) 80),Z4322,(R u80 (R u72 Z397 72) 80),(R u80 (R u72 Z397 72) 80)⟩,⟨(R u72 Z1241 72),Z5372,(R u72 Z1241 72),(R u72 Z1241 72)⟩,⟨Z2207,Z6956,Z2207,Z2207⟩,⟨Z3194,Z7526,Z3194,Z3194⟩⟩,⟨⟨Z671,Z4612,Z671,Z671⟩,⟨Z1502,Z5606,Z1502,Z1502⟩,⟨Z2425,Z7049,Z2425,Z2425⟩,⟨Z3437,(R (R Z7628 u21 21) u85 85),Z3437,Z3437⟩⟩,⟨⟨(R u80 Z816 80),Z4989,(R u80 Z816 80),(R u80 Z816 80)⟩,⟨(R u80 Z1640 80),(R (R Z6718 u21 21) u85 85),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R (R (R Z2670 u36 36) u50 50) u56 56),Z7161,(R (R (R Z2670 u36 36) u50 50) u56 56),(R (R (R Z2670 u36 36) u50 50) u56 56)⟩,⟨Z3692,Z7766,Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4146,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1115,Z5190,Z1115,Z1115⟩,⟨(R u101 Z1998 101),(R (R Z6865 u44 44) u108 108),(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨(R u121 Z2940 121),(R (R Z7336 u44 44) u108 108),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z475,(R Z4406 u56 56),Z475,Z475⟩,⟨Z1347,Z5417,Z1347,Z1347⟩,⟨(R u101 Z2304 101),Z6977,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨Z3252,(R (R Z7568 u21 21) u85 85),Z3252,Z3252⟩⟩,⟨⟨(R u80 Z700 80),Z4667,(R u80 Z700 80),(R u80 Z700 80)⟩,⟨Z1518,(R Z5689 u56 56),Z1518,Z1518⟩,⟨(R u80 Z2476 80),(R (R Z7088 u44 44) u108 108),(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨Z3539,Z7661,Z3539,Z3539⟩⟩,⟨⟨(R Z905 u50 50),Z5066,(R Z905 u50 50),(R Z905 u50 50)⟩,⟨(R (R Z1737 u38 38) u50 50),Z6742,(R (R Z1737 u38 38) u50 50),(R (R Z1737 u38 38) u50 50)⟩,⟨Z2691,Z7205,Z2691,Z2691⟩,⟨Z3763,Z7803,Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3858,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u27 Z956 27),Z5106,(R u27 Z956 27),(R u27 Z956 27)⟩,⟨Z1850,(R (R Z6793 u21 21) u85 85),Z1850,Z1850⟩,⟨(R u114 Z2784 114),Z7233,(R u114 Z2784 114),(R u114 Z2784 114)⟩⟩,⟨⟨(R u37 (R u1 Z212 1) 37),Z4210,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨Z1168,Z5285,Z1168,Z1168⟩,⟨(R u121 Z2093 121),Z6901,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R (R Z3076 u44 44) u59 59),(R (R Z7490 u21 21) u85 85),(R (R Z3076 u44 44) u59 59),(R (R Z3076 u44 44) u59 59)⟩⟩,⟨⟨(R u91 Z557 91),Z4506,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u27 Z1398 27),Z5491,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2358,Z7007,Z2358,Z2358⟩,⟨Z3319,(R (R Z7592 u21 21) u85 85),Z3319,Z3319⟩⟩,⟨⟨Z738,Z4904,Z738,Z738⟩,⟨Z1550,(R Z5754 u36 36),Z1550,Z1550⟩,⟨(R u114 Z2583 114),Z7114,(R u114 Z2583 114),(R u114 Z2583 114)⟩,⟨Z3593,Z7703,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4054,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1002,Z5135,Z1002,Z1002⟩,⟨(R u101 Z1894 101),(R (R Z6815 u21 21) u85 85),(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨Z2841,Z7267,Z2841,Z2841⟩⟩,⟨⟨(R u72 Z334 72),Z4270,(R u72 Z334 72),(R u72 Z334 72)⟩,⟨Z1206,(R Z5336 u56 56),Z1206,Z1206⟩,⟨Z2162,(R (R Z6925 u44 44) u108 108),Z2162,Z2162⟩,⟨(R u121 Z3143 121),Z7509,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨(R u80 Z608 80),Z4552,(R u80 Z608 80),(R u80 Z608 80)⟩,⟨(R Z1470 u25 25),Z5570,(R Z1470 u25 25),(R Z1470 u25 25)⟩,⟨Z2401,Z7029,Z2401,Z2401⟩,⟨Z3378,(R (R (R (R Z7612 u21 21) u44 44) u85 85) u108 108),Z3378,Z3378⟩⟩,⟨⟨Z770,Z4925,Z770,Z770⟩,⟨(R u91 Z1592 91),(R Z5848 u56 56),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2623,Z7140,Z2623,Z2623⟩,⟨Z3641,Z7745,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4124,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1039,Z5170,Z1039,Z1039⟩,⟨(R u37 Z1970 37),Z6844,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R Z2907 u128 128),Z7310,(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩,⟨⟨(R u1 Z411 1),Z4342,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1245,(R Z5380 u36 36),Z1245,Z1245⟩,⟨(R (R Z2217 u108 108) u123 123),(R (R Z6961 u21 21) u85 85),(R (R Z2217 u108 108) u123 123),(R (R Z2217 u108 108) u123 123)⟩,⟨Z3204,Z7536,Z3204,Z3204⟩⟩,⟨⟨Z679,Z4624,Z679,Z679⟩,⟨Z1506,Z5633,Z1506,Z1506⟩,⟨Z2431,Z7056,Z2431,Z2431⟩,⟨Z3456,Z7643,Z3456,Z3456⟩⟩,⟨⟨(R u80 (R u72 Z821 72) 80),Z5000,(R u80 (R u72 Z821 72) 80),(R u80 (R u72 Z821 72) 80)⟩,⟨(R u80 Z1649 80),Z6723,(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R u114 Z2675 114),Z7168,(R u114 Z2675 114),(R u114 Z2675 114)⟩,⟨Z3716,(R (R Z7777 u44 44) u108 108),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4154,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1136,Z5215,Z1136,Z1136⟩,⟨Z2011,Z6870,Z2011,Z2011⟩,⟨(R u57 Z2949 57),Z7349,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z491,Z4424,Z491,Z491⟩,⟨(R Z1355 u89 89),Z5436,(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨(R u101 Z2313 101),(R (R Z6985 u44 44) u108 108),(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R (R Z3260 u123 123) u128 128),(R (R Z7572 u21 21) u85 85),(R (R Z3260 u123 123) u128 128),(R (R Z3260 u123 123) u128 128)⟩⟩,⟨⟨Z704,(R Z4696 u56 56),Z704,Z704⟩,⟨Z1527,Z5699,Z1527,Z1527⟩,⟨(R u121 (R u114 Z2516 114) 121),(R (R Z7095 u21 21) u85 85),(R u121 (R u114 Z2516 114) 121),(R u121 (R u114 Z2516 114) 121)⟩,⟨Z3546,(R (R Z7668 u44 44) u108 108),Z3546,Z3546⟩⟩,⟨⟨(R u114 Z913 114),Z5073,(R u114 Z913 114),(R u114 Z913 114)⟩,⟨(R Z1760 u102 102),Z6748,(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u37 Z2706 37),Z7210,(R u37 Z2706 37),(R u37 Z2706 37)⟩,⟨Z3791,Z7808,Z3791,Z3791⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3864,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u91 Z973 91),Z5115,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R Z1865 u108 108),(R (R Z6799 u44 44) u108 108),(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨Z2794,(R (R Z7241 u44 44) u108 108),Z2794,Z2794⟩⟩,⟨⟨Z247,Z4228,Z247,Z247⟩,⟨Z1184,(R Z5294 u56 56),Z1184,Z1184⟩,⟨(R u121 Z2106 121),Z6907,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R (R Z3102 u108 108) u123 123),(R (R (R (R Z7494 u21 21) u44 44) u85 85) u108 108),(R (R Z3102 u108 108) u123 123),(R (R Z3102 u108 108) u123 123)⟩⟩,⟨⟨Z567,Z4520,Z567,Z567⟩,⟨(R u27 Z1402 27),(R Z5504 u56 56),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2374,Z7012,Z2374,Z2374⟩,⟨Z3337,(R (R Z7597 u21 21) u85 85),Z3337,Z3337⟩⟩,⟨⟨(R Z745 u16 16),Z4909,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u27 Z1558 27),(R (R Z5779 u36 36) u56 56),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u114 Z2587 114),Z7119,(R u114 Z2587 114),(R u114 Z2587 114)⟩,⟨Z3603,(R (R Z7715 u44 44) u108 108),Z3603,Z3603⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4084 u36 36),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1008,Z5146,Z1008,Z1008⟩,⟨(R u101 Z1898 101),Z6823,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2853,(R (R Z7273 u44 44) u108 108),Z2853,Z2853⟩⟩,⟨⟨(R u72 Z385 72),Z4288,(R u72 Z385 72),(R u72 Z385 72)⟩,⟨(R (R Z1226 u8 8) u56 56),Z5356,(R (R Z1226 u8 8) u56 56),(R (R Z1226 u8 8) u56 56)⟩,⟨(R Z2166 u108 108),(R (R Z6946 u21 21) u85 85),(R Z2166 u108 108),(R Z2166 u108 108)⟩,⟨Z3158,(R (R Z7515 u44 44) u108 108),Z3158,Z3158⟩⟩,⟨⟨Z640,(R (R Z4574 u36 36) u56 56),Z640,Z640⟩,⟨Z1489,Z5587,Z1489,Z1489⟩,⟨Z2411,(R (R Z7040 u21 21) u85 85),Z2411,Z2411⟩,⟨Z3385,(R (R (R (R Z7616 u21 21) u44 44) u85 85) u108 108),Z3385,Z3385⟩⟩,⟨⟨(R u80 (R u72 Z808 72) 80),Z4935,(R u80 (R u72 Z808 72) 80),(R u80 (R u72 Z808 72) 80)⟩,⟨Z1603,Z5852,Z1603,Z1603⟩,⟨Z2632,(R (R Z7152 u44 44) u108 108),Z2632,Z2632⟩,⟨Z3651,(R (R Z7751 u44 44) u108 108),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4133,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1106,Z5175,Z1106,Z1106⟩,⟨(R u37 Z1974 37),Z6851,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R u57 Z2917 57),(R (R Z7323 u21 21) u85 85),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u65 Z443 65),Z4358,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1321,(R Z5399 u56 56),Z1321,Z1321⟩,⟨(R Z2222 u123 123),(R (R Z6965 u21 21) u85 85),(R Z2222 u123 123),(R Z2222 u123 123)⟩,⟨(R Z3208 u128 128),(R (R Z7546 u44 44) u108 108),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨Z689,Z4656,Z689,Z689⟩,⟨Z1510,(R Z5648 u56 56),Z1510,Z1510⟩,⟨Z2435,Z7062,Z2435,Z2435⟩,⟨Z3465,Z7647,Z3465,Z3465⟩⟩,⟨⟨(R u1 Z833 1),Z5040,(R u1 Z833 1),(R u1 Z833 1)⟩,⟨(R u101 (R u65 Z1692 65) 101),Z6727,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨Z2681,Z7178,Z2681,Z2681⟩,⟨Z3724,Z7782,Z3724,Z3724⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z4164,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z1140,Z5228,Z1140,Z1140⟩,⟨(R (R (R Z2035 u8 8) u38 38) u56 56),Z6887,(R (R (R Z2035 u8 8) u38 38) u56 56),(R (R (R Z2035 u8 8) u38 38) u56 56)⟩,⟨(R u57 Z2956 57),(R (R Z7363 u44 44) u108 108),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z507,Z4442,Z507,Z507⟩,⟨(R (R u27 (R Z1377 u25 25) 27) u59 59),(R Z5450 u56 56),(R (R u27 (R Z1377 u25 25) 27) u59 59),(R (R u27 (R Z1377 u25 25) 27) u59 59)⟩,⟨(R u101 Z2322 101),Z6992,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R u64 Z3267 64),(R (R Z7576 u21 21) u85 85),(R u64 Z3267 64),(R u64 Z3267 64)⟩⟩,⟨⟨(R u80 Z709 80),(R Z4710 u56 56),(R u80 Z709 80),(R u80 Z709 80)⟩,⟨Z1535,(R Z5710 u36 36),Z1535,Z1535⟩,⟨(R u121 Z2532 121),(R (R Z7099 u21 21) u85 85),(R u121 Z2532 121),(R u121 Z2532 121)⟩,⟨Z3564,Z7673,Z3564,Z3564⟩⟩,⟨⟨(R u114 Z922 114),Z5079,(R u114 Z922 114),(R u114 Z922 114)⟩,⟨Z1791,Z6756,Z1791,Z1791⟩,⟨(R u101 Z2732 101),(R (R Z7216 u21 21) u85 85),(R u101 Z2732 101),(R u101 Z2732 101)⟩,⟨Z3809,(R (R Z7819 u44 44) u108 108),Z3809,Z3809⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3875,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u91 Z982 91),Z5122,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R Z1869 u108 108),(R (R Z6807 u21 21) u85 85),(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨Z2819,Z7249,Z2819,Z2819⟩⟩,⟨⟨(R Z272 u38 38),Z4244,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R Z1196 u85 85),Z5314,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨Z2135,Z6911,Z2135,Z2135⟩,⟨(R u57 Z3112 57),(R (R Z7498 u21 21) u85 85),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨(R Z589 u44 44),Z4536,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R u91 Z1423 91),Z5508,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R Z2380 u102 102),(R (R Z7017 u44 44) u108 108),(R Z2380 u102 102),(R Z2380 u102 102)⟩,⟨Z3352,(R (R Z7601 u21 21) u85 85),Z3352,Z3352⟩⟩,⟨⟨(R u80 Z752 80),Z4914,(R u80 Z752 80),(R u80 Z752 80)⟩,⟨(R u27 Z1565 27),(R Z5798 u56 56),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u114 Z2591 114),Z7126,(R u114 Z2591 114),(R u114 Z2591 114)⟩,⟨Z3616,Z7735,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4104,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1018,(R (R Z5153 u36 36) u56 56),Z1018,Z1018⟩,⟨(R u101 Z1903 101),Z6829,(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨Z2886,Z7278,Z2886,Z2886⟩⟩,⟨⟨(R u80 (R u72 Z390 72) 80),Z4304,(R u80 (R u72 Z390 72) 80),(R u80 (R u72 Z390 72) 80)⟩,⟨Z1234,(R Z5363 u36 36),Z1234,Z1234⟩,⟨Z2170,Z6950,Z2170,Z2170⟩,⟨Z3178,Z7522,Z3178,Z3178⟩⟩,⟨⟨Z666,(R Z4588 u36 36),Z666,Z666⟩,⟨(R (R Z1498 u85 85) u89 89),Z5595,(R (R Z1498 u85 85) u89 89),(R (R Z1498 u85 85) u89 89)⟩,⟨Z2418,Z7044,Z2418,Z2418⟩,⟨Z3417,(R (R Z7621 u21 21) u85 85),Z3417,Z3417⟩⟩,⟨⟨(R u80 (R u72 Z812 72) 80),(R Z4981 u36 36),(R u80 (R u72 Z812 72) 80),(R u80 (R u72 Z812 72) 80)⟩,⟨(R u64 Z1621 64),(R Z5871 u56 56),(R u64 Z1621 64),(R u64 Z1621 64)⟩,⟨(R Z2644 u123 123),(R (R Z7156 u44 44) u108 108),(R Z2644 u123 123),(R Z2644 u123 123)⟩,⟨Z3670,Z7757,Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4138,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1110,Z5185,Z1110,Z1110⟩,⟨(R u101 Z1988 101),Z6860,(R u101 Z1988 101),(R u101 Z1988 101)⟩,⟨(R u121 Z2931 121),(R (R Z7328 u21 21) u85 85),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z459,Z4378,Z459,Z459⟩,⟨(R Z1330 u25 25),(R Z5412 u56 56),(R Z1330 u25 25),(R Z1330 u25 25)⟩,⟨(R u37 Z2285 37),(R (R Z6969 u21 21) u85 85),(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u64 Z3214 64),(R (R Z7550 u44 44) u108 108),(R u64 Z3214 64),(R u64 Z3214 64)⟩⟩,⟨⟨(R Z695 u16 16),Z4662,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1514,Z5661,Z1514,Z1514⟩,⟨(R u64 Z2449 64),Z7084,(R u64 Z2449 64),(R u64 Z2449 64)⟩,⟨Z3491,Z7655,Z3491,Z3491⟩⟩,⟨⟨(R u65 Z872 65),Z5059,(R u65 Z872 65),(R u65 Z872 65)⟩,⟨Z1712,Z6736,Z1712,Z1712⟩,⟨(R u114 Z2687 114),Z7184,(R u114 Z2687 114),(R u114 Z2687 114)⟩,⟨Z3749,(R (R Z7797 u44 44) u108 108),Z3749,Z3749⟩⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),Z4178,(R (R Z167 u8 8) u36 36),(R (R Z167 u8 8) u36 36)⟩,⟨(R Z1144 u85 85),Z5244,(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨(R u72 Z2047 72),Z6892,(R u72 Z2047 72),(R u72 Z2047 72)⟩,⟨(R u121 Z2976 121),Z7374,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z511,Z4460,Z511,Z511⟩,⟨(R u91 Z1387 91),Z5461,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2342,Z6996,Z2342,Z2342⟩,⟨(R u64 Z3274 64),(R (R Z7582 u21 21) u85 85),(R u64 Z3274 64),(R u64 Z3274 64)⟩⟩,⟨⟨(R u80 Z713 80),(R Z4718 u56 56),(R u80 Z713 80),(R u80 Z713 80)⟩,⟨Z1540,Z5736,Z1540,Z1540⟩,⟨(R u114 Z2573 114),(R (R Z7103 u21 21) u85 85),(R u114 Z2573 114),(R u114 Z2573 114)⟩,⟨Z3572,Z7688,Z3572,Z3572⟩⟩,⟨⟨(R u114 Z928 114),Z5086,(R u114 Z928 114),(R u114 Z928 114)⟩,⟨Z1812,Z6760,Z1812,Z1812⟩,⟨(R Z2748 u85 85),(R (R (R (R Z7220 u21 21) u44 44) u85 85) u108 108),(R Z2748 u85 85),(R Z2748 u85 85)⟩,⟨Z3814,(R (R Z7824 u44 44) u108 108),Z3814,Z3814⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3824,Z7833,(R u1 Z9 1)⟩,⟨(R u27 Z945 27),(R Z5098 u56 56),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1845,Z6771,Z1845,Z1845⟩,⟨(R (R Z2778 u38 38) u50 50),(R (R Z7225 u21 21) u85 85),(R (R Z2778 u38 38) u50 50),(R (R Z2778 u38 38) u50 50)⟩⟩,⟨⟨Z191,Z4194,Z191,Z191⟩,⟨Z1156,(R Z5264 u56 56),Z1156,Z1156⟩,⟨(R Z2058 u102 102),Z6897,(R Z2058 u102 102),(R Z2058 u102 102)⟩,⟨(R u121 (R u114 Z2981 114) 121),(R (R Z7381 u44 44) u108 108),(R u121 (R u114 Z2981 114) 121),(R u121 (R u114 Z2981 114) 121)⟩⟩,⟨⟨(R u91 Z548 91),(R Z4500 u56 56),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u27 Z1395 27),Z5481,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R Z2353 u38 38),Z7004,(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨(R u64 (R Z3285 u56 56) 64),(R (R Z7589 u21 21) u85 85),(R u64 (R Z3285 u56 56) 64),(R u64 (R Z3285 u56 56) 64)⟩⟩,⟨⟨Z722,Z4728,Z722,Z722⟩,⟨Z1547,Z5750,Z1547,Z1547⟩,⟨(R u114 Z2580 114),(R (R Z7111 u44 44) u108 108),(R u114 Z2580 114),(R u114 Z2580 114)⟩,⟨Z3579,(R (R Z7698 u44 44) u108 108),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3892,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z999,(R Z5128 u36 36),Z999,Z999⟩,⟨(R u37 Z1881 37),(R (R Z6812 u21 21) u85 85),(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨Z2837,(R (R Z7258 u44 44) u108 108),Z2837,Z2837⟩⟩,⟨⟨(R Z322 u8 8),Z4254,(R Z322 u8 8),(R Z322 u8 8)⟩,⟨Z1201,(R Z5323 u56 56),Z1201,Z1201⟩,⟨Z2152,Z6922,Z2152,Z2152⟩,⟨(R u121 Z3137 121),(R (R Z7505 u44 44) u108 108),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨(R u80 Z602 80),Z4546,(R u80 Z602 80),(R u80 Z602 80)⟩,⟨(R u91 Z1430 91),(R Z5544 u36 36),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2389,Z7023,Z2389,Z2389⟩,⟨Z3373,(R (R Z7608 u21 21) u85 85),Z3373,Z3373⟩⟩,⟨⟨(R u80 Z758 80),Z4921,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u91 Z1586 91),(R Z5833 u56 56),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R Z2616 u59 59),Z7133,(R Z2616 u59 59),(R Z2616 u59 59)⟩,⟨Z3635,Z7742,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4116,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1036,(R Z5161 u56 56),Z1036,Z1036⟩,⟨(R u37 Z1961 37),(R (R Z6841 u44 44) u108 108),(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨Z2897,(R (R Z7307 u21 21) u85 85),Z2897,Z2897⟩⟩,⟨⟨(R u80 (R u72 Z399 72) 80),Z4324,(R u80 (R u72 Z399 72) 80),(R u80 (R u72 Z399 72) 80)⟩,⟨Z1242,(R Z5373 u36 36),Z1242,Z1242⟩,⟨Z2209,Z6957,Z2209,Z2209⟩,⟨Z3201,Z7529,Z3201,Z3201⟩⟩,⟨⟨Z676,Z4614,Z676,Z676⟩,⟨Z1503,(R Z5610 u36 36),Z1503,Z1503⟩,⟨Z2427,Z7051,Z2427,Z2427⟩,⟨Z3441,Z7633,Z3441,Z3441⟩⟩,⟨⟨(R u80 (R u72 Z817 72) 80),Z4993,(R u80 (R u72 Z817 72) 80),(R u80 (R u72 Z817 72) 80)⟩,⟨Z1643,Z6719,Z1643,Z1643⟩,⟨(R (R Z2672 u36 36) u56 56),Z7163,(R (R Z2672 u36 36) u56 56),(R (R Z2672 u36 36) u56 56)⟩,⟨Z3694,(R (R Z7769 u44 44) u108 108),Z3694,Z3694⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4148,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z1117 u21 21),Z5196,(R Z1117 u21 21),(R Z1117 u21 21)⟩,⟨(R u101 Z1999 101),(R (R Z6866 u44 44) u108 108),(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨(R u121 Z2942 121),Z7339,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z478,Z4412,Z478,Z478⟩,⟨Z1350,Z5424,Z1350,Z1350⟩,⟨(R u101 Z2307 101),Z6978,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨Z3257,(R (R Z7569 u21 21) u85 85),Z3257,Z3257⟩⟩,⟨⟨(R u80 Z701 80),Z4668,(R u80 Z701 80),(R u80 Z701 80)⟩,⟨Z1519,Z5690,Z1519,Z1519⟩,⟨(R (R Z2482 u108 108) u128 128),Z7089,(R (R Z2482 u108 108) u128 128),(R (R Z2482 u108 108) u128 128)⟩,⟨Z3540,Z7662,Z3540,Z3540⟩⟩,⟨⟨(R Z906 u50 50),Z5068,(R Z906 u50 50),(R Z906 u50 50)⟩,⟨(R u114 Z1752 114),Z6743,(R u114 Z1752 114),(R u114 Z1752 114)⟩,⟨Z2692,Z7206,Z2692,Z2692⟩,⟨Z3786,Z7804,Z3786,Z3786⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3859,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u91 Z964 91),Z5107,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1854,Z6794,Z1854,Z1854⟩,⟨(R u114 Z2786 114),Z7234,(R u114 Z2786 114),(R u114 Z2786 114)⟩⟩,⟨⟨(R u101 (R u65 Z227 65) 101),Z4212,(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨(R Z1170 u21 21),Z5289,(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨(R u121 Z2096 121),(R (R Z6904 u21 21) u85 85),(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R (R (R Z3099 u108 108) u123 123) u128 128),(R (R Z7491 u21 21) u85 85),(R (R (R Z3099 u108 108) u123 123) u128 128),(R (R (R Z3099 u108 108) u123 123) u128 128)⟩⟩,⟨⟨(R u91 Z558 91),Z4512,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u27 Z1399 27),Z5492,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2367,(R (R Z7009 u44 44) u108 108),Z2367,Z2367⟩,⟨Z3321,(R (R Z7593 u21 21) u85 85),Z3321,Z3321⟩⟩,⟨⟨Z739,Z4905,Z739,Z739⟩,⟨Z1551,(R (R Z5757 u36 36) u56 56),Z1551,Z1551⟩,⟨(R u114 Z2584 114),Z7115,(R u114 Z2584 114),(R u114 Z2584 114)⟩,⟨Z3595,(R (R Z7705 u44 44) u108 108),Z3595,Z3595⟩⟩⟩,⟨⟨⟨Z35,Z4058,Z35,Z35⟩,⟨Z1003,Z5136,Z1003,Z1003⟩,⟨(R u101 Z1895 101),(R (R Z6816 u21 21) u85 85),(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2845,Z7268,Z2845,Z2845⟩⟩,⟨⟨Z352,Z4272,Z352,Z352⟩,⟨Z1212,Z5345,Z1212,Z1212⟩,⟨Z2163,Z6926,Z2163,Z2163⟩,⟨(R u121 Z3144 121),Z7510,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z618,(R Z4556 u36 36),Z618,Z618⟩,⟨Z1476,Z5571,Z1476,Z1476⟩,⟨Z2403,Z7032,Z2403,Z2403⟩,⟨Z3380,(R (R (R (R Z7613 u21 21) u44 44) u85 85) u108 108),Z3380,Z3380⟩⟩,⟨⟨(R u80 (R u72 Z805 72) 80),Z4930,(R u80 (R u72 Z805 72) 80),(R u80 (R u72 Z805 72) 80)⟩,⟨(R u91 Z1596 91),(R Z5849 u56 56),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2626,Z7141,Z2626,Z2626⟩,⟨Z3642,(R (R Z7748 u44 44) u108 108),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4126,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1040,Z5171,Z1040,Z1040⟩,⟨(R u37 Z1971 37),Z6846,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R Z2909 u128 128),(R (R Z7313 u44 44) u108 108),(R Z2909 u128 128),(R Z2909 u128 128)⟩⟩,⟨⟨(R u65 Z434 65),Z4344,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u72 Z1247 72),(R Z5381 u36 36),(R u72 Z1247 72),(R u72 Z1247 72)⟩,⟨(R (R Z2219 u108 108) u123 123),(R (R Z6962 u21 21) u85 85),(R (R Z2219 u108 108) u123 123),(R (R Z2219 u108 108) u123 123)⟩,⟨(R Z3205 u128 128),Z7537,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨Z680,(R Z4636 u56 56),Z680,Z680⟩,⟨Z1507,(R Z5634 u56 56),Z1507,Z1507⟩,⟨Z2432,Z7057,Z2432,Z2432⟩,⟨Z3460,Z7644,Z3460,Z3460⟩⟩,⟨⟨(R u80 Z822 80),Z5029,(R u80 Z822 80),(R u80 Z822 80)⟩,⟨(R Z1654 u128 128),(R (R Z6724 u44 44) u108 108),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u114 Z2677 114),(R (R Z7175 u21 21) u85 85),(R u114 Z2677 114),(R u114 Z2677 114)⟩,⟨Z3719,(R (R Z7778 u44 44) u108 108),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4156,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1137,(R Z5218 u56 56),Z1137,Z1137⟩,⟨(R (R (R Z2032 u36 36) u38 38) u56 56),Z6874,(R (R (R Z2032 u36 36) u38 38) u56 56),(R (R (R Z2032 u36 36) u38 38) u56 56)⟩,⟨(R u57 Z2950 57),(R (R Z7355 u44 44) u108 108),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z497,Z4428,Z497,Z497⟩,⟨(R Z1356 u89 89),(R Z5439 u56 56),(R Z1356 u89 89),(R Z1356 u89 89)⟩,⟨(R u101 Z2316 101),Z6986,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R (R Z3262 u123 123) u128 128),(R (R Z7573 u21 21) u85 85),(R (R Z3262 u123 123) u128 128),(R (R Z3262 u123 123) u128 128)⟩⟩,⟨⟨Z706,Z4700,Z706,Z706⟩,⟨Z1528,Z5700,Z1528,Z1528⟩,⟨(R u121 (R u114 Z2523 114) 121),(R (R Z7096 u21 21) u85 85),(R u121 (R u114 Z2523 114) 121),(R u121 (R u114 Z2523 114) 121)⟩,⟨Z3550,(R (R Z7669 u44 44) u108 108),Z3550,Z3550⟩⟩,⟨⟨(R u114 Z916 114),Z5074,(R u114 Z916 114),(R u114 Z916 114)⟩,⟨Z1765,Z6750,Z1765,Z1765⟩,⟨(R u37 Z2708 37),Z7212,(R u37 Z2708 37),(R u37 Z2708 37)⟩,⟨Z3792,Z7809,Z3792,Z3792⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3866,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u91 Z977 91),Z5116,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R Z1866 u108 108),Z6800,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u114 Z2797 114),Z7242,(R u114 Z2797 114),(R u114 Z2797 114)⟩⟩,⟨⟨(R (R Z269 u8 8) u38 38),Z4236,(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨Z1193,Z5296,Z1193,Z1193⟩,⟨(R u121 Z2109 121),Z6908,(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R (R (R Z3103 u108 108) u123 123) u128 128),(R (R Z7495 u21 21) u85 85),(R (R (R Z3103 u108 108) u123 123) u128 128),(R (R (R Z3103 u108 108) u123 123) u128 128)⟩⟩,⟨⟨Z579,Z4524,Z579,Z579⟩,⟨(R u27 Z1404 27),(R Z5505 u56 56),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R Z2376 u102 102),Z7013,(R Z2376 u102 102),(R Z2376 u102 102)⟩,⟨Z3339,(R (R (R (R Z7598 u21 21) u44 44) u85 85) u108 108),Z3339,Z3339⟩⟩,⟨⟨(R Z747 u16 16),(R Z4911 u36 36),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u27 Z1559 27),(R (R Z5783 u36 36) u56 56),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R u114 Z2588 114),(R (R Z7121 u44 44) u108 108),(R u114 Z2588 114),(R u114 Z2588 114)⟩,⟨Z3604,(R (R Z7716 u44 44) u108 108),Z3604,Z3604⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4088,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1009,(R Z5148 u36 36),Z1009,Z1009⟩,⟨(R u101 Z1899 101),Z6824,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2855,(R (R Z7274 u44 44) u108 108),Z2855,Z2855⟩⟩,⟨⟨(R u80 (R u72 Z387 72) 80),Z4296,(R u80 (R u72 Z387 72) 80),(R u80 (R u72 Z387 72) 80)⟩,⟨(R (R Z1227 u8 8) u56 56),(R Z5359 u56 56),(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,⟨(R Z2167 u108 108),Z6947,(R Z2167 u108 108),(R Z2167 u108 108)⟩,⟨(R u64 Z3172 64),Z7516,(R u64 Z3172 64),(R u64 Z3172 64)⟩⟩,⟨⟨Z643,(R (R Z4576 u36 36) u56 56),Z643,Z643⟩,⟨(R (R Z1494 u85 85) u89 89),(R Z5588 u36 36),(R (R Z1494 u85 85) u89 89),(R (R Z1494 u85 85) u89 89)⟩,⟨Z2414,Z7041,Z2414,Z2414⟩,⟨Z3386,(R (R Z7618 u21 21) u85 85),Z3386,Z3386⟩⟩,⟨⟨(R u80 Z809 80),(R Z4975 u56 56),(R u80 Z809 80),(R u80 Z809 80)⟩,⟨Z1606,(R Z5865 u56 56),Z1606,Z1606⟩,⟨Z2639,(R (R Z7153 u44 44) u108 108),Z2639,Z2639⟩,⟨Z3661,(R (R Z7752 u44 44) u108 108),Z3661,Z3661⟩⟩⟩,⟨⟨⟨Z88,Z4134,Z88,Z88⟩,⟨Z1107,Z5176,Z1107,Z1107⟩,⟨(R u101 Z1985 101),(R (R Z6856 u44 44) u108 108),(R u101 Z1985 101),(R u101 Z1985 101)⟩,⟨(R u57 Z2923 57),(R (R Z7324 u21 21) u85 85),(R u57 Z2923 57),(R u57 Z2923 57)⟩⟩,⟨⟨(R u65 Z447 65),Z4360,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1324,Z5400,Z1324,Z1324⟩,⟨Z2276,(R (R Z6966 u21 21) u85 85),Z2276,Z2276⟩,⟨Z3209,(R (R Z7547 u44 44) u108 108),Z3209,Z3209⟩⟩,⟨⟨Z690,(R Z4658 u56 56),Z690,Z690⟩,⟨Z1511,Z5650,Z1511,Z1511⟩,⟨Z2437,Z7066,Z2437,Z2437⟩,⟨Z3483,Z7648,Z3483,Z3483⟩⟩,⟨⟨(R u1 Z840 1),Z5049,(R u1 Z840 1),(R u1 Z840 1)⟩,⟨(R u101 (R u65 Z1698 65) 101),Z6731,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R u114 Z2684 114),Z7180,(R u114 Z2684 114),(R u114 Z2684 114)⟩,⟨Z3735,Z7783,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),Z4170,(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,⟨Z1141,(R Z5231 u56 56),Z1141,Z1141⟩,⟨(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56),(R (R Z6888 u21 21) u85 85),(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56),(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56)⟩,⟨(R u121 Z2973 121),(R (R Z7370 u44 44) u108 108),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z508,Z4444,Z508,Z508⟩,⟨(R u91 Z1379 91),Z5452,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2325,Z6993,Z2325,Z2325⟩,⟨(R u64 Z3268 64),(R (R Z7578 u21 21) u85 85),(R u64 Z3268 64),(R u64 Z3268 64)⟩⟩,⟨⟨(R u80 Z710 80),(R Z4712 u56 56),(R u80 Z710 80),(R u80 Z710 80)⟩,⟨Z1537,(R (R Z5713 u36 36) u56 56),Z1537,Z1537⟩,⟨(R u114 Z2568 114),(R (R (R (R Z7100 u21 21) u44 44) u85 85) u108 108),(R u114 Z2568 114),(R u114 Z2568 114)⟩,⟨Z3566,Z7674,Z3566,Z3566⟩⟩,⟨⟨(R u114 Z924 114),Z5081,(R u114 Z924 114),(R u114 Z924 114)⟩,⟨Z1799,(R (R Z6757 u44 44) u108 108),Z1799,Z1799⟩,⟨(R u101 Z2734 101),(R (R Z7217 u21 21) u85 85),(R u101 Z2734 101),(R u101 Z2734 101)⟩,⟨Z3810,(R (R Z7820 u44 44) u108 108),Z3810,Z3810⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3879,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z985,(R Z5123 u56 56),Z985,Z985⟩,⟨(R Z1870 u108 108),(R (R Z6808 u21 21) u85 85),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R Z2827 u56 56),(R (R Z7250 u44 44) u108 108),(R Z2827 u56 56),(R Z2827 u56 56)⟩⟩,⟨⟨(R u72 Z287 72),Z4246,(R u72 Z287 72),(R u72 Z287 72)⟩,⟨(R Z1197 u85 85),Z5315,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R Z2139 u44 44),Z6912,(R Z2139 u44 44),(R Z2139 u44 44)⟩,⟨(R u57 Z3118 57),(R (R Z7499 u21 21) u85 85),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨(R (R Z590 u16 16) u44 44),(R Z4538 u56 56),(R (R Z590 u16 16) u44 44),(R (R Z590 u16 16) u44 44)⟩,⟨(R u91 Z1424 91),Z5514,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R Z2381 u102 102),(R (R Z7018 u44 44) u108 108),(R Z2381 u102 102),(R Z2381 u102 102)⟩,⟨Z3353,(R (R Z7603 u21 21) u85 85),Z3353,Z3353⟩⟩,⟨⟨(R u80 Z753 80),Z4916,(R u80 Z753 80),(R u80 Z753 80)⟩,⟨(R u27 Z1570 27),Z5799,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R u114 Z2593 114),Z7128,(R u114 Z2593 114),(R u114 Z2593 114)⟩,⟨Z3618,Z7736,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4106 u56 56),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1019,(R Z5154 u36 36),Z1019,Z1019⟩,⟨(R (R u101 Z1904 101) u102 102),Z6835,(R (R u101 Z1904 101) u102 102),(R (R u101 Z1904 101) u102 102)⟩,⟨Z2888,Z7279,Z2888,Z2888⟩⟩,⟨⟨(R u80 (R u72 Z393 72) 80),Z4306,(R u80 (R u72 Z393 72) 80),(R u80 (R u72 Z393 72) 80)⟩,⟨(R u72 Z1235 72),Z5366,(R u72 Z1235 72),(R u72 Z1235 72)⟩,⟨(R (R Z2193 u44 44) u59 59),Z6951,(R (R Z2193 u44 44) u59 59),(R (R Z2193 u44 44) u59 59)⟩,⟨Z3183,Z7523,Z3183,Z3183⟩⟩,⟨⟨Z668,Z4596,Z668,Z668⟩,⟨(R (R Z1499 u85 85) u89 89),Z5596,(R (R Z1499 u85 85) u89 89),(R (R Z1499 u85 85) u89 89)⟩,⟨Z2420,Z7045,Z2420,Z2420⟩,⟨Z3432,(R (R Z7623 u21 21) u85 85),Z3432,Z3432⟩⟩,⟨⟨(R u80 Z813 80),Z4983,(R u80 Z813 80),(R u80 Z813 80)⟩,⟨(R u64 Z1624 64),Z6713,(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨(R Z2646 u123 123),Z7158,(R Z2646 u123 123),(R Z2646 u123 123)⟩,⟨Z3689,Z7759,Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4140,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1111,(R Z5187 u56 56),Z1111,Z1111⟩,⟨(R u101 Z1995 101),Z6861,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨(R u121 Z2932 121),Z7333,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z471,Z4380,Z471,Z471⟩,⟨(R Z1331 u25 25),(R Z5413 u56 56),(R Z1331 u25 25),(R Z1331 u25 25)⟩,⟨(R u37 Z2291 37),Z6972,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u64 Z3219 64),Z7559,(R u64 Z3219 64),(R u64 Z3219 64)⟩⟩,⟨⟨(R Z697 u16 16),Z4664,(R Z697 u16 16),(R Z697 u16 16)⟩,⟨Z1515,(R Z5670 u36 36),Z1515,Z1515⟩,⟨Z2463,Z7085,Z2463,Z2463⟩,⟨Z3495,Z7656,Z3495,Z3495⟩⟩,⟨⟨(R (R Z878 u85 85) u89 89),Z5060,(R (R Z878 u85 85) u89 89),(R (R Z878 u85 85) u89 89)⟩,⟨(R (R (R Z1733 u36 36) u38 38) u50 50),Z6737,(R (R (R Z1733 u36 36) u38 38) u50 50),(R (R (R Z1733 u36 36) u38 38) u50 50)⟩,⟨(R u114 Z2688 114),Z7186,(R u114 Z2688 114),(R u114 Z2688 114)⟩,⟨Z3750,(R (R Z7798 u44 44) u108 108),Z3750,Z3750⟩⟩⟩,⟨⟨⟨(R u72 Z173 72),Z4180,(R u72 Z173 72),(R u72 Z173 72)⟩,⟨(R Z1145 u85 85),Z5245,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨Z2054,Z6893,Z2054,Z2054⟩,⟨(R u121 (R u114 Z2977 114) 121),(R (R Z7377 u44 44) u108 108),(R u121 (R u114 Z2977 114) 121),(R u121 (R u114 Z2977 114) 121)⟩⟩,⟨⟨Z512,Z4464,Z512,Z512⟩,⟨(R u91 Z1388 91),Z5462,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2345,Z6997,Z2345,Z2345⟩,⟨(R u64 Z3276 64),(R (R Z7584 u21 21) u85 85),(R u64 Z3276 64),(R u64 Z3276 64)⟩⟩,⟨⟨Z714,(R Z4720 u56 56),Z714,Z714⟩,⟨Z1541,Z5737,Z1541,Z1541⟩,⟨(R u114 Z2574 114),(R (R Z7104 u21 21) u85 85),(R u114 Z2574 114),(R u114 Z2574 114)⟩,⟨Z3574,(R (R Z7690 u44 44) u108 108),Z3574,Z3574⟩⟩,⟨⟨(R u114 Z929 114),Z5089,(R u114 Z929 114),(R u114 Z929 114)⟩,⟨Z1813,Z6761,Z1813,Z1813⟩,⟨Z2753,(R (R Z7221 u21 21) u85 85),Z2753,Z2753⟩,⟨Z3816,(R (R Z7825 u44 44) u108 108),Z3816,Z3816⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27972 ok27972)
