import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1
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
private def s27912 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3326241) (lf 57349) (lf 57349)) (node (lf 10625756950164884652056) (lf 138552693194836) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 9445602264933595545776) (lf 7305541231908302716936) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 16040960235) (lf 122058407919676) (lf 16040960235) (lf 16040960235))) (node (node (lf 147336437276676) (lf 3211615) (lf 147336437276676) (lf 147336437276676)) (node (lf 7449485359) (lf 9371954882630858309662) (lf 7449485359) (lf 7449485359)) (node (lf 14027448463) (lf 78074720927756) (lf 14027448463) (lf 14027448463)) (lf 141303419117745)) (node (node (lf 14429642899) (lf 94568470110236) (lf 14429642899) (lf 14429642899)) (node (lf 9002857885867424759956) (lf 1112473779751305228) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14698569883) (lf 7305757407988951777294) (lf 14698569883) (lf 14698569883)) (lf 17114816699)) (node (node (lf 121506572230805) (lf 11544018974) (lf 121506572230805) (lf 121506572230805)) (node (lf 11658900736126696767516) (lf 1153019921233346586) (lf 11658900736126696767516) (lf 11658900736126696767516)) (node (lf 141302345490641) (lf 7305703371390492999706) (lf 141302345490641) (lf 141302345490641)) (lf 70926620958785))) (node (node (node (lf 872488965) (lf 3178801) (lf 872488965) (lf 872488965)) (node (lf 1008911880453079192) (lf 139654083887216) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 98531217821735768159698950) (lf 7674512142180183867400) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1135037413930598572) (lf 8781650087062056714310) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 783713206178758790) (lf 3482023) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 131403384938639) (lf 7084387489496965791790) (lf 131403384938639) (lf 131403384938639)) (node (lf 131955422773448) (lf 8117261023746805940236) (lf 131955422773448) (lf 131955422773448)) (lf 1859763)) (node (node (lf 6789122479188201341064) (lf 116559776407636) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 2023615) (lf 129754385711116) (lf 2023615) (lf 2023615)) (node (lf 121510733455517) (lf 140747018862606) (lf 121510733455517) (lf 121510733455517)) (lf 141304224719085)) (node (node (lf 8117414157133615939732) (lf 139649252048936) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 7084401006900703232156) (lf 12617441340) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 15369789603) (lf 15838953498) (lf 15369789603) (lf 15369789603)) (lf 3162371))) (node (node (node (lf 1543626759) (lf 3375425) (lf 1543626759) (lf 1543626759)) (node (lf 15503581351) (lf 9371657643955939688476) (lf 15503581351) (lf 15503581351)) (node (lf 13490512009) (lf 8117288043145546956808) (lf 13490512009) (lf 13490512009)) (node (lf 140203773452495) (lf 140752387571806) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 14161240211) (lf 3416479) (lf 14161240211) (lf 14161240211)) (node (lf 1369155863667154984) (lf 9298240000213807661152) (lf 1369155863667154984) (lf 1369155863667154984)) (node (lf 121510330785941) (lf 8781541968785162420236) (lf 121510330785941) (lf 121510330785941)) (lf 16712114357)) (node (node (lf 6862900449933387776138) (lf 1135012668542779456) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 12953526453) (lf 1071955127135223822) (lf 12953526453) (lf 12953526453)) (node (lf 105784551419033653416149022) (lf 8117288049742616723476) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 70927023726687)) (node (node (lf 52228882915343) (lf 139649654702126) (lf 52228882915343) (lf 52228882915343)) (node (lf 12953575599) (lf 129756332187728) (lf 12953575599) (lf 12953575599)) (node (lf 13208400242012121219110) (lf 8781541979780278698016) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3178765))) (node (node (node (lf 9740061028098481635332) (lf 3244369) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 19999309870) (lf 8855301932278463594524) (lf 19999309870) (lf 19999309870)) (node (lf 1925259) (lf 8191246156226359771144) (lf 1925259) (lf 1925259)) (lf 132507192107185)) (node (node (lf 117110136316053) (lf 12886040640) (lf 117110136316053) (lf 117110136316053)) (node (lf 417811) (lf 806241099449761800) (lf 417811) (lf 417811)) (node (lf 1108003719927611542) (lf 6936642382528994508814) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 13872528070710259515448)) (node (node (lf 18143888187405) (lf 11543969816) (lf 18143888187405) (lf 18143888187405)) (node (lf 138001528627387) (lf 1071955127537877012) (lf 138001528627387) (lf 138001528627387)) (node (lf 9371954918370892693662) (lf 120956211920916) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 2105473)) (node (node (lf 122608365592719) (lf 138550948364346) (lf 122608365592719) (lf 122608365592719)) (node (lf 96718788228421268019740704) (lf 17180917811) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 16175112361) (lf 8117459201921619902512) (lf 16175112361) (lf 16175112361)) (lf 3227925)))) (node (node (node (node (lf 1161964988953313284) (lf 3260709) (lf 1161964988953313284) (lf 1161964988953313284)) (node (lf 88521357631641) (lf 126458870415456) (lf 88521357631641) (lf 88521357631641)) (node (lf 9445602263833815416992) (lf 8190984947447971807240) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 16846282987) (lf 1062970470955712572) (lf 16846282987) (lf 16846282987))) (node (node (lf 774704907278172292) (lf 3514795) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 7449468967) (lf 9371954888128416448552) (lf 7449468967) (lf 7449468967)) (node (lf 16040845519) (lf 5682263784414951669772) (lf 16040845519) (lf 16040845519)) (lf 111830139851395718072385586)) (node (node (lf 1253401) (lf 954848892238331932) (lf 1253401) (lf 1253401)) (node (lf 516119) (lf 806241099718197260) (lf 516119) (lf 516119)) (node (lf 53332555817045) (lf 8117459183229922230286) (lf 53332555817045) (lf 53332555817045)) (lf 68727731888189)) (node (node (lf 88521223348365) (lf 136350046027806) (lf 88521223348365) (lf 88521223348365)) (node (lf 106115557187741) (lf 990890335050367008) (lf 106115557187741) (lf 106115557187741)) (node (lf 123709890896033) (lf 8117414153830718210074) (lf 123709890896033) (lf 123709890896033)) (lf 141304359002305))) (node (node (node (lf 106501) (lf 3506485) (lf 106501) (lf 106501)) (node (lf 6778429481) (lf 6641530511643681980440) (lf 6778429481) (lf 6778429481)) (node (lf 963883583378350214) (lf 8781316786604770230280) (lf 963883583378350214) (lf 963883583378350214)) (node (lf 69826572574827) (lf 122059750096976) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 7600842271574514024582) (lf 3252619) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 1071953480082833550) (lf 8855446063959214129210) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 6107619411) (lf 87970325725196) (lf 6107619411) (lf 6107619411)) (lf 8389599349)) (node (node (lf 828750302635278472) (lf 131952939196528) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 9076653869361316282518) (lf 806225706689396750) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 139103053717661) (lf 8781650056275731136526) (lf 139103053717661) (lf 139103053717661)) (lf 141304224522429)) (node (node (lf 1302559) (lf 12886310976) (lf 1302559) (lf 1302559)) (node (lf 9298023808193998979228) (lf 1071960077420576828) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 1876069) (lf 1062971568185655322) (lf 1876069) (lf 1876069)) (lf 3260675))) (node (node (node (lf 10134560903) (lf 3547567) (lf 10134560903) (lf 10134560903)) (node (lf 3825541129) (lf 864785696924631068) (lf 3825541129) (lf 3825541129)) (node (lf 14027399305) (lf 9445453616455050592264) (lf 14027399305) (lf 14027399305)) (node (lf 9372026984762365821102) (lf 1062971572614840412) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 29139004497941) (lf 3441023) (lf 29139004497941) (lf 29139004497941)) (node (lf 106114751766697) (lf 9372081019704308629600) (lf 106114751766697) (lf 106114751766697)) (node (lf 134705007206549) (lf 9445669791436188024844) (lf 134705007206549) (lf 134705007206549)) (lf 16443547861)) (node (node (lf 8043618172539877081226) (lf 1080987065200279648) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 12953526441) (lf 806241100255068180) (lf 12953526441) (lf 12953526441)) (node (lf 140202833862871) (lf 8117360107336654782484) (lf 140202833862871) (lf 140202833862871)) (lf 141304358985967)) (node (node (lf 88521357615247) (lf 123157382692916) (lf 88521357615247) (lf 88521357615247)) (node (lf 12819325087) (lf 16577691740) (lf 12819325087) (lf 12819325087)) (node (lf 16040911047) (lf 120957017227296) (lf 16040911047) (lf 16040911047)) (lf 3293453))) (node (node (node (lf 92919001325701) (lf 3391829) (lf 92919001325701) (lf 92919001325701)) (node (lf 130304812916909) (lf 9371909845535072895004) (lf 130304812916909) (lf 130304812916909)) (node (lf 6376005711) (lf 120955406614536) (lf 6376005711) (lf 6376005711)) (lf 141303419363537)) (node (node (lf 7822230218758660702340) (lf 15033524320) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1466515) (lf 936847137911209992) (lf 1466515) (lf 1466515)) (node (lf 6376104027) (lf 1062930885449515022) (lf 6376104027) (lf 6376104027)) (lf 17249018041)) (node (node (lf 51129505521677) (lf 105563317338136) (lf 51129505521677) (lf 51129505521677)) (node (lf 9224227824150620029082) (lf 891811142845382682) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 70925010329693) (lf 140747421515796) (lf 70925010329693) (lf 70925010329693)) (lf 70927023808625)) (node (node (lf 8191210140627843104910) (lf 117660629778496) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 141300197744817) (lf 1153042462899437660) (lf 141300197744817) (lf 141300197744817)) (node (lf 16712081577) (lf 122057602613296) (lf 16712081577) (lf 16712081577)) (lf 3424537)))) (node (node (node (node (lf 1335429) (lf 3162411) (lf 1335429) (lf 1335429)) (node (lf 123708011454623) (lf 139653010145376) (lf 123708011454623) (lf 123708011454623)) (node (lf 14228717700) (lf 7305550239107557474312) (lf 14228717700) (lf 14228717700)) (node (lf 130307900350637) (lf 122059079008326) (lf 130307900350637) (lf 130307900350637))) (node (node (lf 1171471) (lf 3424615) (lf 1171471) (lf 1171471)) (node (lf 61026049777679) (lf 837768498280611892) (lf 61026049777679) (lf 61026049777679)) (node (lf 62128917192777) (lf 81373255860236) (lf 62128917192777) (lf 62128917192777)) (lf 2007251)) (node (node (lf 10330320810210796666888) (lf 1134992877333479452) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 1515687) (lf 936847138179645452) (lf 1515687) (lf 1515687)) (node (lf 68725987057693) (lf 114358739402766) (lf 68725987057693) (lf 68725987057693)) (lf 14020102025499227619388)) (node (node (lf 121506840682637) (lf 95668786282536) (lf 121506840682637) (lf 121506840682637)) (node (lf 139100906021037) (lf 891811144321777712) (lf 139100906021037) (lf 139100906021037)) (node (lf 1013431976714698912) (lf 1062958374045925402) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 141304224555201))) (node (node (node (lf 1122437) (lf 3506487) (lf 1122437) (lf 1122437)) (node (lf 3154452519) (lf 8855148807692109463576) (lf 3154452519) (lf 3154452519)) (node (lf 1646665) (lf 84671522357256) (lf 1646665) (lf 1646665)) (node (lf 61030076833839) (lf 8191345275000580702288) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 5570207763) (lf 3449251) (lf 5570207763) (lf 5570207763)) (node (lf 1450033) (lf 9298167925027583557696) (lf 1450033) (lf 1450033)) (node (lf 14295916691) (lf 96766418878476) (lf 14295916691) (lf 14295916691)) (lf 8389566565)) (node (node (lf 32437539397651) (lf 837768496066019380) (lf 32437539397651) (lf 32437539397651)) (node (lf 3825639449) (lf 936826793187762190) (lf 3825639449) (lf 3825639449)) (node (lf 1135028616763703452) (lf 6493947549655459119124) (lf 1135028616763703452) (lf 1135028616763703452)) (lf 139104127525053)) (node (node (lf 52229017165851) (lf 102266258800686) (lf 52229017165851) (lf 52229017165851)) (node (lf 4362592287) (lf 1112510067527876678) (lf 4362592287) (lf 4362592287)) (node (lf 15906676963) (lf 96767761055776) (lf 15906676963) (lf 15906676963)) (lf 3547567))) (node (node (node (lf 11208351879) (lf 3490121) (lf 11208351879) (lf 11208351879)) (node (lf 11342766217) (lf 7084360458003596869660) (lf 11342766217) (lf 11342766217)) (node (lf 876611) (lf 8781442887394336833544) (lf 876611) (lf 876611)) (node (lf 70926084202545) (lf 1071986468585324638) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 83418980840616371656237074) (lf 10470121500) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 8855301943827497320616) (lf 98415418466312) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 52232641470535) (lf 130851279847436) (lf 52232641470535) (lf 52232641470535)) (lf 1040503)) (node (node (lf 33537319477275) (lf 1135039056821846128) (lf 33537319477275) (lf 33537319477275)) (node (lf 16711622825) (lf 1112503467102568468) (lf 16711622825) (lf 16711622825)) (node (lf 140202699612375) (lf 8117414150532183326740) (lf 140202699612375) (lf 140202699612375)) (lf 141304358756543)) (node (node (lf 122606352326807) (lf 138550545711156) (lf 122606352326807) (lf 122606352326807)) (node (lf 17114325151) (lf 1933363) (lf 17114325151) (lf 17114325151)) (node (lf 9076870067985174806694) (lf 140748226822176) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3244303))) (node (node (node (lf 900812293645844612) (lf 3490135) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 129754989985965) (lf 8855464061865049227292) (lf 129754989985965) (lf 129754989985965)) (node (lf 7449731143) (lf 140746616209416) (lf 7449731143) (lf 7449731143)) (lf 16175177937)) (node (node (lf 5838675991) (lf 16644137080) (lf 5838675991) (lf 5838675991)) (node (lf 4094074901) (lf 999897532694511624) (lf 4094074901) (lf 4094074901)) (node (lf 6376087579) (lf 1062934183984447502) (lf 6376087579) (lf 6376087579)) (lf 8523833403)) (node (node (lf 51131384569877) (lf 139648178307096) (lf 51131384569877) (lf 51131384569877)) (node (lf 35738222026805) (lf 12013748250) (lf 35738222026805) (lf 35738222026805)) (node (lf 70925010329633) (lf 9445804903823055896596) (lf 70925010329633) (lf 70925010329633)) (lf 70927023743041)) (node (node (lf 18144022470681) (lf 131954281152576) (lf 18144022470681) (lf 18144022470681)) (node (lf 106115557105825) (lf 130857722863726) (lf 106115557105825) (lf 106115557105825)) (node (lf 1080990369708572840) (lf 1062971569662050352) (lf 1080990369708572840) (lf 1080990369708572840)) (lf 3244315)))) (node (node (node (node (lf 1204363) (lf 3309867) (lf 1204363) (lf 1204363)) (node (lf 864779649745649816) (lf 138553901154406) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 56630687899719) (lf 8190993954647226564616) (lf 56630687899719) (lf 56630687899719)) (node (lf 139104127590573) (lf 8191345269503022563398) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 1216014783430647814) (lf 3309935) (lf 1216014783430647814) (lf 1216014783430647814)) (node (lf 131403519221927) (lf 1144031964640034902) (lf 131403519221927) (lf 131403519221927)) (node (lf 1513271053890756686) (lf 6493947545257412608012) (lf 1513271053890756686) (lf 1513271053890756686)) (lf 2056419)) (node (node (lf 88520954929289) (lf 1116979578335592478) (lf 88520954929289) (lf 88520954929289)) (node (lf 1466535) (lf 16577036300) (lf 1466535) (lf 1466535)) (node (lf 12839492374438441861148) (lf 120955809267726) (lf 12839492374438441861148) (lf 12839492374438441861148)) (lf 141304224768221)) (node (node (lf 121508719730837) (lf 123156577386536) (lf 121508719730837) (lf 121508719730837)) (node (lf 139101174472861) (lf 891816092325429308) (lf 139101174472861) (lf 139101174472861)) (node (lf 1153045214430625952) (lf 8191291202118238208026) (lf 1153045214430625952) (lf 1153045214430625952)) (lf 9482770506747171700928))) (node (node (node (lf 1105927) (lf 3195197) (lf 1105927) (lf 1105927)) (node (lf 15503532199) (lf 8264979098121896673304) (lf 15503532199) (lf 15503532199)) (node (lf 1646791) (lf 6493974564656153624584) (lf 1646791) (lf 1646791)) (node (lf 140203907735787) (lf 130856648556636) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 10134659219) (lf 3187075) (lf 10134659219) (lf 10134659219)) (node (lf 62126769446953) (lf 9372026958916594040896) (lf 62126769446953) (lf 62126769446953)) (node (lf 981902380739747986) (lf 103363488743436) (lf 981902380739747986) (lf 981902380739747986)) (lf 112434676557187076642734132)) (node (node (lf 10404369013426501156891) (lf 1135009370007896122) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 8120705081) (lf 9530433550) (lf 8120705081) (lf 8120705081)) (node (lf 69825498701911) (lf 8117261028144852451348) (lf 69825498701911) (lf 69825498701911)) (lf 9445872513899808129212)) (node (node (lf 52231030448159) (lf 126455514972206) (lf 52231030448159) (lf 52231030448159)) (node (lf 8523341883) (lf 1071965574978715718) (lf 8523341883) (lf 8523341883)) (node (lf 16443613413) (lf 8117414157129253093408) (lf 16443613413) (lf 16443613413)) (lf 3227913))) (node (node (node (lf 7305658333200028598407) (lf 3293515) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 12416524425) (lf 7084387479601361141788) (lf 12416524425) (lf 12416524425)) (node (lf 1925327) (lf 1062952875279745032) (lf 1925327) (lf 1925327)) (lf 13577380161132323012656)) (node (node (lf 117108525670547) (lf 1409091) (lf 117108525670547) (lf 117108525670547)) (node (lf 1080969475564863656) (lf 806222407751811080) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 122609976631495) (lf 9445723834631716569100) (lf 122609976631495) (lf 122609976631495)) (lf 2089207)) (node (node (lf 51129237069845) (lf 1144052853146370172) (lf 51129237069845) (lf 51129237069845)) (node (lf 4094124059) (lf 990873289868673044) (lf 4094124059) (lf 4094124059)) (node (lf 9371954918371161194702) (lf 8781541973183208931348) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 9445881521099734106302)) (node (node (lf 87421577519247) (lf 125356808634426) (lf 87421577519247) (lf 87421577519247)) (node (lf 70922862567457) (lf 15972810803) (lf 70922862567457) (lf 70922862567457)) (node (lf 15504023721) (lf 9445804910420125663264) (lf 15504023721) (lf 15504023721)) (lf 3358995))) (node (node (node (lf 1155211) (lf 3277149) (lf 1155211) (lf 1155211)) (node (lf 1433647) (lf 963864888861179934) (lf 1433647) (lf 1433647)) (node (lf 7449731087) (lf 8781650052977196253192) (lf 7449731087) (lf 7449731087)) (lf 132507057660081)) (node (node (lf 10671562903) (lf 711652313336627224) (lf 10671562903) (lf 10671562903)) (node (lf 103916265447573) (lf 1153019920025387016) (lf 103916265447573) (lf 103916265447573)) (node (lf 14832853147) (lf 87970459942926) (lf 14832853147) (lf 14832853147)) (lf 16980599003)) (node (node (lf 103914654638235) (lf 105563585773596) (lf 103914654638235) (lf 103914654638235)) (node (lf 68723570860085) (lf 999897533902471194) (lf 68723570860085) (lf 68723570860085)) (node (lf 70925010214945) (lf 8117288053041151606810) (lf 70925010214945) (lf 70925010214945)) (lf 70926889525313)) (node (node (lf 35736342732825) (lf 123158724870216) (lf 35736342732825) (lf 35736342732825)) (node (lf 141300197695665) (lf 140754066178176) (lf 141300197695665) (lf 141300197695665)) (node (lf 1925227) (lf 8191246184813662093372) (lf 1925227) (lf 1925227)) (lf 3440927))))) (node (node (node (node (node (lf 155653) (lf 3178789) (lf 155653) (lf 155653)) (node (lf 10625756967207516225564) (lf 123159664394326) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 9445602264933595545760) (lf 7674476113383164837896) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 15906726115) (lf 15839232060) (lf 15906726115) (lf 15906726115))) (node (node (lf 17985282052) (lf 3277151) (lf 17985282052) (lf 17985282052)) (node (lf 61026184060967) (lf 810742502201393192) (lf 61026184060967) (lf 61026184060967)) (node (lf 14966972615) (lf 8117206980551277395980) (lf 14966972615) (lf 14966972615)) (lf 1007733)) (node (node (lf 10671546503) (lf 783712106397941788) (lf 10671546503) (lf 10671546503)) (node (lf 1098979476296319124) (lf 720652909616037900) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 16846119067) (lf 103363622961166) (lf 16846119067) (lf 16846119067)) (lf 16846250171)) (node (node (lf 103914386186381) (lf 95668115193886) (lf 103914386186381) (lf 103914386186381)) (node (lf 11658900734477227950108) (lf 891811143248035872) (lf 11658900734477227950108) (lf 11658900734477227950108)) (node (lf 123710025113761) (lf 96767358402586) (lf 123710025113761) (lf 123710025113761)) (lf 70926084087873))) (node (node (node (lf 1409359877) (lf 3211569) (lf 1409359877) (lf 1409359877)) (node (lf 1008911880453062808) (lf 138555109113976) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 127008023060679) (lf 81372987424776) (lf 127008023060679) (lf 127008023060679)) (node (lf 1135039063399366828) (lf 1071986466974711878) (lf 1135039063399366828) (lf 1135039063399366828))) (node (node (lf 927828394254614662) (lf 3391859) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 131404458745999) (lf 9372026949020989390894) (lf 131404458745999) (lf 131404458745999)) (node (lf 131956429430990) (lf 8191048000041778364428) (lf 131956429430990) (lf 131956429430990)) (lf 1728691)) (node (node (lf 720660063086346376) (lf 117659288035414) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 1368215) (lf 1071955127001006092) (lf 1368215) (lf 1368215)) (node (lf 139103322218709) (lf 1062970467868704782) (lf 139103322218709) (lf 139103322218709)) (lf 141304224719037)) (node (node (lf 8117414157133615939724) (lf 11678351406) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 9298023808194401697964) (lf 16577429564) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 15504007331) (lf 130852219371546) (lf 15504007331) (lf 15504007331)) (lf 3195139))) (node (node (node (lf 2617368583) (lf 3408193) (lf 2617368583) (lf 2617368583)) (node (lf 1384489) (lf 8855193845887406506012) (lf 1384489) (lf 1384489)) (node (lf 1712329) (lf 8191075019440519381000) (lf 1712329) (lf 1712329)) (node (lf 9372026984762366017742) (lf 15973843054) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 7748434236364146507923) (lf 3441021) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 97318524526761) (lf 9372026976508780085344) (lf 97318524526761) (lf 97318524526761)) (node (lf 14295916693) (lf 114358605185036) (lf 14295916693) (lf 14295916693)) (lf 16980549861)) (node (node (lf 8043492070650799079562) (lf 1144019867797536832) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 12416622761) (lf 1153019920428040206) (lf 12416622761) (lf 12416622761)) (node (lf 105785658228184424664121374) (lf 1062937482922033172) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 69826438225983)) (node (node (lf 52228882882575) (lf 102266661453876) (lf 52228882882575) (lf 52228882882575)) (node (lf 12953575583) (lf 14764703795) (lf 12953575583) (lf 12953575583)) (node (lf 13208400242012120989734) (lf 114359947362336) (lf 13208400242012120989734) (lf 13208400242012120989734)) (lf 3195149))) (node (node (node (lf 9740205143286557491204) (lf 3260753) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 163834346553390) (lf 9298023790048298139676) (lf 163834346553390) (lf 163834346553390)) (node (lf 128657491869834) (lf 8781541966586139164680) (lf 128657491869834) (lf 128657491869834)) (lf 17248952559)) (node (node (lf 117110136348821) (lf 13422911560) (lf 117110136348821) (lf 117110136348821)) (node (lf 1482931) (lf 846775145363636232) (lf 1482931) (lf 1482931)) (node (lf 1108007568553853078) (lf 7305577264003856629774) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 1693419988264583224)) (node (node (lf 33537319477269) (lf 95667712540696) (lf 33537319477269) (lf 33537319477269)) (node (lf 138001394393243) (lf 806232304564568090) (lf 138001394393243) (lf 138001394393243)) (node (lf 9371950412022486253726) (lf 122055723565076) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 70927023841401)) (node (node (lf 7010483411371519295630) (lf 139650460008506) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 106115691421873) (lf 17181335680) (lf 106115691421873) (lf 106115691421873)) (node (lf 16711983305) (lf 8191246178216592326704) (lf 16711983305) (lf 16711983305)) (lf 3277077)))) (node (node (node (node (lf 1106053) (lf 3309861) (lf 1106053) (lf 1106053)) (node (lf 123705863954589) (lf 131956428636256) (lf 123705863954589) (lf 123705863954589)) (node (lf 581699) (lf 1062926487000285192) (lf 581699) (lf 581699)) (node (lf 1126030764565946594) (lf 1062971570467356732) (lf 1126030764565946594) (lf 1126030764565946594))) (node (node (lf 85771370446980) (lf 3391845) (lf 85771370446980) (lf 85771370446980)) (node (lf 4228243471) (lf 810743601981456430) (lf 4228243471) (lf 4228243471)) (node (lf 14966972559) (lf 5903624713299868942348) (lf 14966972559) (lf 14966972559)) (lf 2023669)) (node (node (lf 18143619768329) (lf 1008892087766876188) (lf 18143619768329) (lf 18143619768329)) (node (lf 93696104730989123072213014) (lf 792710508217499660) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 68725987057755) (lf 8191246159524894654478) (lf 68725987057755) (lf 68725987057755)) (lf 70926889558109)) (node (node (lf 103914654638229) (lf 138549069316126) (lf 103914654638229) (lf 103914654638229)) (node (lf 103916399665325) (lf 129754385874976) (lf 103916399665325) (lf 103916399665325)) (node (lf 141302345474209) (lf 108861986488346) (lf 141302345474209) (lf 141302345474209)) (lf 141304358969569))) (node (node (node (lf 172037) (lf 3359031) (lf 172037) (lf 172037)) (node (lf 160532187643908) (lf 8264843990133075312664) (lf 160532187643908) (lf 160532187643908)) (node (lf 1035941177416278150) (lf 6936669400828223897608) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 69826572574823) (lf 15839395920) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 1204243) (lf 3375481) (lf 1204243) (lf 1204243)) (node (lf 1071961176731410574) (lf 9372026955618059157562) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 5839151123) (lf 8117288045344570212364) (lf 5839151123) (lf 5839151123)) (lf 8121131109)) (node (node (lf 828750302635262088) (lf 136350985707640) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 1515577) (lf 806229005224329230) (lf 1515577) (lf 1515577)) (node (lf 1135030266232520916) (lf 1071986463216615438) (lf 1135030266232520916) (lf 1135030266232520916)) (lf 139104664527069)) (node (node (lf 18144022454295) (lf 16107536496) (lf 18144022454295) (lf 18144022454295)) (node (lf 1564735) (lf 13289021510) (lf 1564735) (lf 1564735)) (node (lf 195720855199842) (lf 8781650062872800903194) (lf 195720855199842) (lf 195720855199842)) (lf 3293443))) (node (node (node (lf 11208302727) (lf 3162439) (lf 11208302727) (lf 11208302727)) (node (lf 10920724719606218145800) (lf 1135001674567352348) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 745551) (lf 7305703361494888349704) (lf 745551) (lf 745551)) (node (lf 9372026984762097385646) (lf 9445732885811436437596) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 46732801155093) (lf 3473791) (lf 46732801155093) (lf 46732801155093)) (node (lf 132503030833321) (lf 9298276037806919712880) (lf 132503030833321) (lf 132503030833321)) (node (lf 16443416725) (lf 120955675049996) (lf 16443416725) (lf 16443416725)) (lf 16443547829)) (node (node (lf 1286173) (lf 1117015862219309152) (lf 1286173) (lf 1286173)) (node (lf 12953526425) (lf 846775146168942612) (lf 12953526425) (lf 12953526425)) (node (lf 123710025162911) (lf 1062946279015186452) (lf 123710025162911) (lf 123710025162911)) (lf 141304358985951)) (node (node (lf 105014166282395) (lf 126455917625396) (lf 105014166282395) (lf 105014166282395)) (node (lf 17114325179) (lf 14898937907) (lf 17114325179) (lf 17114325179)) (node (lf 16040911015) (lf 122056528871456) (lf 16040911015) (lf 16040911015)) (lf 3326221))) (node (node (node (lf 110512261243017) (lf 3359063) (lf 110512261243017) (lf 110512261243017)) (node (lf 130304007577741) (lf 8855446047466539712540) (lf 130304007577741) (lf 130304007577741)) (node (lf 7449747535) (lf 122054918258696) (lf 7449747535) (lf 7449747535)) (lf 141303419363505)) (node (node (lf 7822230220957683957892) (lf 15301959780) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1482805) (lf 1112503466297262088) (lf 1482805) (lf 1482805)) (node (lf 6241869907) (lf 7305604285601620901902) (lf 6241869907) (lf 6241869907)) (lf 1153058410315284664)) (node (node (lf 51131384602653) (lf 123155503644696) (lf 51131384602653) (lf 51131384602653)) (node (lf 1126003273486450842) (lf 936847139119169562) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 53332690051105) (lf 1062970468271357972) (lf 53332690051105) (lf 53332690051105)) (lf 70927023808609)) (node (node (lf 8191210140627843072142) (lf 123158187999296) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 141300197744801) (lf 129757271711838) (lf 141300197744801) (lf 141300197744801)) (node (lf 16711753897) (lf 15839133744) (lf 16711753897) (lf 16711753897)) (lf 3490073)))) (node (node (node (node (lf 1138823) (lf 3195179) (lf 1138823) (lf 1138823)) (node (lf 123705863938201) (lf 131956697071716) (lf 123705863938201) (lf 123705863938201)) (node (lf 15302459524) (lf 7674485120582419595272) (lf 15302459524) (lf 15302459524)) (node (lf 139104127639725) (lf 15839313990) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 25840603750407) (lf 3539303) (lf 25840603750407) (lf 25840603750407)) (node (lf 61027123585039) (lf 864790096044884020) (lf 61027123585039) (lf 61027123585039)) (node (lf 12396716473473078771784) (lf 8117234002149041668108) (lf 12396716473473078771784) (lf 12396716473473078771784)) (lf 2007219)) (node (node (lf 10330428900450345598996) (lf 94568604327966) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 1515671) (lf 9395658764) (lf 1515671) (lf 1515671)) (node (lf 68725718556701) (lf 8117504219226196017166) (lf 68725718556701) (lf 68725718556701)) (lf 114852675792889672658288700)) (node (node (lf 121508719763613) (lf 98967321215016) (lf 121508719763613) (lf 121508719763613)) (node (lf 106115557138605) (lf 1112497971423395888) (lf 106115557138605) (lf 106115557138605)) (node (lf 1153045214564941984) (lf 8781541976481743814682) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 141303956250849))) (node (node (node (lf 10000375941) (lf 3522871) (lf 10000375941) (lf 10000375941)) (node (lf 6912548903) (lf 9371657641756916432920) (lf 6912548903) (lf 6912548903)) (node (lf 44535120453641) (lf 8191047997842755108872) (lf 44535120453641) (lf 44535120453641)) (node (lf 69826438291503) (lf 1062970472297889872) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 1812127763) (lf 3473785) (lf 1812127763) (lf 1812127763)) (node (lf 35737416622121) (lf 9371954901322555981888) (lf 35737416622121) (lf 35737416622121)) (node (lf 14698602707) (lf 8117360102938608271372) (lf 14698602707) (lf 14698602707)) (lf 8389566549)) (node (node (lf 32437673615379) (lf 1008908580441292858) (lf 32437673615379) (lf 32437673615379)) (node (lf 8120639541) (lf 936826795805245454) (lf 8120639541) (lf 8120639541)) (node (lf 1135030266232471708) (lf 6936669407425293664276) (lf 1135030266232471708) (lf 1135030266232471708)) (lf 9445872513900345131228)) (node (node (lf 18144022421519) (lf 105564793733166) (lf 18144022421519) (lf 18144022421519)) (node (lf 8523358271) (lf 999907980940656710) (lf 8523358271) (lf 8523358271)) (node (lf 16443613413) (lf 1062946279820492832) (lf 16443613413) (lf 16443613413)) (lf 3383707))) (node (node (node (lf 13355835527) (lf 3162443) (lf 13355835527) (lf 13355835527)) (node (lf 101716705222793) (lf 8264952078723155656732) (lf 101716705222793) (lf 101716705222793)) (node (lf 876635) (lf 7305757404690416893960) (lf 876635) (lf 876635)) (node (lf 62129856716849) (lf 1153051261878141022) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 83418980840616371454885892) (lf 10604339230) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 1080961229026328744) (lf 98416223772692) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 52232641372183) (lf 140746884644876) (lf 52232641372183) (lf 52232641372183)) (lf 974951)) (node (node (lf 51129505521691) (lf 1144046256076603504) (lf 51129505521691) (lf 51129505521691)) (node (lf 16711622809) (lf 12013699092) (lf 16711622809) (lf 16711622809)) (node (lf 122610245099679) (lf 108861583835156) (lf 122610245099679) (lf 122610245099679)) (lf 140204578824415)) (node (node (lf 105014166282383) (lf 139650057355316) (lf 105014166282383) (lf 105014166282383)) (node (lf 1581121) (lf 1933491) (lf 1581121) (lf 1581121)) (node (lf 16175128805) (lf 1062970469076664352) (lf 16175128805) (lf 16175128805)) (lf 3260687))) (node (node (node (lf 7379454317793297612932) (lf 3539287) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 129754184654988) (lf 9372026939125384740892) (lf 129754184654988) (lf 129754184654988)) (node (lf 5302181903) (lf 8191345235418162102280) (lf 5302181903) (lf 5302181903)) (lf 16175177905)) (node (node (lf 5838659603) (lf 16912572540) (lf 5838659603) (lf 5838659603)) (node (lf 7852236853) (lf 129754385678344) (lf 7852236853) (lf 7852236853)) (node (lf 14967087323) (lf 6936696425724523053070) (lf 14967087323) (lf 14967087323)) (lf 8255266875)) (node (node (lf 51131384569869) (lf 11544002588) (lf 51131384569869) (lf 51131384569869)) (node (lf 35738222026781) (lf 10335739930) (lf 35738222026781) (lf 35738222026781)) (node (lf 70925010313297) (lf 6936696432321592819738) (lf 70925010313297) (lf 70925010313297)) (lf 70926889590897)) (node (node (lf 35736342749209) (lf 136352327729216) (lf 35736342749209) (lf 35736342749209)) (node (lf 141300197728433) (lf 135805659873390) (lf 141300197728433) (lf 141300197728433)) (node (lf 1117019166727536808) (lf 1071986465498316848) (lf 1117019166727536808) (lf 1117019166727536808)) (lf 3277083)))) (node (node (node (node (lf 1335435) (lf 3326251) (lf 1335435) (lf 1335435)) (node (lf 1008894837821505688) (lf 139653412798566) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 98531217821735768226848834) (lf 8781289765007005958152) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 1135039063399416036) (lf 1062970471626801222) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 1216014783430770703) (lf 3375473) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 105015240155279) (lf 1135030262943416416) (lf 105015240155279) (lf 105015240155279)) (node (lf 1513271053890756680) (lf 6936669403027247153164) (lf 1513271053890756680) (lf 1513271053890756680)) (lf 2056403)) (node (node (lf 88520954912905) (lf 1134993976845107230) (lf 88520954912905) (lf 88520954912905)) (node (lf 1466519) (lf 990890333708189708) (lf 1466519) (lf 1466519)) (node (lf 12839492372788973043740) (lf 122055320911886) (lf 12839492372788973043740) (lf 12839492372788973043740)) (lf 141304224768189)) (node (node (lf 121508719730829) (lf 131952670539816) (lf 121508719730829) (lf 121508719730829)) (node (lf 103915996946589) (lf 1112497972228702268) (lf 103915996946589) (lf 103915996946589)) (node (lf 6913040483) (lf 1062963871604146202) (lf 6913040483) (lf 6913040483)) (lf 9482770506746634698944))) (node (node (node (lf 1006706695) (lf 3277117) (lf 1006706695) (lf 1006706695)) (node (lf 11745419427) (lf 8265006119719660945432) (lf 11745419427) (lf 11745419427)) (node (lf 13490512009) (lf 6936696422425988169736) (lf 13490512009) (lf 13490512009)) (node (lf 140203907735759) (lf 140752253354076) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 10403094675) (lf 3219847) (lf 10403094675) (lf 10403094675)) (node (lf 1369129474381430824) (lf 9298276011418640646208) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 1744981) (lf 8117414146134136815628) (lf 1744981) (lf 1744981)) (lf 16980582645)) (node (node (lf 10404369013426366930962) (lf 1008911878976176192) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 3825541145) (lf 990890333842407438) (lf 3825541145) (lf 3825541145)) (node (lf 53332690001951) (lf 6936696429023057936404) (lf 53332690001951) (lf 53332690001951)) (lf 9335178535360133824700)) (node (node (lf 17044242358287) (lf 131953073193006) (lf 17044242358287) (lf 17044242358287)) (node (lf 4228243487) (lf 1153030368271532102) (lf 4228243487) (lf 4228243487)) (node (lf 1892455) (lf 1062952876890357792) (lf 1892455) (lf 1892455)) (lf 3260681))) (node (node (node (lf 1122313) (lf 3342667) (lf 1122313) (lf 1122313)) (node (lf 828759099802173576) (lf 8264979100320919928860) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 1695883) (lf 8781496930589865377800) (lf 1695883) (lf 1695883)) (lf 16175194349)) (node (node (lf 117110136283283) (lf 11678081070) (lf 117110136283283) (lf 117110136283283)) (node (lf 1466419) (lf 1112467182413004808) (lf 1466419) (lf 1466419)) (node (lf 122609976533143) (lf 1062971567246131212) (lf 122609976533143) (lf 122609976533143)) (lf 2023655)) (node (node (lf 33537051025421) (lf 85772107743256) (lf 33537051025421) (lf 33537051025421)) (node (lf 4228341787) (lf 999897533499818004) (lf 4228341787) (lf 4228341787)) (node (lf 8265145767599913156766) (lf 114359142055956) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 9445881521099733975230)) (node (node (lf 105014032031887) (lf 126456320278586) (lf 105014032031887) (lf 105014032031887)) (node (lf 70922862469153) (lf 15973376110) (lf 70922862469153) (lf 70922862469153)) (node (lf 16175128745) (lf 7305757426680649449520) (lf 16175128745) (lf 16175128745)) (lf 3391763))) (node (node (node (lf 1171595) (lf 3293533) (lf 1171595) (lf 1171595)) (node (lf 3288719399) (lf 1008900885134966814) (lf 3288719399) (lf 3288719399)) (node (lf 14027448519) (lf 1071986462813962248) (lf 14027448519) (lf 14027448519)) (lf 17248952529)) (node (node (lf 10268893319) (lf 94568201674776) (lf 10268893319) (lf 10268893319)) (node (lf 134702859460757) (lf 806222408020246540) (lf 134702859460757) (lf 134702859460757)) (node (lf 14967070931) (lf 8117288046444081840142) (lf 14967070931) (lf 14967070931)) (lf 16980598971)) (node (node (lf 121506840682651) (lf 123155772080156) (lf 121506840682651) (lf 121506840682651)) (node (lf 35738221977629) (lf 129754385825818) (lf 35738221977629) (lf 35738221977629)) (node (lf 123710025212113) (lf 8191075029336124031002) (lf 123710025212113) (lf 123710025212113)) (lf 70926889394241)) (node (node (lf 53330676293661) (lf 131954818023496) (lf 53330676293661) (lf 53330676293661)) (node (lf 141300197695649) (lf 1153052358504087662) (lf 141300197695649) (lf 141300197695649)) (node (lf 909419) (lf 8781541995173441486908) (lf 909419) (lf 909419)) (lf 3178785))))) (node (node (node (node (node (lf 155655) (lf 3195173) (lf 155655) (lf 155655)) (node (lf 10625756967207516225560) (lf 138552827412566) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 9445602264933595480224) (lf 76974940848136) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 16846266603) (lf 130854501072956) (lf 16846266603) (lf 16846266603))) (node (node (lf 17985404941) (lf 3318163) (lf 17985404941) (lf 17985404941)) (node (lf 61026184060943) (lf 8265006128515753967656) (lf 61026184060943) (lf 61026184060943)) (node (lf 16040714439) (lf 1062927586780364812) (lf 16040714439) (lf 16040714439)) (lf 958563)) (node (node (lf 14429708439) (lf 837755301926486044) (lf 14429708439) (lf 14429708439)) (node (lf 1098981675319574676) (lf 720652914179440652) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 9224371956933029675162) (lf 8117414147233648443406) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 16846119099)) (node (node (lf 121506572230797) (lf 105563719991326) (lf 121506572230797) (lf 121506572230797)) (node (lf 11658900736126696718364) (lf 10737836064) (lf 11658900736126696718364) (lf 11658900736126696718364)) (node (lf 141302345490593) (lf 1062946279417839642) (lf 141302345490593) (lf 141302345490593)) (lf 141304359002361))) (node (node (node (lf 73733) (lf 3309873) (lf 73733) (lf 73733)) (node (lf 15235080355) (lf 139654620758136) (lf 15235080355) (lf 15235080355)) (node (lf 127008023044231) (lf 8117233999950018412552) (lf 127008023044231) (lf 127008023044231)) (node (lf 1957999) (lf 1153051260267528262) (lf 1957999) (lf 1957999))) (node (node (lf 927837190347636870) (lf 3506547) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 855780697969049742) (lf 8855446060660679245876) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 131956429430984) (lf 6936696424625011425292) (lf 131956429430984) (lf 131956429430984)) (lf 9224480056518695862450)) (node (node (lf 828750302635278484) (lf 123156846174304) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 2023591) (lf 1153019920293822476) (lf 2023591) (lf 2023591)) (node (lf 123709890928797) (lf 8781641049076476379150) (lf 123709890928797) (lf 123709890928797)) (lf 141304224653533)) (node (node (lf 8117414155484147122316) (lf 12081004596) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 9298023808194401697948) (lf 990895284127760444) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 15772442787) (lf 140747824168986) (lf 15772442787) (lf 15772442787)) (lf 3227907))) (node (node (node (lf 4764852231) (lf 3440961) (lf 4764852231) (lf 4764852231)) (node (lf 2751782921) (lf 810742501396086812) (lf 2751782921) (lf 2751782921)) (node (lf 14027399305) (lf 1062937482116726792) (lf 14027399305) (lf 14027399305)) (node (lf 9372026984762366017710) (lf 17181802624) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 1220629) (lf 3359103) (lf 1220629) (lf 1220629)) (node (lf 106114751783085) (lf 9298276029010826690656) (lf 106114751783085) (lf 106114751783085)) (node (lf 16443482325) (lf 8117504218126684389388) (lf 16443482325) (lf 16443482325)) (lf 16980549845)) (node (node (lf 8043618172539944263818) (lf 1008922874092453972) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 12416622745) (lf 806229005626982420) (lf 12416622745) (lf 12416622745)) (node (lf 140202833862875) (lf 7674638249566820237332) (lf 140202833862875) (lf 140202833862875)) (lf 115457138711704186634747966)) (node (node (lf 86441664369572614550798358) (lf 105565196386356) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 17114341567) (lf 14765416540) (lf 17114341567) (lf 17114341567)) (node (lf 16040911075) (lf 8117504229121800667168) (lf 16040911075) (lf 16040911075)) (lf 3244301))) (node (node (node (lf 9740205152082650513412) (lf 3293521) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 19999309882) (lf 8265105201110486532124) (lf 19999309882) (lf 19999309882)) (node (lf 1695823) (lf 114358336749576) (lf 1695823) (lf 1695823)) (lf 16175194321)) (node (node (lf 6641530511650192507012) (lf 14228217940) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1532083) (lf 891811141637423112) (lf 1532083) (lf 1532083)) (node (lf 9076798001593970114710) (lf 7674512145478718750734) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 1693423836756623416)) (node (node (lf 51129505521685) (lf 98966247473176) (lf 51129505521685) (lf 51129505521685)) (node (lf 855787295844221082) (lf 806241100657721370) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 1843297) (lf 15838904340) (lf 1843297) (lf 1843297)) (lf 70927023841393)) (node (node (lf 8191075032088930599054) (lf 109964048269376) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 106115691421857) (lf 999920075568562268) (lf 106115691421857) (lf 106115691421857)) (node (lf 16711983273) (lf 114361021104176) (lf 16711983273) (lf 16711983273)) (lf 3293461)))) (node (node (node (node (lf 1138821) (lf 3375401) (lf 1138821) (lf 1138821)) (node (lf 106113677910169) (lf 136354475212896) (lf 106113677910169) (lf 106113677910169)) (node (lf 15369674953) (lf 8781280757807751200776) (lf 15369674953) (lf 15369674953)) (node (lf 132507057873069) (lf 114362497499206) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 94567463469188) (lf 3424613) (lf 94567463469188) (lf 94567463469188)) (node (lf 7449600047) (lf 963865989312331822) (lf 7449600047) (lf 7449600047)) (node (lf 16040714383) (lf 6936642381429482881036) (lf 16040714383) (lf 16040714383)) (lf 2056437)) (node (node (lf 18143619751945) (lf 1080949681804935196) (lf 18143619751945) (lf 18143619751945)) (node (lf 1515699) (lf 846775145632071692) (lf 1515699) (lf 1515699)) (node (lf 68725987057749) (lf 1062958373240619022) (lf 68725987057749) (lf 68725987057749)) (lf 70926889361469)) (node (node (lf 121506840682645) (lf 139648580960286) (lf 121506840682645) (lf 121506840682645)) (node (lf 139100906021045) (lf 1112519960582537248) (lf 139100906021045) (lf 139100906021045)) (node (lf 141302345375905) (lf 8117459189826991996954) (lf 141302345375905) (lf 141302345375905)) (lf 141304224751841))) (node (node (node (lf 9463472261) (lf 3408183) (lf 9463472261) (lf 9463472261)) (node (lf 160535408869380) (lf 6862900447727854010392) (lf 160535408869380) (lf 160535408869380)) (node (lf 1035945575462789254) (lf 7305604282303086018568) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 62129856897071) (lf 130855843250256) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 1543675923) (lf 3408249) (lf 1543675923) (lf 1543675923)) (node (lf 8781505959783715618958) (lf 8855446067257749012544) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14430150867) (lf 8191075021639542636556) (lf 14430150867) (lf 14430150867)) (lf 8121131093)) (node (node (lf 1269787) (lf 138550008963196) (lf 1269787) (lf 1269787)) (node (lf 4362543157) (lf 846775145766289422) (lf 4362543157) (lf 4362543157)) (node (lf 1008927827197329564) (lf 1153051256509431822) (lf 1008927827197329564) (lf 1008927827197329564)) (lf 139104664527037)) (node (node (lf 18144022454287) (lf 17047060606) (lf 18144022454287) (lf 18144022454287)) (node (lf 4362592315) (lf 13288529990) (lf 4362592315) (lf 4362592315)) (node (lf 15906676963) (lf 1071986464021921818) (lf 15906676963) (lf 15906676963)) (lf 3318163))) (node (node (node (lf 13355786375) (lf 3211591) (lf 13355786375) (lf 13355786375)) (node (lf 97318121824393) (lf 6641611578635998052380) (lf 97318121824393) (lf 97318121824393)) (node (lf 876623) (lf 96766150443016) (lf 876623) (lf 876623)) (node (lf 1974385) (lf 1071986468451106908) (lf 1974385) (lf 1974385))) (node (node (lf 83417800140907063963435012) (lf 1138755) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 132504104607917) (lf 9372063014101892137072) (lf 132504104607917) (lf 132504104607917)) (node (lf 1098999269653364884) (lf 122055186694156) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 16443416757)) (node (node (lf 18143888236565) (lf 1135030260728823904) (lf 18143888236565) (lf 18143888236565)) (node (lf 16711688377) (lf 891811142442729492) (lf 16711688377) (lf 16711688377)) (node (lf 140202833862863) (lf 7305757411287486660628) (lf 140202833862863) (lf 140202833862863)) (lf 141304358887647)) (node (node (lf 122606352326811) (lf 131953475846196) (lf 122606352326811) (lf 122606352326811)) (node (lf 12819226783) (lf 14899634270) (lf 12819226783) (lf 12819226783)) (node (lf 15503777959) (lf 15839002656) (lf 15503777959) (lf 15503777959)) (lf 3162383))) (node (node (node (lf 756688309476966532) (lf 3408215) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 130304812884109) (lf 9150593952646429409308) (lf 130304812884109) (lf 130304812884109)) (node (lf 5436465167) (lf 15838806024) (lf 5436465167) (lf 5436465167)) (lf 132507191877809)) (node (node (lf 1237015) (lf 15436177510) (lf 1237015) (lf 1237015)) (node (lf 4094107701) (lf 12013600776) (lf 4094107701) (lf 4094107701)) (node (lf 8255152219) (lf 7674539167076483022862) (lf 8255152219) (lf 8255152219)) (lf 2056315)) (node (node (lf 33537050976269) (lf 131951596797976) (lf 33537050976269) (lf 33537050976269)) (node (lf 1126004372998078618) (lf 1112503467505221658) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 70925010329681) (lf 8781641052375011262484) (lf 70925010329681) (lf 70925010329681)) (lf 70927023808577)) (node (node (lf 8191210140077751713934) (lf 125357211287616) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 106115557171377) (lf 1071978769118249054) (lf 106115557171377) (lf 106115557171377)) (node (lf 1117024664420122824) (lf 130853695766576) (lf 1117024664420122824) (lf 1117024664420122824)) (lf 3162395)))) (node (node (node (node (lf 1204359) (lf 3244331) (lf 1204359) (lf 1204359)) (node (lf 123708011454621) (lf 136354743648356) (lf 123708011454621) (lf 123708011454621)) (node (lf 15302557828) (lf 78074452492296) (lf 15302557828) (lf 15302557828)) (node (lf 132507057823917) (lf 130855172161606) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 1215997190170861574) (lf 3211631) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 91277957943850287122137102) (lf 864793394579767354) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1513262256791076936) (lf 8781316788803793485836) (lf 1513262256791076936) (lf 1513262256791076936)) (lf 2023651)) (node (node (lf 10330428900450345582600) (lf 837756401438113822) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 2023609) (lf 12013633548) (lf 2023609) (lf 2023609)) (node (lf 12839492374438441861204) (lf 8191291195521168441358) (lf 12839492374438441861204) (lf 12839492374438441861204)) (lf 14020088513050675216444)) (node (node (lf 103914386137229) (lf 102265856147496) (lf 103914386137229) (lf 103914386137229)) (node (lf 106115557138589) (lf 12013928496) (lf 106115557138589) (lf 106115557138589)) (node (lf 9445746397716005126304) (lf 114359544709146) (lf 9445746397716005126304) (lf 9445746397716005126304)) (lf 141303956119745))) (node (node (node (lf 1155205) (lf 3391803) (lf 1155205) (lf 1155205)) (node (lf 6912598055) (lf 1008900884732313624) (lf 6912598055) (lf 6912598055)) (node (lf 180325276262470) (lf 1062934183581794312) (lf 180325276262470) (lf 180325276262470)) (node (lf 110620845065368920025317422) (lf 122060555403356) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 5570256915) (lf 3506553) (lf 5570256915) (lf 5570256915)) (node (lf 62125695688745) (lf 9150666030031676768320) (lf 62125695688745) (lf 62125695688745)) (node (lf 14430134419) (lf 8191147079233580695564) (lf 14430134419) (lf 14430134419)) (lf 8389566517)) (node (node (lf 10404224882845128286226) (lf 1080966174479351866) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 4362543145) (lf 9529876494) (lf 4362543145) (lf 4362543145)) (node (lf 1826911) (lf 7305604288900155785236) (lf 1826911) (lf 1826911)) (lf 9445872513900345131196)) (node (node (lf 34636831121423) (lf 123156980039726) (lf 34636831121423) (lf 34636831121423)) (node (lf 4228341807) (lf 129755661099078) (lf 4228341807) (lf 4228341807)) (node (lf 1941733) (lf 7305757417884556427296) (lf 1941733) (lf 1941733)) (lf 3178761))) (node (node (node (lf 13355901063) (lf 3195211) (lf 13355901063) (lf 13355901063)) (node (lf 12416589993) (lf 8855247889082935050268) (lf 12416589993) (lf 12416589993)) (node (lf 1486246157188972610) (lf 103363220307976) (lf 1486246157188972610) (lf 1486246157188972610)) (node (lf 70926083956785) (lf 9445804944504986124382) (lf 70926083956785) (lf 70926083956785))) (node (node (lf 83418980840616371656237060) (lf 11275427880) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 1080969475564880044) (lf 806221308240166920) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 12618104422856248672278) (lf 1062970467734487052) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 974935)) (node (node (lf 15944730714125) (lf 1135043454868357240) (lf 15944730714125) (lf 15944730714125)) (node (lf 1531963) (lf 990873288056397844) (lf 1531963) (lf 1531963)) (node (lf 140202699612319) (lf 8191246162823429537812) (lf 140202699612319) (lf 140202699612319)) (lf 140203773386943)) (node (node (lf 122606352326799) (lf 105565599039546) (lf 122606352326799) (lf 122606352326799)) (node (lf 35738221944865) (lf 1933431) (lf 35738221944865) (lf 35738221944865)) (node (lf 16711999717) (lf 1062971568588308512) (lf 16711999717) (lf 16711999717)) (lf 3293455))) (node (node (node (lf 900812294652502150) (lf 3178845) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 129754989961356) (lf 9372062967922403770396) (lf 129754989961356) (lf 129754989961356)) (node (lf 7449862223) (lf 1062970467466051592) (lf 7449862223) (lf 7449862223)) (lf 141303419347153)) (node (node (lf 5838725143) (lf 17046790270) (lf 5838725143) (lf 5838725143)) (node (lf 7852171285) (lf 1071955126732570632) (lf 7852171285) (lf 7852171285)) (node (lf 14832853203) (lf 7305631307199385174030) (lf 14832853203) (lf 14832853203)) (lf 17114833147)) (node (node (lf 88521223397525) (lf 98966515908636) (lf 88521223397525) (lf 88521223397525)) (node (lf 68723839311931) (lf 16577151002) (lf 68723839311931) (lf 68723839311931)) (node (lf 53332555735073) (lf 7674566195271317061658) (lf 53332555735073) (lf 53332555735073)) (lf 70926889590881)) (node (node (lf 53328528793625) (lf 138551351017536) (lf 53328528793625) (lf 53328528793625)) (node (lf 141300197728417) (lf 140753327513728) (lf 141300197728417) (lf 141300197728417)) (node (lf 1117024664419893416) (lf 108864268189756) (lf 1117024664419893416) (lf 1117024664419893416)) (lf 3293467)))) (node (node (node (node (lf 729663413244969092) (lf 3440943) (lf 729663413244969092) (lf 729663413244969092)) (node (lf 8265006124671624773784) (lf 136355548954736) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 98530627489893313900199942) (lf 5903624711100845686792) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1080994218402152620) (lf 8781641079862801956934) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 9961593105864873598982) (lf 3441009) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 131404458762415) (lf 1144037462198173792) (lf 131404458762415) (lf 131404458762415)) (node (lf 1080987069898670280) (lf 7674539165976971395084) (lf 1080987069898670280) (lf 1080987069898670280)) (lf 2056371)) (node (node (lf 101715631349909) (lf 102266125246522) (lf 101715631349909) (lf 101715631349909)) (node (lf 1564839) (lf 999897532962947084) (lf 1564839) (lf 1564839)) (node (lf 12839492374438441811996) (lf 15838855182) (lf 12839492374438441811996) (lf 12839492374438441811996)) (lf 139105067180253)) (node (node (lf 6936696433977169445004) (lf 136350717116456) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 139100905971885) (lf 12616958003) (lf 139100905971885) (lf 139100905971885)) (node (lf 7181492323) (lf 120956614574106) (lf 7181492323) (lf 7181492323)) (lf 9482770504547611443392))) (node (node (node (lf 1543577607) (lf 3309885) (lf 1543577607) (lf 1543577607)) (node (lf 15503515811) (lf 7895918118056491204636) (lf 15503515811) (lf 15503515811)) (node (lf 14027399367) (lf 7305631303900850290696) (lf 14027399367) (lf 14027399367)) (node (lf 140203907735727) (lf 15839510622) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 14161191059) (lf 3375485) (lf 14161191059) (lf 14161191059)) (node (lf 1369155862660497448) (lf 9372062987713613070400) (lf 1369155862660497448) (lf 1369155862660497448)) (node (lf 12544308438262509879316) (lf 108861046964236) (lf 12544308438262509879316) (lf 12544308438262509879316)) (lf 16712114405)) (node (node (lf 87421711769747) (lf 1080969473014235200) (lf 87421711769747) (lf 87421711769747)) (node (lf 8120639529) (lf 999897533097164814) (lf 8120639529) (lf 8120639529)) (node (lf 69825498701855) (lf 7674566191972782178324) (lf 69825498701855) (lf 69825498701855)) (lf 9445872510601273245884)) (node (node (lf 52228882915351) (lf 136351119769646) (lf 52228882915351) (lf 52228882915351)) (node (lf 8523341871) (lf 13960110160) (lf 8523341871) (lf 8523341871)) (node (lf 61029808365639) (lf 108862389141536) (lf 61029808365639) (lf 61029808365639)) (lf 3293449))) (node (node (node (lf 22541666164743) (lf 3178833) (lf 22541666164743) (lf 22541666164743)) (node (lf 7181131823) (lf 9297996768450533867548) (lf 7181131823) (lf 7181131823)) (node (lf 1925339) (lf 108860778528776) (lf 1925339) (lf 1925339)) (lf 141303419363565)) (node (node (lf 99516339658901) (lf 12080734260) (lf 99516339658901) (lf 99516339658901)) (node (lf 434227) (lf 806225706286743560) (lf 434227) (lf 434227)) (node (lf 1108007568553951430) (lf 9445732841830971326476) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 2023639)) (node (node (lf 51129237069837) (lf 86871619387416) (lf 51129237069837) (lf 51129237069837)) (node (lf 94905178124558541550665754) (lf 129754385776660) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 9371954918371161194654) (lf 8117504222524730900500) (lf 9371954918371161194654) (lf 9371954918371161194654)) (lf 9445881518900173848766)) (node (node (lf 122606218076303) (lf 131953878499386) (lf 122606218076303) (lf 122606218076303)) (node (lf 96718788228421268288241712) (lf 15972884590) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 16711999657) (lf 103365904662576) (lf 16711999657) (lf 16711999657)) (lf 3178773))) (node (node (node (lf 1269899) (lf 3342685) (lf 1269899) (lf 1269899)) (node (lf 4228259887) (lf 1144008873956327454) (lf 4228259887) (lf 4228259887)) (node (lf 14966989007) (lf 1153051256106778632) (lf 14966989007) (lf 14966989007)) (lf 17248952497)) (node (node (lf 14429659287) (lf 783709902542848024) (lf 14429659287) (lf 14429659287)) (node (lf 846777897163571348) (lf 806225706555179020) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 16846151899) (lf 7305703364793423233038) (lf 16846151899) (lf 16846151899)) (lf 17114816747)) (node (node (lf 86322065875085) (lf 131951865233436) (lf 86322065875085) (lf 86322065875085)) (node (lf 68723839311925) (lf 1071955127940530202) (lf 68723839311925) (lf 68723839311925)) (node (lf 141302345490653) (lf 1062937483324686362) (lf 141302345490653) (lf 141302345490653)) (lf 70926621089889)) (node (node (lf 53330676293657) (lf 138551887888456) (lf 53330676293657) (lf 53330676293657)) (node (lf 141300197630113) (lf 5460866824533992112136) (lf 141300197630113) (lf 141300197630113)) (node (lf 876643) (lf 114361826410556) (lf 876643) (lf 876643)) (lf 3211553))))) (node (node (node (node (node (lf 548883) (lf 3227941) (lf 548883) (lf 548883)) (node (lf 10625756967207516209176) (lf 125359358771296) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 9445602264933327044768) (lf 8117197971152999383048) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 16040943843) (lf 140750105870396) (lf 16040943843) (lf 16040943843))) (node (node (lf 147336437276676) (lf 3342687) (lf 147336437276676) (lf 147336437276676)) (node (lf 3154436111) (lf 8855446054063609479208) (lf 3154436111) (lf 3154436111)) (node (lf 13893165199) (lf 8781289767206029213708) (lf 13893165199) (lf 13893165199)) (lf 811091)) (node (node (lf 14429642887) (lf 864776899690758172) (lf 14429642887) (lf 14429642887)) (node (lf 466967) (lf 792710503654096908) (lf 466967) (lf 466967)) (node (lf 1810525) (lf 108861181181966) (lf 1810525) (lf 1810525)) (lf 2072701)) (node (node (lf 121508719730843) (lf 131951999451166) (lf 121508719730843) (lf 121508719730843)) (node (lf 106115557187765) (lf 12013797408) (lf 106115557187765) (lf 106115557187765)) (node (lf 141302345474257) (lf 103364428267546) (lf 141302345474257) (lf 141302345474257)) (lf 141304359002337))) (node (node (node (lf 1409392645) (lf 3391797) (lf 1409392645) (lf 1409392645)) (node (lf 124256760676515) (lf 139654889193596) (lf 124256760676515) (lf 124256760676515)) (node (lf 1035945575865450695) (lf 8191020976244990836744) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 62129856929895) (lf 120960238452816) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 927837191354310794) (lf 3342709) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 1071961176731410598) (lf 9372026952319524274228) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 5839167571) (lf 7674566187574735667212) (lf 5839167571) (lf 5839167571)) (lf 2007157)) (node (node (lf 828746454143238280) (lf 123156845822019) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 2023575) (lf 1153057303689166860) (lf 2023575) (lf 2023575)) (node (lf 139103322218653) (lf 1062971567380348942) (lf 139103322218653) (lf 139103322218653)) (lf 141304224653501)) (node (node (lf 8117414157133615890572) (lf 12483657786) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 9298010295745849426076) (lf 999902483382517820) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 1053968771944571042) (lf 1062970468674011162) (lf 1053968771944571042) (lf 1053968771944571042)) (lf 3252619))) (node (node (node (lf 9597689991) (lf 3522881) (lf 9597689991) (lf 9597689991)) (node (lf 3288670217) (lf 837764099160358940) (lf 3288670217) (lf 3288670217)) (node (lf 1646729) (lf 8781370829800298774536) (lf 1646729) (lf 1646729)) (node (lf 8855513644349823500462) (lf 140753461313646) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 29138736029715) (lf 3383707) (lf 29138736029715) (lf 29138736029715)) (node (lf 132503030849709) (lf 9372063005305799114848) (lf 132503030849709) (lf 132503030849709)) (node (lf 14832803989) (lf 8191291194421656813580) (lf 14832803989) (lf 14832803989)) (lf 16980549813)) (node (node (lf 8043618171440365453450) (lf 1135023663659057236) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 16711622837) (lf 792714901700608020) (lf 16711622837) (lf 16711622837)) (node (lf 123710025195679) (lf 96766955749396) (lf 123710025195679) (lf 123710025195679)) (lf 115457138711704186634616894)) (node (node (lf 86441664369572614550765582) (lf 109963242962996) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 12819325103) (lf 14764925020) (lf 12819325103) (lf 12819325103)) (node (lf 15504007367) (lf 8191291205416773091360) (lf 15504007367) (lf 15504007367)) (lf 3260685))) (node (node (node (lf 92919001325703) (lf 3342673) (lf 92919001325703) (lf 92919001325703)) (node (lf 103915728511117) (lf 8855401011470265925660) (lf 103915728511117) (lf 103915728511117)) (node (lf 5436465223) (lf 8191291192222633558024) (lf 5436465223) (lf 5436465223)) (lf 16175194289)) (node (node (lf 7822122132367603810436) (lf 14362435670) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1466531) (lf 1112497968739041288) (lf 1466531) (lf 1466531)) (node (lf 1794139) (lf 81373390077966) (lf 1794139) (lf 1794139)) (lf 17249018101)) (node (node (lf 33537319477261) (lf 102264782405656) (lf 33537319477261) (lf 33537319477261)) (node (lf 1126004373065261234) (lf 846775146571595802) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 53332690051153) (lf 130851816718356) (lf 53332690051153) (lf 53332690051153)) (lf 70927023841345)) (node (node (lf 8191210140627843104918) (lf 116561118134336) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 106115691323553) (lf 1071977669606621276) (lf 106115691323553) (lf 106115691323553)) (node (lf 15369576617) (lf 120958090969136) (lf 15369576617) (lf 15369576617)) (lf 3375385)))) (node (node (node (node (lf 1204357) (lf 3457321) (lf 1204357) (lf 1204357)) (node (lf 123705863954585) (lf 138553498501216) (lf 123705863954585) (lf 123705863954585)) (node (lf 15302557896) (lf 9445363544462503018504) (lf 15302557896) (lf 15302557896)) (node (lf 139104127639781) (lf 120959567364166) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 94568470126730) (lf 3359079) (lf 94568470126730) (lf 94568470126730)) (node (lf 7449468943) (lf 1008901985586118702) (lf 7449468943) (lf 7449468943)) (node (lf 1712209) (lf 7674512144379207122956) (lf 1712209) (lf 1712209)) (lf 2007267)) (node (node (lf 31338296188937) (lf 1116978478823964700) (lf 31338296188937) (lf 31338296188937)) (node (lf 1564857) (lf 891811141905858572) (lf 1564857) (lf 1564857)) (node (lf 53332555767837) (lf 8781541969884674048014) (lf 53332555767837) (lf 53332555767837)) (lf 68727329235005)) (node (node (lf 103914654638221) (lf 11544100904) (lf 103914654638221) (lf 103914654638221)) (node (lf 103916399599773) (lf 846775148047990832) (lf 103916399599773) (lf 103916399599773)) (node (lf 1153045214564942032) (lf 8191246166121964421146) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 141304224751809))) (node (node (node (lf 10000343173) (lf 3424567) (lf 10000343173) (lf 10000343173)) (node (lf 160535408967684) (lf 8486213926217247342616) (lf 160535408967684) (lf 160535408967684)) (node (lf 1035945575865442438) (lf 7674539163777948139528) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 69826572574767) (lf 140751448047696) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 1812111379) (lf 3424633) (lf 1812111379) (lf 1812111379)) (node (lf 1071961176664227982) (lf 9150593972437638709312) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 14698586323) (lf 9445453618654073847820) (lf 14698586323) (lf 14698586323)) (lf 8121131061)) (node (node (lf 32437673631771) (lf 139649520590974) (lf 32437673631771) (lf 32437673631771)) (node (lf 3825639465) (lf 891811142040076302) (lf 3825639465) (lf 3825639465)) (node (lf 1135030266232520860) (lf 5903651739295679725588) (lf 1135030266232520860) (lf 1135030266232520860)) (lf 139104664395965)) (node (node (lf 34636831121435) (lf 98967723868206) (lf 34636831121435) (lf 34636831121435)) (node (lf 4362592303) (lf 990900781685899334) (lf 4362592303) (lf 4362592303)) (node (lf 1876195) (lf 1153051257314738202) (lf 1876195) (lf 1876195)) (lf 3514795))) (node (node (node (lf 10134610055) (lf 3227975) (lf 10134610055) (lf 10134610055)) (node (lf 11879653543) (lf 6862999529118679597084) (lf 11879653543) (lf 11879653543)) (node (lf 745539) (lf 8117360100739585015816) (lf 745539) (lf 745539)) (node (lf 70926084202577) (lf 1153051261743923292) (lf 70926084202577) (lf 70926084202577))) (node (node (lf 83418980732527781374738436) (lf 10201686040) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 864788446912544936) (lf 9372081028500401651824) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 1761367) (lf 15838838796) (lf 1761367) (lf 1761367)) (lf 991351)) (node (node (lf 18143888236557) (lf 1117024658312331376) (lf 18143888236557) (lf 18143888236557)) (node (lf 12416524441) (lf 936847138716516372) (lf 12416524441) (lf 12416524441)) (node (lf 140202833862815) (lf 103364025614356) (lf 140202833862815) (lf 140202833862815)) (lf 141304358887615)) (node (node (lf 88521357582479) (lf 136351522422836) (lf 88521357582479) (lf 88521357582479)) (node (lf 17114325167) (lf 16577708126) (lf 17114325167) (lf 17114325167)) (node (lf 131407143526599) (lf 130852622024736) (lf 131407143526599) (lf 131407143526599)) (lf 3211535))) (node (node (node (lf 900803497552822404) (lf 3424599) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 103365905588364) (lf 9371954881531346681884) (lf 103365905588364) (lf 103365905588364)) (node (lf 6375989319) (lf 130851011411976) (lf 6375989319) (lf 6375989319)) (lf 17248952557)) (node (node (lf 2080579607) (lf 16107266160) (lf 2080579607) (lf 2080579607)) (node (lf 3825639445) (lf 16577003528) (lf 3825639445) (lf 3825639445)) (node (lf 6241869851) (lf 84671925010446) (lf 6241869851) (lf 6241869851)) (lf 8389615675)) (node (node (lf 51129237020685) (lf 138548666662936) (lf 51129237020685) (lf 51129237020685)) (node (lf 1548349) (lf 10335182874) (lf 1548349) (lf 1548349)) (node (lf 53332689952801) (lf 1071986463619268628) (lf 53332689952801) (lf 53332689952801)) (lf 70927023743073)) (node (node (lf 1318945) (lf 126456722931776) (lf 1318945) (lf 1318945)) (node (lf 106115557171361) (lf 1153043562411065438) (lf 106115557171361) (lf 106115557171361)) (node (lf 1117024664420122792) (lf 140749300564016) (lf 1117024664420122792) (lf 1117024664420122792)) (lf 3195163)))) (node (node (node (node (lf 1335431) (lf 3260715) (lf 1335431) (lf 1335431)) (node (lf 123708011454617) (lf 138553766936676) (lf 123708011454617) (lf 123708011454617)) (node (lf 1630279) (lf 8117206978352254140424) (lf 1630279) (lf 1630279)) (node (lf 139104396091565) (lf 140750776959046) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 1216014782356905990) (lf 3285391) (lf 1216014782356905990) (lf 1216014782356905990)) (node (lf 97318524477583) (lf 1008923975818674262) (lf 97318524477583) (lf 97318524477583)) (node (lf 1513271052884099144) (lf 5903651734897633214476) (lf 1513271052884099144) (lf 1513271052884099144)) (lf 2023635)) (node (node (lf 88520954929301) (lf 864777999202385950) (lf 88520954929301) (lf 88520954929301)) (node (lf 1564851) (lf 9396215820) (lf 1564851) (lf 1564851)) (node (lf 12839366271999406669852) (lf 9445669792535699652622) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 141304224768237)) (node (node (lf 121506572181645) (lf 105564391079976) (lf 121506572181645) (lf 121506572181645)) (node (lf 139101174472885) (lf 1071955129416925232) (lf 139101174472885) (lf 139101174472885)) (node (lf 1153045214564843680) (lf 8117504225823265783834) (lf 1153045214564843680) (lf 1153045214564843680)) (lf 9482770506747171700960))) (node (node (node (lf 1220741) (lf 3178813) (lf 1220741) (lf 1220741)) (node (lf 11745435815) (lf 8264952076524132401176) (lf 11745435815) (lf 11745435815)) (node (lf 14027399367) (lf 8781343808202534502408) (lf 14027399367) (lf 14027399367)) (node (lf 110621361578709332567638062) (lf 15839494236) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 82814444134824463330082835) (lf 3539321) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 62126769446959) (lf 9298239982621621616704) (lf 62126769446959) (lf 62126769446959)) (node (lf 14698569875) (lf 1062946278478315532) (lf 14698569875) (lf 14698569875)) (lf 7852564533)) (node (node (lf 10404368998033204142098) (lf 1116994971498381370) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 4362543129) (lf 12013649934) (lf 4362543129) (lf 4362543129)) (node (lf 53332690034775) (lf 84672327663636) (lf 53332690034775) (lf 53332690034775)) (lf 9445872513900345000124)) (node (node (lf 52229017165839) (lf 125356003328046) (lf 52229017165839) (lf 52229017165839)) (node (lf 4228341791) (lf 135805525344326) (lf 4228341791) (lf 4228341791)) (node (lf 2007269) (lf 103364830920736) (lf 2007269) (lf 2007269)) (lf 3211529))) (node (node (node (lf 13356032135) (lf 3260747) (lf 13356032135) (lf 13356032135)) (node (lf 11879653513) (lf 9297969746852769595420) (lf 11879653513) (lf 11879653513)) (node (lf 1794255) (lf 8117414143935113560072) (lf 1794255) (lf 1794255)) (node (lf 1657395039200722992) (lf 1153052362329292910) (lf 1657395039200722992) (lf 1657395039200722992))) (node (node (lf 99516339626131) (lf 1409163) (lf 99516339626131) (lf 99516339626131)) (node (lf 1080969475564880040) (lf 1112466082901360648) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 12618104419007622332438) (lf 8781641047976964751372) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 2040055)) (node (node (lf 33537051025429) (lf 1144050654123114616) (lf 33537051025429) (lf 33537051025429)) (node (lf 4228358203) (lf 990890334245060628) (lf 4228358203) (lf 4228358203)) (node (lf 140202699579551) (lf 1062958373643272212) (lf 140202699579551) (lf 140202699579551)) (lf 9445881521099734106334)) (node (node (lf 122608365609119) (lf 109963645616186) (lf 122608365609119) (lf 122608365609119)) (node (lf 70922862567473) (lf 2023660) (lf 70922862567473) (lf 70922862567473)) (node (lf 15504023753) (lf 8781650066171335786528) (lf 15504023753) (lf 15504023753)) (lf 3326223))) (node (node (node (lf 900812294652502148) (lf 3195229) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 1062952877965025420) (lf 783720903766032414) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 6375989263) (lf 8781641045777941495816) (lf 6375989263) (lf 6375989263)) (lf 141303419347121)) (node (node (lf 10268893331) (lf 702645114081869848) (lf 10268893331) (lf 10268893331)) (node (lf 93091568025198314593337364) (lf 1112519958971924488) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 16846135515) (lf 7674566188674247294990) (lf 16846135515) (lf 16846135515)) (lf 16980599019)) (node (node (lf 88521223397517) (lf 102265050841116) (lf 88521223397517) (lf 88521223397517)) (node (lf 33539064504349) (lf 990890334647713818) (lf 33539064504349) (lf 33539064504349)) (node (lf 70925010313249) (lf 87971265249306) (lf 70925010313249) (lf 70925010313249)) (lf 70926889590849)) (node (node (lf 53330676293663) (lf 139650862661696) (lf 53330676293663) (lf 53330676293663)) (node (lf 106115288670369) (lf 140753327095927) (lf 106115288670369) (lf 106115288670369)) (node (lf 1117024664285675688) (lf 8117459208518689669180) (lf 1117024664285675688) (lf 1117024664285675688)) (lf 3326235)))) (node (node (node (node (lf 1089541) (lf 3522863) (lf 1089541) (lf 1089541)) (node (lf 1008911880453079196) (lf 138554572243056) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 98531217785703672605851654) (lf 6936642379230459625480) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1135039063399415980) (lf 1062971571138445382) (lf 1135039063399415980) (lf 1135039063399415980))) (node (node (lf 96217938911367) (lf 3457393) (lf 96217938911367) (lf 96217938911367)) (node (lf 131403519221903) (lf 1144046258291196016) (lf 131403519221903) (lf 131403519221903)) (node (lf 123159329751240) (lf 84671790792716) (lf 123159329751240) (lf 123159329751240)) (lf 1859795)) (node (node (lf 101715631349897) (lf 105564660129856) (lf 101715631349897) (lf 101715631349897)) (node (lf 1564823) (lf 1112511163147206668) (lf 1564823) (lf 1564823)) (node (lf 139103053766869) (lf 130851414065166) (lf 139103053766869) (lf 139103053766869)) (lf 139105067049149)) (node (node (lf 8117288054694580748428) (lf 138549740404776) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 139100905906333) (lf 12617932860) (lf 139100905906333) (lf 139100905906333)) (node (lf 15504023779) (lf 122056126218266) (lf 15504023779) (lf 15504023779)) (lf 9482761497348356702400))) (node (node (node (lf 4764803079) (lf 3350935) (lf 4764803079) (lf 4764803079)) (node (lf 11745419399) (lf 8264852999531353325596) (lf 11745419399) (lf 11745419399)) (node (lf 114912455614601) (lf 87970057289736) (lf 114912455614601) (lf 114912455614601)) (node (lf 140203773485231) (lf 130856782774366) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 10403111059) (lf 3391869) (lf 10403111059) (lf 10403111059)) (node (lf 1369155863667154990) (lf 9150666047623862812768) (lf 1369155863667154990) (lf 1369155863667154990)) (node (lf 14832804051) (lf 1062958373106401292) (lf 14832804051) (lf 14832804051)) (lf 16712114389)) (node (node (lf 120407194837147) (lf 1116998270033264704) (lf 120407194837147) (lf 120407194837147)) (node (lf 8120639513) (lf 129754385727502) (lf 8120639513) (lf 8120639513)) (node (lf 69825364418591) (lf 87970862596116) (lf 69825364418591) (lf 69825364418591)) (lf 2089087)) (node (node (lf 34636696870927) (lf 138550143057966) (lf 34636696870927) (lf 34636696870927)) (node (lf 12953575611) (lf 16577593424) (lf 12953575611) (lf 12953575611)) (node (lf 61029808136231) (lf 1062958374448578592) (lf 61029808136231) (lf 61029808136231)) (lf 3326217))) (node (node (node (lf 40134926082057) (lf 3211601) (lf 40134926082057) (lf 40134926082057)) (node (lf 19998916654) (lf 8265006121918684200988) (lf 19998916654) (lf 19998916654)) (node (lf 1794187) (lf 8117459179931387346952) (lf 1794187) (lf 1794187)) (lf 132507192107217)) (node (node (lf 117108525703317) (lf 12483387450) (lf 117108525703317) (lf 117108525703317)) (node (lf 483379) (lf 806229004821676040) (lf 483379) (lf 483379)) (node (lf 1108007568553951382) (lf 1153051256375214092) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 2039929)) (node (node (lf 51131384569883) (lf 92369177608216) (lf 51131384569883) (lf 51131384569883)) (node (lf 105016045559963) (lf 135805524934676) (lf 105016045559963) (lf 105016045559963)) (node (lf 9371954918371161129118) (lf 8191291198819703324692) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 9408965512754617893054)) (node (node (lf 122606218043535) (lf 136351925076026) (lf 122606218043535) (lf 122606218043535)) (node (lf 96718788228421268288241696) (lf 16577839214) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 15503794345) (lf 108863462883376) (lf 15503794345) (lf 15503794345)) (lf 3195157))) (node (node (node (lf 1155085) (lf 3162463) (lf 1155085) (lf 1155085)) (node (lf 3288719375) (lf 8855446048566051340318) (lf 3288719375) (lf 3288719375)) (node (lf 16040730831) (lf 7674485122781442850828) (lf 16040730831) (lf 16040730831)) (lf 16174948529)) (node (node (lf 10671546515) (lf 711654512359882780) (lf 10671546515) (lf 10671546515)) (node (lf 1098981675520925874) (lf 806229005090111500) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 14967070875) (lf 96766553096206) (lf 14967070875) (lf 14967070875)) (lf 17114816731)) (node (node (lf 103914386186389) (lf 138548935098396) (lf 103914386186389) (lf 103914386186389)) (node (lf 11658630518499585720348) (lf 1112519960179884058) (lf 11658630518499585720348) (lf 11658630518499585720348)) (node (lf 123710025212065) (lf 9445453626350655242266) (lf 123710025212065) (lf 123710025212065)) (lf 70926621089857)) (node (node (lf 10625612834976808796184) (lf 131955623329876) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 7121298999747529801888) (lf 6936606350433440595976) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 1007723) (lf 120958896275516) (lf 1007723) (lf 1007723)) (lf 3277089))))))
set_option maxRecDepth 524288 in
private def p27912 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x28c2568f5286cf0b941b34f8b8cf612723f6c7ed11721fea791c4f31e453e26023802d00e1200641f88009f0f3e142314f038dba3c0a7c2c6090c0e1a927c1c1d50e45029e03d80a69f030f541014f7f902e1fcc09c4f7d8352080a7bdc46b08d238827bcc0af01993dde2c4849e8e47161439147558eaa157a7bac445093d3dce3a686489ee31aec39d4f6f8d8a1a927b6c6fb06cd3dae016808a902722ec4098260907322ec41c4f698ad214627b3c58d12953d962258f069ec716342514f61823601ba7afc271011d3d762228ed09eb7011c75c4f598976146a1c0c35907013d5e2c084a29077225c41d47cb907e1f2a7aac15b01091d2633187490c911ffe44b87fe9023204445c882090ef22ec43b4f53809e13827a8c55d09f63d3e36e84e09e9b01ec79f800b01453d2e12382c09e9313cc2af4f4789e61d342be855e9e8701e47a14f4580f63d0e02380a29e8302ec27f81429d6305cc7584f3f80f63cf60c8808a9e7700840414f3989360b0441288649e6f1b7436c85629e6b1b7436c85589e67199c3234f3180420192797c14f1d9e02bc78247f3912e1fca796c66b0c911c8e3a6855e8e371c6c39186a487f7090415343eb87d60fec1944f2b85d20b9c00e4f299c6a15d46e54f27823e01ba792c5c9087210aa412c88510493c360ea855a9da300dc26384109d9f009c0b0808092b301c4037834f024915860e781d3065115762b084570ab918ee22c845d0ab518e631d863908c5255608084de90571b641e5882a8eb71b643ad42ff85ca0e2c17f495185c603741a28300929f01f41b2c2e506c9252e33484a29287064c0c584cc92833b444a589410ec6250a4a5c76d0eee256249fc951127e25543bc894e92370a1c20447cd8f9a22e43da47759e1a1dd4767894a83db0c4c18781ec914322844784919922e246c3bb89189e4715fc297485b90b61152790c0831e3f125478ec7cb107e219a1b2c3c906c91bae36b86ea9e37247409789129e33020c3e280650f7322a43dc4f178382234a777c35911bd231677788c49d1b1b5c7464f159db60bda789c3531d19254e3b1877312a5255e4ab8765129d0d7616f835c9e230c4c18781e29e1f231c46248eb91aa23ac11488dc9e1b1dd449f4f0b89e2070409b4f09842a1012783c0af026d3c1609b8e730f813c0e25684e09e03003400c8223072e039277fc84f11521f4277ec8d303e6233a771cee3125d0e3603e838d1d993bee47088f10eda23d2771c91f0eda24aa2d6c5ad0d493b5e77182f692931a6c39b493d879e191a49dc93b1292253c3c0893c92773b5c77d877d12753bee3bf878112913be636383029d7b07141858ebd0ff13bde0b88ca092531dcc4944eeb87963baa17bc2dd05ed3bd636c86f50ead21a646088689de701f403c8215072a0672778c2e3072e0d0436383009ddf231c455495192a21ddc3b9893c92a325443bf8940914323cc3bb88e0901f22844074eed80fa01ec2a781e49dd701f4172870106d93ba642288af916222ba182c2e306093b7603e82e51db93b9e171834106013b961cb839d123e1e044924ee3904e22b23bac775129a1ddc49d47758eea1e044a041e9924a1dd449641e583ca0c7c0f44ee182b2325a76fc2011dab1f0c45d87fc9a670f4476a48479a6605746a847b18f62211a3f4c8b10fd13b761df83649dab01f403d81051da93b6e42188279182209a415c7010eb51ece3d9882b0615223e463888e9d13044c1858e890fcd227e450889e9a5f05a46974ed98d960c0a399c6f50e6609a439b4ed7927e1e0c4a547eb82ba053c6a047af8f5e1faa76ac55703d93b4e17182fe86070b8c1814ed192aa255c3b3893e9d9f1dec4aa486b918e21aa155c6f50eb10aa6154831d05551f8e44b87e28e7b13e40a142fd85c60bf239cc73d0d1a1ce2766c2e50df60daa765c6dd01fa12b426f4acd85ca0d92204c3af07c20c2c744884082571a3434d84cc824704ac1898122880b1024187840495972acc561877f158d2ad655a8acb0ece2b32764c191006a022a0c4c1891d893b1e06f8ec580f200cc0454ec387f20fa41944ec18066065c0454ebf806a104a40ec2950616207475ec8b1105d023603c803501193aee07e81289d7301ec0524eb78052020c15e87c31176208a75ac07901193ace45c88109d63021428c8eaf8f8e21e644b88789d5b06b440cc04508e6025a3d6c7ad10313aae30084629d53046c0724ea78cf2128a405c88510153a9627d86a49d4711fc24082ae9d4339bc1304e9f9176204a74ec28501313a6e73a88029d330264737ce6f10253a5e24084a09d2b13fc23147a780521e9a749c47f0cca1282748c03f00c93a3e2fd828104c13a3635d86ea9d17095c03848079182228a3d3c22d100e1e9c3e28082909722e44254e89918e20aa743c5c908553a1608682009d07204445c87c09d03011404c4e7f8cbe39f623f84a09cc70f4437a8e629cf7026473cc44d04c139de3e08e7591721f3208cc119065139ce45c87ec9ce31fbc737c8bb0f9d39b614782609cd71f14734c8a9100d399e24080a486130c1c18483de9ccb129c26a4e638db2153c3c3875a9cbf1224325436987961c041b44127891a02a2035c34f01fa138472f812709060134035842a9cc309042e84e5f81fa137a72ec255049e0ca272dc32d06e20f7272cc59b0b81) (q (ReplayFast.packedGroup 6 0x39741fb82d6a0d3186c3958fbd08c5419e1238f189e0f05547835061a0c20202832cfbb0101418e7dd8f3aa0c31f143dc8062a0bf070404b505d8f82416e73a903ca0b312347a150579102150282ace771d014076018901c912b18d444a90539d3e3a3a126c24d00d94146392861aa09f00a4043904d9d063a3a825d03d0f9e41263e18084a08f1e84821504584d602327b7c4390b6a118c2158429081e186c2e384ad0df23dba821c7c1010d41063cf879d207f1bd43af45b387961c043af45ad8b6616b281ec27f1d0139e673c8f52a0771e1439b503988f20a3c7a9503788b2187281ac279057940ce7418260a063028c0278328a05f12b426f4ffd88f23ff2816c7f308a940ae300865b0c3940a6277813aa04f13a428b4119823e0462812c7cb0101024e0498134a0473f0c42650218d8a1cda80fc6730b6a1872258c4b10185407621d901b809a01ba7fdc6630e461d347fd50198f5a098280bc74d0ab140560578159026d404e73a8096a0231fcc3e98096a01f1f3c04b500d9d420272805c5c9084d40262448e94a00f013400e500581d6400e07386cb068a3b4a800c2611036216a7ffc03501153ff601d8e9c9ff711743214ff982ea3f4a7fbc25705ad20d61ef883510853fd63e080849fe716ec7f8c4cf08413fbe27781389fdb130c3524feb82de009c0434fe9806e10527f3c4ff0e453f963a6879a9fc739cc277813b000e20b27f0c4ef1f1d3f4e05d814287cf0f9c7e94fc7804202027e0c037098e10527d9c29f1d713ec621c8ed09f5712147d1c5c90c8d3e0e27889529ef700ec04b4117822e04741944f6d853e3d9e24680a69ea700ec04c4f47890e014c0544f258e020f2c1b34f05850a3a02780c1c11e163996002809684a7014c43f424d849a094c1944e5b890e014c0514e5985ca3ec24abc48b1ea5062e0c58f0080d712b40354953804e3c12463c4671f8d23062338fc0917f1d8437548bb88fe3d9a45cc48d1f6522c62448faa8e9318243a4472389121c8a454c48d1f051d562448754914f254c4ab47eb82aa1faa452c6d31cb1170e36985c28b831b4c2e044d58daa1352451c6d51cc91b9636786e48dc31b3c37046e38d9e1b8a26bc6d509ad1d1e36887468e8b1b443a244218816108220dc40b0835107e205841e883b102c20e488d875a396a445c2e51ed922262458fa2910b119c7bd487f890a3c92424c4891e8d207e424881e8fb722c43ed483f9162223240dc83f10351fde41f87f68faf20fc3eb4831917620c23d1c8bb0f45201645d880490e3222443848519112214242cc8c111451ea646087a890af230445f48559182222a41ac8c1106902de46380b6907b221441e47a591521e92427c8a9109d20b645c882c8f4322e43d04853917221fa35cc8a70d711a26452868888ab215c22a483190aa1152417c85908a920b64298454861720c418547db905e0c2a3ecc82d061502de3ec80b68f531f6c05b40098f5200223d1c7a300111eae3d580088f4b1e9400447a18f4200227efc07d00f607927eec17701153a062398e809e2700c42094ec18dae3c4a4aac4b512a90aae36c82aa8e7b01f439e414580fa05120a0c07d0281051e03e8146829301f40a440a180f60282093c07b024d02a603d80a88eaf1b643ab436d85ca0db21b5c2e506d51d7e36c875e8eb31b643ac414380fa050a047c079011d022603c80888ebb1b643ae40c385d2030a180c2e30601398636d8e608ba31b6c2e8422785ce089a051c07b0145399e03d8e66811701e404544dd8dba1372272c6dd09c9137e36e84de89c71b7427140a5891a029244bc0791d81220e44b88829e0b05540578f05010d3f6e2e386a49fb312142314fbd89ee3ef205fc07b03921cf410f8015017e0f9c1fb80a11faf0a5c1944899910a22627eac5af0b6e1a9231bc7410c6d3c3624584f30afe3c327e9c3f71f993f463db87cf00c6025c08481a904353f360248fcc9f9f0f9c14e82d69f9b012c1944f3d80f23cf27e5c10904353f2624484f30afe156a7b5c07903223daa7e3c0211f8d1efe41f87be9f8f3f147e04ec980f23b227e2c85f1f871f0c0404fc18866125a03bc25700eb01d400580769f7f1b0c39a4807807e3cc2150c30b0d12201c41640a580f6014415080a49f7b13d43524d7584b20ca264ecd7502ce32726bacca702b635d27b8c7ad0fe920ce1858849106537163cd8f710f391fbe45d87ee9b2f365c0af816b1ae9365e6e281511b2d167e2fb85f50b3e17427d1c07b09fe07747d14d739ae6329464d8153197535ce6b9814f02d236226b9cdb902ba35ca7ddc7b70f8722ec3e14fb987b6381a7a0c07d1e810da617283689f6f13cc2964fa39f46050a7dac6ff0eb53ece3a782a30c913ec67b6852e9ebf01e47af4c97992e059c0a8816b1941325e7d8817302be325a7d8ccab02b635e27d7c70d1c6d3eb61388eb49f5716044a54fa985d603a2448c8b111213e9e25686a49147228c3444fa5806605f405d80ea9f4700540514c9d82a232727d0c2790352029a1c0c15107013e7e2238ed09f3b21dc42f47df91761f7a7cdc10904413e567ca852a9f33131425f8f849f2f1f1c3ff82069f2b13147c3c4bf1f0d3e4e332849c89c3156436e810509c13e46013802318011f8645487e09f1f02bc09d486f916221ba7c6c237054d3d4e03d8f370ab6) (ReplayFast.packedGroup 6 0x13a47b4516189e6457e2448462a2bb00a40414e5f8e9a397a891d1231181456e0b48fc52259456673b90fea2af15cc8aac657113a1a1e448886f0b821a1c26a4fd38c7615641e8875887930f247e9506b8cce41aa05fc17b017d37e62798df88c3b117430e515382f613e4296428b851631528a5c04f1d85405e2be9016a26702ac39e50ab8066065c0445065804642aa7f6c4cb1fd93ea6339803504d616d48a5428ba0ca0a2c6fa8dfd086244cc0128431112e00fc233840b006a37fc2ba912d10be218443b87b900c604247d4841509763ffc0a5817d0a2e13bc6c34fa9900a16a4206822f1f521e8a899cddd2266454c01f84671a9e37fc85587bf225944ce89991538046353a899c03f08ce353c85587b910c2125446085790c9a381c8998e02a29b454478e912ca0cb37f4145843120ca37d42188467229a37fc896885f0f8632e48a8c021229f05a4040514d9f8216d470150659bea00fc83251358f7e1252832d135197241946a741918322428a8a5c089082a14a4311514989f2051a145d145051544ce1359132a02f122480b5147a0261ed28a2cddd1f374114701428b98aa37d47cd828b1971422e22a88790a2905d60ba81cd1fa50a2e6fe8d0108620a2c6db4fcb86b6223e36b85ee86b7188c30e86f721150a2e010835b1bb6361c0ba84950042020c2b28d8717422e74010803f0f8a0a2c3dc8d0300c607247e5435b97422e74010803f018a020c3e487c10f8a1f0c3d6884b0f72217c20e841f100e018c46080f104660cec08987e7111e1ecc1ad825f04ca18b42fe85c0a28716d47e04f9b9f3631528a0c5b520553e6e7cd8df4a273122c0ea80a29f3737746fe84311a023e6a86cc48b21b144de34f860a9f3737f489c8f9b226d44ce2da8ebd8e4a188a145c03f0f821f1473a884b0f723d4c04b841d00c60194143828b01ea14ec19d8ebc9f3736dc6fe8cb9007e44d47cd8ba3173e353c0b78dff01061f0c42f84950aca3f448a04f9b807e44d48998081092a1f0c2b28fd117462e7c7cd9141817e340a89bccb9226e361c0aa8d4ea26f44dc6c3513f8c0a180c262913d897e1a9289dce77207144e601f91391b0e052c89984951b6e052c89a817b1f37159465c8dff0102159c2b987c51c02381c3dc81cd07fa3e6c0315139829644de01f840b226a32e404087c11a9e02bc3d05133a26a44cc42f51358042008c64651338f86020465c51318fae219a897c85d1cea3dea2d1c0af0b4544b62ba84948f7f1efc433512b8f521f627d4c0ab1f5144a601f912780424192892c7250a5534062368d00a247213c43051219f3a14726fcc48b0ab5376e78e80829b6b13bc4184d0188ce11a42358db51bf6376c6808df9223f07547b6511d857a026c88dce75104144662be852ea22f13fc0f551158c021922889c5b504e13d060ee8f409f4b00d47d2511180c6443e2188410a21b0424074510b8b523afa83ec47120f9077e0ef80a2a00713f427d85ac9f4b02ec8018fa4a133111c84c51098e9a190a7a1cf43079a3d6a883c48b03c23d0a882c285013542c60a390b102853a7623c8e9ca2070614045510186661b8287fc28f1d0143f619182a68e0302bc86843cb8e020f2c3ac43c98792051a74cc28f14073a6473649f993f2280c20c8a08a1f709ac75a50f98352080287bc4ad099943d6095860aa1e70a3c80650c3836e15ac86150f18a0614042d650ef80f243660ee84ff0146029c2318015053643640a450eda04e42f4875c7d710f943a61478e6d1cde3a027b2c03b1ec9439e011803b21561edc3da87ef1cea3d9282bc7ef20ad403e0d68f7a8b47102c02281ad0f46403a004c7f3001108f611e85a3044d35d61288d74a1cb1f0c76750e389e2438623a882c9faf028c7eb8eb8a1bf0f1c1b344c18982423286ec1df03c20ca27ebc3cd1fad12d625a8f4ea04f15ac81341818302436e05d8146a1b31c0c1b350d789e614aa86ac7b70f863f1a869c0bd09b212e2868c1b109e204da832c16120ca42aa867c5fb04c121a60278051065112f68468462894f129c26a84bd10d221b2866c83310e6135445184eb0a2d432e27781ad202204da406c7b3101a092a864cf852011431e2b1855b0e9a1662862ce6f0135430e85e90c1840242fe3ff87d2a17b11dc85e4f65835a3d9404b50bd836e025a85dc04508e606b40a790b9812e42de73b8080a16b02ac0a444c98e56132429850b38c02402603e9008a1630f2444550af821a256a839d0730d4942b601d8062a15704340314e87890a3a1a854c5b51d7d39ee13f8e7aa14f00b404550a58f5a1eaa063c22b018e1e927ecc6011fb1428e135808ea14302043f187c6a13f1f843f8509d8e4a3a3284dc6c120e942662da8f12a11f423c740509788ee070404d509581ca1b340735093891a02942b08f44a123162c2974fb3891a3eca847c7cf0f86020a846c6052117180c352508981ca039c3668ed2a10f1b2c1825085815e05547855083883e09e42dd8646a1031c1c28a4e6d8bf639b283fcfbd0d4a1814231507d8bf620c283dc601090a196c7d150799ffa1f34030505f88ee417a83bc6a50b8e169a83ac3470dd541ce05e84b8a0c7091c83188069dff107c77f8e80a0e33cec7dd8f30a0df0724054460f8b6216e42068fbd0a62183c231506d8a021a92835cf6d053e02940e981cf0ac2))) (q (q (ReplayFast.packedGroup 6 0x5540ae8d60a143117c2c4852f1de2087a4a8c90906020d1409280f92142254492f8d3f02aa23424a8c2eb02120c0448490a100f62544673525f829e06b447f50a180fa34dc6bb816111a1242677c807d00f2242278bcf1719f206c468d4f17838206b46e54301868a01f403c807b1922320464f83011e2e049465480f9029a06b447f839b12253c5e03c807d193e32443bc8f1702960564665858924ad3c5e46883011df30e6c46b430180f201f464f8c91068a0c0465c868d06b2055c1b5890512130674109890903491de61a2807d00f21de464f8ef9060232e4346835906d6237a77ccef900f201f43bc8c9f19220bac08490a108be46c40a5815919964974791852f199a083c78b525d873a235a8d8c8d70736234277cc07900fa1de464f82eb021242841a28125195203e40d688d28ef30bac08490a100fa3be469b8d95004e1de404087c50fc246c406a525b8e62187a8d8c4bb068a003476c84148ef311b4013834500fa052c0b0816f02da35dc6ce8d871dca159410b858b11c2369404188d70f860e7442f88f30ef21262772c07d08be14bc363839d0e5236943758ee512553be6175810921420d1422f89511ab611b48d8814b029e056c0ae8d3f1a9e35848ae87c90f821eb473a925b1a8e0fc492e88d3041e3be4297525d835207046b1857f043d496e13f809b025e097a8d8d1b124b300a404051b185d604244a892592362351a92cc2eb021242844a887c11cea1f243d68d5b08da40f413f8d531ea6308c74784411acd46c6175810912a235941a288d704d20bf2850c07d00f201ec6738c8119de254601380af02aa42840664947868a46c2484c0dd08be0d140c9830112a21b3429545119212143c2888946921324242868910a4af117c1a291b10a594956474801c9e171d440eb855e8faf1f5c2a0409d83823c2c738809c84c713bc1ac920f1ee2098a929c34f065149460b48084a49f05cc042472f8e5e1a92922c4f308fa4912926c2470579492e05980ef026d4926029801ca48f027c00e52458af6157a921c17d1d89470623b91c0a48309fc91fd20522360af291ecf8522c148ee2ba84989d0b059474242638bf6098a91cc7bf093548d601f8433246948de2c1849ea46b486c4604f4d891607547a65233868a0bf2918c227003948be0268070a45b0bc44d74fe386b217ec7f1522b8212081a914c29f22d9451e8a38062a44f06a4084821ca44b06a41e98202a44711c48f7522188f610fc026842a8faf221c3eb8096a43f1f243d68e6ca43b39b47418fea844306a408485650441486e3df8064a433002c75a5217805a3ad2228c7cf0f863faa227c44f000e11449078359242b1fd4909c7ad04c948460c782670111483e1ac815f027548360c290a6a4170d0c17e520980a63a1a903c17f1e81481613f8098a407122c0515201a2ea3faa8ffc20b1cb547f62b391fb88d212621dbc2df076e20ca799c48d053e3cca8bec47322f947e633884a0a3ef11ac24b5083808a39d44259083013147d6136808ea3e713bc0a98136a3e3059c0435195888e3c4a8bec84b1cea01148be8097099e46528f7c03f083d47b62bd849ea3d7028c110804f00a20faa8f4c10509bd479e21b8410a3cb01bc21480fd12b1409628c902510f9478e0848222a3c3160433a849ca31f463c04351df8d8a13328eec1d51cb544963938622914713cc2be9124860f463c042411581ea228a088c115060e04428edcf010f81476645b86e294b7296c52f837114a5475e01a8414a26b44d403151d590c6125278fcf1f0101474e32a849aa3a30bc451451cf80a6121c214500b890a402a1a5c34b080521563718855115947361148384a39711ac3298496a39310c420751c79d66097a8e2c47322f9470e2368494a38307047bd51bf8902028a8dec6ad0dc146ee2a783d10eb92a4e0cd8088951b1b3c19f80ef0fb529265468a93148a0dc45244a93951a0dcc1bb8a92952b00ec8a38064952302bc01391b302752a3e2e48647054a014c26f842e951b291c548837b152929de53b8a8d0a762a3a8d8c0e1236103de07d80f7003946e60c684c7006e03aa8dbc46d013146d639485329e0339cc73a84771e01466e73487f09f87425c8cd87cf00063f0a600c03b008a30028d9c7f30f8e021a8d8c6cd060546be07f801c812b00ec04a4409856608c4204409d808a11cc04e51ad88da125a880c6af220146ae457889ca353119c24b51a788ba115c8d2c6db0db2190a8d1c0450076312a8d0c025233f00ec032405580aa10aa8cec0591e55466e84b91999ce23c2a7e6cfcd00e5465e23f86690939404e01d90130f813cb63a68f2ca32b06a42ad519382ba13bc09b519182de3fac8c7ceaf0a2d463627484691061462e022841ea3130f3415350e7829a439a8c3c02d21f54616240849ea307066c133808ea3030fc416a517f82f61cf28bec045083945ee27f81cd0ab540562779014a2f310fc24f517787ea088a8bacf1d09313d9601f841c819f04340a680af019e1f7473a8e731ec945ce2468f5a8df313fc0a246f78dee1be423143bd877a1d128b8c2a303a6029a131c28104c51106220804d1d0d45be2c484a2872b08541ca8402a2db014c2438eb8a2d71d9c1d983de92a31b1c4a8516987623ba63bb83390dc23ba41ef51678c02187a8b2c6f50eb5458e338849c9ed3) (ReplayFast.packedGroup 6 0xd0404a827905ad044603e8b7316de01ec677803d01c2006c00680130032233c46888d70736361c088813111c207b447986c70a4e49540fe8d77031a0c120f6c8cf066e01f41ba88df1dd6253c56683c711ea3bf446988db0ece03bc13f891a8263044403e803d11a2235c1cd8d8705d60f4c0f688e5010a1f243e3883d0ffe04c41c241ed8d9a038c77341318e0e0d041e9850711a20e6c07088cf00f601f4677845f09761acc29585651de608540628d77040603bc0db8d9f094e15f44738f091b4a152416688a70d821baa088c07d007a234446b839b1b0e0bac03c801b001a004c00c81a51b3a068c07188e5010a1f2441e811107a608541c2850d24a9044601e88d100fa01e41cd81a501c623940d18d9d1b0e238408888f30a1a1c341ba88e91b4a237c10585851dd62b341b588d31b3e23d418f869b0a7e137c473411181c2233c47083370f921eb401e88d100fa01e41cd81a501c6239403d8cef02220d1c478827504de1ab437186171cda0ac445988ef113e1dfc32b41118d8e00f4468839b1da500f6070807d001a00640a581ed041e00f46ce816f02e634dc6c3909505f2233c46b839d07260e2c479830111c2237c3758337075a1bbc3b0883506b900f60f6815d24c2056c6ff802905f200340708019029642540aa807d041e233c46688d7073a0e4c1c5830111c2237c3758337075a04c43b083df108a020c3f487c10226044401e87a0841f053c0b48d9c83db083c26381ec8603238447988d711e21aa41c58ee9075a237a0c5c00d01c200641a0845f0a5e062c84442fb870e3b720f6c20f0d9a03840f68ee704330e4c46b41ed80fa0bec0a5807b04460864291857f0b1607b4375830102aa22846d24301914235a2107c14b01c2117c03e800d0032039c29886c71de2083c17dc2fb029e055469f42fb9a6e05846bb420f8296117c298852d00320034073807d00f608642bf858b1cc607b4375820f02aa3bec6d2420f9df635a208dc511129a144c4a240e18236254403c807d193e0c0406e80e108be083c65c835902be237c665838d0a61083e18088d701c2239408d895100f201f464f839d041e23cc2898cca83ef19dc393861e82370c0406e811b05f6234208dc1f706020384084807d001a01ec6778d77023630c4010803b07a10bee0ad815d05f605740fb830101c2083c0848dc9023631a4010803b001a0f4604187c50f724442107c1f706020374070834508be14b429886c7071a3b4c3948397073a1bac48e812f1226398c1078ee31ba10bee18080dd01c2117c03d8d031a32497429841f780fa01e403d895103ee32040a78cee83ef25440fb830101ba0d1403e82fb07a2053c0b381691b2a361c6ce846d1dca1594385c0291e410f464a8830101ba038422f807d00f2327c0a881531972332c2988731199d0bee18080e1001a443a0fbc30101ba038403e807900f607dc1e88c9f0e1607946bb82fb24c51c2e03e83d103ee0c0406e80e10036003400980191212083c4a887791b390f460fb830101ba038403c801b001a004c00c83d112a21c2c6548909041e332c3bcc8e50a1e4952385c95107a207dc18080dd01c2042422d807b02b60574385811b1212083c6348d191bfe233424f8021007610c403187b711ae1e8c1c5813111bd1c2e03e807b03ca0bec6e443d183ee01f403d80f903de078c18080dd079a0f4407081e505f61c2c0a788d08e17118403c845b00f632046658153120609fc1478cb119a219b432442fb88be15ec29641f786020374070845f00f201ec92b870b03ee32040d688ff02a2054c65c8ccb214214c20fbc70b0ef2495c0fb830101ba0d1403d814f24be23fc78b857b0b023464690890512221c3468182fb0dd6243c3bb8900920b0c0406e807b071a24141ac92651a051c2e3bc925703ee0c0406e80e108be01e403d8ca90e16056c0ae8db71b9215ec2988f1721411c2e3bc925703ee0c0406e834500f623fc78b857b0b0237246e8890b12221c343858db705f61bac4879169120324041c9890692170c0406e926683ef0c0406e80e108be01e429681f7195237240ae890b0a22499e1c6890506b236dc932c39d120107de22f852d00f201ec0fb8c81199606b40a988fe83ef117c296845b00f6053c92f890b11fe34640fb85770a223c5c48392651a41495e3bc830101ba038422f807d00f2116c64f8d7724ae14b46ce8169121623fc2b581f70aee14446cf89071b4a49963c4855ea4af01f403c8c9f0ef235dc18080dd24ae361c0b388d0a4af01f403c8c9f0ef235dc18080dd24ae498e6ce816911a1495e03e83010ef235dc03d8cef01ba038422f857b0a62367c1ce81b712251de618080dd01c201f403c89090ef2327c6ce88d111ca05cc2898d8724ba23ca3bcc30101c2037448480790ef2332c4a8815f1972495c469821f025e0e1c46f5257860201e43bc80e101ba2424665895102be32e417d807b19020d142c68583042e334c3758ccd03822464850c39d1225254618080dd11a11de618080e101ba242418080dd0ef1242622f85890a591de646888d711a6056c0ae812f1bfe0e2c46f4301a4ae01f49318d3712a224241808779214236740b788d0a4af01f49318d3712a22424180820f11a205bc92b8d9ca4c72544484830124c6083c468925724c1498e3bc895112120c0485088d124c3)) (q (ReplayFast.packedGroup 6 0x222180c7b51cea1edc74f8e7a85f711f425142f98cfe1292175c4ad09b90a1e22284a0849b13a487042198cda111473e421188fa48da04ec28501390836106834a8413192c22c864483f705bc0b68c5683db1adc17b41e9992e35ca08ac53b0229062e11a862d114904ce19f91bc82630ee41e8412f8682046e3638ed281c31e3c1a68e8c81270f3c3ae4043874a01061e3836c803301e4668807d1b4601040a78dcf02aa359c00c803d02ba46e471c404180fa368c03d8d1f00f233440208001000a021c3e08e731c86235c07082691c0a0d6404991c6808301e46688029008631bc020856500fa368c5ef807b1a3e01e46688bdb08b6021c3e08e751e0238fc070812f1b9e06b404b846d08e6046a097c00d0026234409788d3041207440eb824c825f233422f845b0352157c77588df02661e8208dce1522f238b2070c07b1a3e37b4154827f11b5010e03e8da300f6347c03c8cd10042021c3e08f011c7e1f143dc8e731cea00ec020856517ba2f6422f845b008645f403280631c2a0cec17588e301c210dc71640e18aca117c22d846d012e02640d481bf050e156c41984231126170c476404391ae01e46688021010e1f0473a807b1a3e00ec020856500fa368c006801308b610c40218e2d08da124421980971c2a06b420984110b6e10a42158dcf0b6a12b42e9827512862432021c45b093d010603e8da300f6347c0218dcf035a01e466888e911a2234c7ef8eed11ea021402087c71c721ffc293857d040623cc3b38e468197404c7e3404180f2334403e8da309de010c6e79251060e1f1c25d87ff0081010e02188e911a2082c469404380360034009801924aa01ec68f807d1b46070471f807919a200f400680190afe38e427788dd11a2084c46783070976032c0748d66808301f46d1807b1a3e01e4668803d001a00640d68f2f040244346b3403d80820dbc03c807d007a327c03d8131190101060208079007a3be465c404191a201e403e803d193e010408d8043072e3bc465c815102be32a40c58cca8087046c020807900fa00f464f80e1008605441118ca880870e3403c807d007a327c0708cb9073a23ec492891f123a0cdc0fd8043025e0eb466983df12261ca4422884119961fa478781590a1e044c49080ed01e2248c69984ad125e137c29a85488237010401e80e100f2046c0f68cb903d20e7465488fb03f2247a0f6c04100f201f401e8c9f01c2003400c815702be32440f68cca83d307bc1c6807900fa00f464f80e119720e7447d891f123a0cdc09783ad1226398c0f48cd307be1e34422892b115e1b920f4c76121363b8a08dc04100f201f401e8c9f01c2003400c83971de232e4073815f0a46332a020c07900fa00f464f807b1902046c0208761213607a40a8815f06b232a46658f23199a070445082fb042224520f4c0410ec2426c08d807900fa00f464f807b190232e40f48ca9035a08644a08eed123107a603c803d1972046c03e8c9f03d20bec1c982111e3507a6020876121362282020c041023601e403e803d193e334c253879305f232e435481ef0601010608d807900fa00f464f80e103d2334c17c8cb9094e1aa42c58ccb02b2233c03c803d00fa327c0f48cd30b0a33342c58ccb09de07bc470807900f600f4640807d193e070465c8cd316262c5c19b84770aca23cc46b830107161e2c46f88f5075a45ac42287e90082044c07887d68d5301e403e803d193e01ec64080e11952054c0d68ccb0e463f7c48b81f911f1129e03c803d00fa327c66982f91972038417d879507260fd449688fb12562474654833f0d521bbc0a986e10e26215c45642f982a2057c654858b199507a603c807d007a327c3b0909b127e0bec0f4839319720d6449a89370ee624e20f4c92d125224aa08dc07900fa00f464f845f0a5e332c0ac815f02a6046c6488cb919521b3417c8775106a334c84d81e9094d20d603c803d00fa327c22f852f1996057c65c8153195203848bb4775807a01e403d8c8101c220d43ba8cd307ea08740d4866319a220ee23c90c51cd91dd645f81e90ee920d603c807b007a320413f828f196233441f8866b19a6426c3ba477b9cd608ba3bcc15b02da34da3a3c6a91dd107a61c9839703d11c8e22f872922311ace394852e8a931bc43a34513836e367a288c02100764354032450d86863b62253c761213624ea1e8c6f10a7a1d1a021c7610ef61e04496892b0d8e41d2020c04100861f6a1cdc3c308050e1e3e08e750f921eb473c438584ca17ec721435d868e1b04769420f88e6420a0f6c52301cd07a60f4892a8223056c1ac8087070620ec3e340958cda45ba01ec11101c201ec04a8b35167200f4681835911ae237c10781ed11a900f601e91b085d703bc925844b012d083e2308079068609bc13a8ed305961b2c363861a83db233c19d807d1dd63b741c6894f159a0f1c47a88e111e63bf446988db0ece03bc204413181c2117c03e835911be3bac76e838d129e2b341e388f511c223cc77e88d311b61b440f6876703820a3c5ec8b8517c21c8c5e54095807a234446b839b022201f404a835911be2b341b5830f0d1a3b4a04ac079007a234446b839b04ea09bc466811101c20bac230800d002600a404387c90f82202c3d68e75045608bc73682430b523814036866118aa186c01d86c7071a1e8476988df0266) (ReplayFast.packedGroup 6 0xa74194528982c2059c60f52879d0218b44a2528582d2058461252838cfe1dca940c0830f86217c3e08e7508da3eec7bd81f5238549fe42587c09dab080476a8080a4fb0fcc16a527b87fa19f47fb42d385a63fda93cc60b08c549de2828462a4eb3bc40b99042a4e7172480580550c86243c26f869b0eb52dfe5be8b7f065140b6278902d210949c6026842ca4df162429751478076451a936c6d9041149ae2748514812b11fc04a50138ae6404a934c4570941499e0d48eba85a70b4c1f882749f773cec7dd90aca4cb1b5c36c879ca27744ec79d52638d02497a3a7c3591fdd015e33e84850b92015c02a874f1cb949861479033a066020a02bc67d00ad497e2c684a49d0f10241bf4057890a172474385f500aa015c37483290e9f0a743a78208a4bb0d640ad91c72085465e2c39196a4af014c214525589f2061c2974f8b8b0e3e2a86bc57b21ad438e0aa90e320851f5e2b587d69673075459c51b5833246d275dc17b20e902e605c8ebaa49711bc779510da21a1f22868c14f236643422b8c3db040d08162b883db040946a627c8148a1a3053c86851a79bb646a273dc57502d239ea299c1930a6541b68d38f368483014c243842b22da09048364845908a3f723aac57f09e61d5291bc48b03aa02a2422c00b001e07240bb8844a41f13bc618518b850217ec8004d759aea046403a50d58b762ce27bcc1c922fd10061e0840082a3054408682f11ef11fb60a8918b0fda435215fce8f10220afa8fdc10d1ab547c613c8208a3cb15d46f351e18e060daa8eac359125946c60a8918b86b23bb275dc0bb03cd0d164a88e0281cf24e407580e7068a3aea8c4c2f1045506e60dc8542a2f3159c621439d873a03aa8bbc1970a610afe14082bea1b705f486d5171a0ca32428b7c861071943f618f90fca2d71d342be879ca2d344b471b512f833609c288cc1950111245e32a8916a22305fc0a3510f81f20ca286ac1b121a9443644c8634a1df1c0485381851b4143862b78f288c6b17ec31a50d582a23e026a0c4871a813b7624581dd1dba0522865c7ad101608b415a8260a18b13bc0a98516a143061427c85308a8306c42788540a113061483ac4f90289398e27f8e62a0db396c8c4916c912b17ec14088948c6b0a0431a504787860ffa818c1a91e8d060627c81809af3059c0b68d3c9a5f0a6c05383c305a91fae3f58d2f02c205bc6bc4d2f8fd634bc69c5029887a3982813c1a71cc6068a0efc04f03bd404e277815d0a313fee36c86dd03aa158a7f3c3f107513f8e22e861e9faf01447eb4fe180a6396c0e78fd69a831b6c36e8053085d34ee6a0817302de34ea6a0cdb902da35020e9c29b03a602827efc4ef09d230ca16cc3f704aa0b627d2c2691f271cc43114f619bb6125a6e0c46b08ce3702791cd3f02da36da78ec26924b53c6e637864f18e13c2e0b490269e13186c22e852a9dfb11c47b24efb8cee122c14f86011ee53be62348ef389e220b2778c4e90bf643826ccc4ef09d23662776c4f1036204e2775c2e305ca0e9a774c2e905ca051a725c56f0af2392a773c25f056a08aa772c48b03ba028a771c4bb060d3b7600a80a29d4f140c83648e3808e238a745c56f23f5188622e86209cf7112c28c4e79a2ea0202735c48b03aa029a731c0bb029115862b090309cb3272c31589d29ae71b7408283289a671c9c8b2488f8db6223a64bc73103263c8a31bc4750c6d2f861f682d897b31d045104bcb82be3f8a204c33508112e1601490468b4711cc2d14b7382a6432a4abce5b12ad20ee147883a952305545484b6f9f4a475a59cc4891ff52cd624590ee80d71b74035495588923a2a483c023120d2546277920e929f1614785494d804247c2067c023019d0e561a08394816f0b8405b47a985c21ea2106c3c304192516239918a8a930ee42a4494388f645e24a0c47d23c124fe2469170927b07347f3439782b23f82097c397025d24ee01a841081fb03f478149398dba255249bc4590c3d24be16f892d8bf60992495ca2513ee1ddc513492987e20b62492c7a10f6a0192491ce8304c9247e21e891e92430a3c0db883a923f11ec8fc491d88fa160c753491b88f610fc250491989f205ec297491787b60afa156c3c1055923e639888f8922b13a42a0491388f610fc472491185c20b7c814490f927a190a486c47b087e3dda485c57f0a5924262b98498920f0b8416e810d019924160a58ffe920710ec7894901888a3c4a47fc4f70b5923ee233843323dd23e627c81870a6123d60e684ff02f2050a479c26d1d6923c60ca90a691df15ac476c4e9232123a62bd8e5891cf15ec25148e58cf21282471c02f1ec1235e2f084a091ab1bac34786bd0ba217c2469c3530dd5233691d88bf9e3a4942456c031088e3a2a453c47b08512296138808c914300b4026847b087e479242bc48308c521160a184570145210601d8fd0906b11a42b38494871b11a41c647e9807642f23ebc4e90a311e4e23f8f928e0305343804775804a091c91a477388f610dc250475d8cda39f2391c40b09d211bc41647138b52103a354c439051505d627f81748c97408420746458886458a287c44309bb16d420944a789d2146a22fc51708d221e48ea4423806210ec20843df88da44bc89643d1848e00ec0128393860201921c6c56f09290e2e236912c86db11dc04b43378066)))) (q (q (q (ReplayFast.packedGroup 6 0x218442587b911f601942dd8b1504863f2a0dcd12d259a3362087c025086611c4087912d1995043e2fd8433007e11c4205885f10ba218474f87a31096214c3dc892d04c224bc47d8efd00c60d6414486d301e6332c08781b88c67133c25c460f815a01ec7158cc30c1e09a401b803f08e218942da867325a22a1c80f8413224a188c30e86f70862166436a8eb31096433c77e841f099e18b43198fd31dea2a7a36ac7c122a2389a307c037018a37f44a687c90f5a24bc0ff849388621372177c0370b6a19cc20a84c30e590a360cc87311da2131c7e0860f08ae14c20ffc94d0f8a1ee43e0884b0f921eb4010803f08e2102c77e841f100e018c867892d0daa16fc124810b0f420a341ac84ab2255078605e92c4816300cc88c40ada57228d405680b1208a3112058c0ad146a02c48228d42816328d496c80ad011a0094219803f08e2102c13582671b7617ec3d48d7d016237547ff81851ba6159c274918d2002213442f88fb0c5a124a058c26700f64362056d2d9146a0784056808d257207fa056c471007e10cc0568025016244b442f885d10c2212c42987b911f63bf403186d30b7e043c0858471081641f43d184ef05c206e2058d0451ad502b6219803f0816008c83287b70f6a1ee4402884b10c223ec77e86d30b7e17ec40987a30c5a0a3417080b1015a126c2b784d510e620cc177824904551f7e133808c83c34b6451a92b903c210cc3dd41e183c228d495c87bb9f5231b20ffc26b18d9078651a81e11f5235920f0d2d9007e28d48c184710c4a01ec08690650f6e1ed43dd87b90fbe212c3ff88611dfa230424a838d099e19342b28fff006a3ea40a581851c16122c27981df1e6a37e42ac84630352078437e860b03fe1a7c35085a507a6030c72e924705ad382e0118da902a2382a96cca35011a09ac7155201897624ea8b8c1dd01513c262ba920094a71c947844a3594a645c451a48ff89ea23fa8b8d17125b232a296dc67d0b6a44928b8d2d9086645c43db8e9f0f7221843da884b11f64a144605171807e45c296cc433004a11c40418f610f921f043d6884b11f64a1631690ce946b28d46e14d5d815e2e1251aca53250a330c8fd92b90246357471582691c4e19cc2da91250b3238bc2bb8a349abb35748fd81a712b54a165298e2b19864b448fd8025007e37f46bc894d0f8a1ee43f080630862356c17885b501aa12ec2074c1d9f7a15f4295879b097e1d2c3524a53a59e307495c8c3f2572301496a8471257200a494280810f86217c965907f18e216d43399125034e294a83fd12d18d1294e01492b9250a02043e08471082e18942188c2318aa31a42da867305e215d4209907f0016294c5e585911dca30c260ecc1d25af4ae4602507f86ba0c1417e83430bde1a3c18885d0983b4b3c96a8c1d257230fa60ec02925a211c495c8c1d01021f0c42f92cb257201ec96b8495071a15946358aef15da31c424584f30e4a118c2958603098a12fc83f52d788622bbc5768c710b6a19cc392840f227e186a96ad2b918d94b4e2da840ea5a309a42da8f92a59f4ae463252cd8af2193c24d52c38bf61eb442592c304c14b2e2bc864f09311f6621991288f5302bc1ac87a5102a24b23a1c7ad23a906e625587a910da1f6426a87430ad613a40dc52c989de0d6442d881b12594b1e079912aa58b12e442584cf1df94b0e31691eea583099c0c1808ea57f3bc443a87d6a0af1b1c1824f0789e2415c783501982aa021c4a987c908a6406295ec07b008e3be60188f2a94e30724051862988ae052206fcfff005e01bc06f893a88eb13c40d8814f08ea434404080070f821f0c4298ef910be150c3148e8a910f05546ca47f78fee221a52ac0291ec1290e5388a430452295295dc69b0e690336015816305e2033295cc04711594856278815706b217ec90a8f8e845f0bc41174be184d22f823bdc16d05e21dec043511984ce4462580cb5f16ba0ca20efc48b03bd20265808aff06511f8e3f18808995b15d42b38caca46748cc03a4d8982aa3622947c169251d4ade3278e44a56b2fc45f9832892931a444a44d399de22172423c84702b605cc69c52b38c0a1d6293ec2690cee49f2951c149028605e41b352558e624952944c54b09bd1cbe39492548e3f1c7c3974e4b8aea392a6aec16102d23572682d175010533ee13a82ce983b4a249518c1c99e733cc67d81671a094ac609c92af88a609928f9c03b20c939960d68e6523e50e261c48148a55b0bc408848a7809a10fc45352ab86460c4409252a99a7e15e46b4405d8456001402e80cca54f1c942c58f08a54b1e0c8e652a3a51205b461d529f86224a7a950c1ad01351d3e0d6874ea53f0c3c157529da07238fa744c33b00763a22839c4c90a621c74839529b889a099294cc80504554a5e12b867304d224a2396c2690c461cb41ad490b89e606344854cf382d205cc6794f698e1a3da2445cfa506ce222c302861aa24b09a4892529588ba14c2949c46b1a510efe1df82d691ab129494585871d2623542cf4e89848a026404b80ef07763a22948c70d0a393ede2bd8fb6a51f053c6d34a899ba605746be4a878ce640da542ca8715121dc45424f938ce63e4a946c1b7103147c61a98124a10716ec8f84ce182c2059c6704d799af237f214ec4730912420a14cc29905394a2e36d86d70be948be21f922e853b) (ReplayFast.packedGroup 6 0x4ae4003810f15da0334283807b05ce0ba40758053003a00dc34986a3099a2f4c29bc43925a5033629b80cc8a8304345a940cd8a8201ec17382e901d6014c00e803716b62c745f28161021a3f1c89387c5000a1f840668ba725a22faa2a0c0eb0d460c6c21891cf09be14de03d82e705d203ac029801d006e2c545a98bc51d9e13cc43f87c317b6217c23592cb17a62f8c968857d0e4a14bc772819c81d703ac7198433175503ae95c8aed00f614dc01b8f2b00722eac58a80e988ce00dc17182e9004245342a080e901d604240a590608a83131c5e24537975638cc01f853715fa419459087b48a6f44a45a944d78e623baa087cb95000e043c7d9800b172a43ec5e9447585ca0b8c56f8ae303730bc41ac89c2821f01ec24782e705ca0ba40dc8cd917da043c29b8bb2837301ec17382e908ea06a429b92b9091e0c3418d82e50ffa135c0878b69037204845a6810d12ce0d643ef8b98837300cc0dc44d7891e1ff418c8317061a0c6c5bf8bb90866135c019854089af1ff45dc803f25720c3418d82e502422d84086906512ce1edc1ac87ef175240548c184d688eb0c6418b830d063611d45f6848b0146002c87d92b48a8343ec6ea44759cb6123c0878bb30916028c00581b9a1f62ed2003cb95091e0c5c18d85350372079c38080071eda396c26b889708ea06c45be810f16d1135e5f3810f175d11d672d87fd25720c3418d812112ba04344044007862e0c6c29a81e7257201ec24782e705d22dc40038ad508ea1ff46fc8053003e007223ac14f09e206c42b7846925720a7c2468f4715ca11d426b86490e7e150c824888089af102c2fc924b1fe911d63308af2800f2c5427881b10ade11a4010847521a2053c00380b501663f1c3e087c70f8639cc4298ef30ffe217c77685410a861bcc101838d1d160eb43b887450866232443784d68e0301ec17382e90e02376c78a4df98ade2bd423a8ad49bb7123c18b831b0a6a079c3808ddb25722bb420b8469086620d48a6885d1643212c5904ddb80663db472d90fb176a37560878bf08ffb4ae457a810f15c91c0695c8aed25720c6c1868121062e14d40f3848f0ffa382c7b68e5b106a217c43087ef0f721c04404cb61021e2d32380d0650e0200fc5b447fda57215bc23488090ffa217c440838d086210cc6ed81b11bf22bfa404c319062e0c3418d87c30fde3824404870115f906e62b78b95257237545e281b9106a217c43088670f861ee44008f191c1238cc7e58afd20ca3a1401f81a91cb62c3a7e5ce3300f6411401a8319062e0c3418d8f2b007241945804f19972a37545e281b9106a217c3e192b91e322bcc9288ad5006643ea78ccb951baa2f140dc883510ba212c234914d1e32490c590c48f161e2c8408788fb164616ec78fc29f091a180433086469e3301ec17382e900a600740198b14837301ec17382e9037238cc2198f159756014c76ec037003906e695c830d063604840dc8e0b1c674ae45764e0b85c610cc7058b4d021a02344b2826705e22e62705c07b05ce0ba429bc053006a00720dcc4310ade11a495c8df915aa2bf42198165021a2c3c8e784cf037214da704cecf22a22b726fcd2b915da05a4218856f08d23f1c21987c10f8e214c3ff8ddb0352396c5d54ddb922a3a1426791cf1699375695c82e505d2060427c8a35029206140d48b1516a6052c2b7802701021f1c3ff8201021a2bb26ddc0271e3d366e17382e9200d35f60c28a349a870b9c174802f200d336627f8edc98b30dc478a888c94c713fc0a44a5994c60de452c4187830e28d2604c30d063604a256bc12901c92a7e1368088946b13e4774494d977a2f6c3298b94925f0d6c395862290d7014c243807b24ae10ac49c85cd24611fee05d836322211c6e38d879b8f3e1e6c374875106511b5642f87c31e750a261448e288c1f137c0828e5a8a6f080448a88530ff50a262b58e26837306a472d40ad851202b401990fb2232225c08784710816490c6dd8dd3037235f2144d2b9021e30fc08780ad018a0a240ff810f1b8512a627384628513043c65441ff804210cc01f847108163c640418f610f821f143e1884b0f72217c47d8efd00c6125431380f1067620b408984a90a6e1f9c43584d4821f02b4238840b021e07fc01990fb257217ec44b8c752232316492192c9186907fe08780ad03fe10c495c8289006e104a0ffc10f015a07fc23892b90c1e1b5483f885f10271f0c8ae46d588e2183c01b840b257201ec56b8ad5180e15d460585b50ce60bbc20a8bff0976130c26585fb02d6423430d8707257e422c60484e70916118a307d2b91f820a262da8c6c83ff043c96741e18052456a087c10f015a00cc87d9119112e490c0f0843308e245a442f885d1d3e07fc7018bcb1b4107fe70491d51b4d07866fe9243112e11c42058d9b1c6606e62fd92c8821f11c4307810f086645340568037018a105c95c82b1037216d43398fc1082a104c5e18bc51792130c0ff872d051506e6238860f021e10cc8a68e3708e2183c0878021015a10cc2638fc10b5e16dc0dc8ddb259a12547228565236906e60108ddb08e210cc03d838d092a2f5c5e98e031c7a15947de8167091614ac7e386f70f820784352410f8c1e02b495c8ccf006e10cc01f80c508e2105c15885b50ce63f0420a84130986132c087828b04d2449401281b910ba)) (q (ReplayFast.packedGroup 6 0x2f6a35ac28117cd0f6e409806913760b04003828117b50b0603488f110262a045c382e505c6180416087270cba0f6c03d848d1ece2a3c0d4818703ba208c3e387c30ffe217c7458be50aea05a410183d3074a04fc23143db800e2a041b7881300d20b043b087270cba0f6c31288f1170e0b9417189dd139a26ec50f86ef0d6a1c448ae88bd0f863c3c42f83bd1d1628843a68b3c87b709fc4dd42c191e22a045c3800705620c5c18682e505c6101c5bf8731030e0e940a580850f8239d41608b8107b62d0c236827f25410f6e5bf8069170e23c400382b1062e0c3420382e505c62a0439883a5029602143e1885f1d160b045f784f30912180403d8462858323c404287c310be1f1c3ff87c9104a01a44098b87000e15e41ed849b09320b041018207086211b412181a90212017c7b3807515b12dfe32d8b7f170e01a441187c310be2d8c232860110263e8a5bfcb8711e201a441187c310be2d8c233846d0f8e1ffc409800717762ebc597857907b605a47be8f6696c7126491d857917d101a64098a81170e001c32686550ca601a45fd86011f562eec2338b6317d2208c3e1885f213244b42198af896c7141c5b14a8f862e0c6c2468f670c921d340f34069800e194c5478bda80cf01a4033801c951f2a0439386010c9a2da2411d15d11e1204e5408b8701d6001c13c8a8f16fe1cc45d289171046209474f886510262e2458d4813800e2e1c13c8ba5122e204c4114ba595022dfc39887270e0e2a3c5c380eb164a2fa42ba816924a21f1c3e1887910be1464225923a96ff0c6400382b1062e0a9c32d8b7e97130984226923a96ff0c6400382b1062e0a9c3008b68951f2a0418c800705620c5c15386010c9a19545478b6316f71c9c5b44b6397d21cc45b44a8f970e03ac5478b6310be1f0c9288b14951f001c32a864d0562119c5f18319062e0a9c30082a5091a2eac18c83170d460c6c5474b63970e15d45b1849496d316d430d4b63800e0ac418c8317054a0a9c2189209175610cc84c8aec96b7446c15d4a81800e0ac4075826f15012d0613f8b40965300ec9024a8195022e7a547c5c922122a3a540c007170e0ac418b830d07fe0f544d448f181d62c52452c02d11e5135e022900c81d7229454088f1114a2604540804716b6135c046826d16520c6418b830d06362c045da8b3f01d62dea5adc1830ff92ca6452808d04da2e2a590c10d12bd2a064528b21011a09b45408b8a964300d4186831b05c60ba40ca8ad695030c6c1868121000e0c64158825b114a02341368af3048e15044af49ed88664192452c9ed000e0ac44524a7f938a27541bc89f493db001c5c382b1062e0c341ff831913da4264571825b048e29fc59682a504fe264253fc025048e260401c807900a62e642338433246a019432686530f722ea44308601091a16d4896846323ae186c28f8ba493db001c1ea800705620c64186909904b629fc2da89ec94ff0b8c4cb82291389298e2d49194800f001c5e944d780f2135a4c0c079006a3caa4b3c02108664a024aec7c122b922fe17282e923511bce5b882e505d2052427f8bea845f00ac11745a384ce068226bc02d1b35060687380cf026b10c490040eb8056168a003cb87000e2e540758181162a2cdc0a78317063604b40f1846d035a135c13480850f8239d47398097000a04d41ac8b9e89af06b44c041e18332135a0c0c0eb172a2e1c00381810de607844ae8b711d9e1f0c42f87c710f205840d480c505ca0ba43fe8149034e13fc134896716762cf43eb88bf23f9259e273816108da06dc5f285751e1222fc28c495d83520b941748afb15fe06dc0a484ff163907860f08b14917f1c1c3268fe283c306040f08b710ffb0c5c18d82e505d2050488b8ee885ab0c6418b830d06362cac7368b7e83c33b3c3e1885f0f8e21e43ff8161018a0c6418b82e505d2067c0d3826903c2052427384ff117e0abc3fe846d05aa193433b8e4b09310b561348fe307320b5245fc269091e0c5c33091670e0e1c9c6998e4b0b2a080c28c8a7f15021dc45f441e184d201f40b08ecf0f8e1ffc3e1885f0f8239d418b831b03d604fc0f088098c02457a0f0c1e10ffb0b941718b3b168215d423592cb04062d0c1e987018e4e0e8a379c007170e03ac0c0831706360b941748b7109f205240d481eb21662c5476787c11cea2cdc0f0c46d01360a3c5ed418185ca0784379818116e11bce17282e915fa2ca45a2846d00fa28d427c814b029206a404287c11cea206404d8b4d051e3f645b041e183c22d4c26ec431006e13720f0c6f30e022b645948b2b16762bec03e8d43165e119c0f047018e022f1445f838a8e0311b41728ad515fe2bf458d807d07163be442e80391cea42f404b8b1d0352398a379c701178a11b417283df229a1bca380cb2b16762bec8a6846b08d22d048598b3c8de72bfc57e81a9036e398c58e40eb800e2e1c5ca80eb021f10c485440eb84d603ac236846b1682180480f40eba30e2bb459b83190636461c01a80791e56016401c826b011e03ac7bd900f217a02640d4810f0f7221841c586f3030a2de4279828f1fb22df2379c2e505d22ddc5318be4821f00d403c8f2b007209ac047906516a605f45b840eb806a01e479580390fa239d43dc885d20ca0e2c5e2819716a5001e0038b86819b052c0b78155171228d45b14007972a) (ReplayFast.packedGroup 6 0x4da1c3c359126100261ac802b015e113c0048396866b091c19a438388da3d4a017c02f1d510d5e2448f72866b00ec1c942e78b762ce216dc18f23e906e617889cc830f01ec17382e9249103ce0bd8a3481d318048b0406997a601a404880e9091e0c6418d82e505c6426407982b10b6a044420980591e56118480f82690516061c16488df11ba0dc4470418781d201a484c809106320c6c17185b5022201644758f2a81e72bb401d8319061a096c0c381b90632024418b82a5161209fc079418786320c6c048818713010b06057895081d7275c4e3837113c901a60348b3701d20b9c174807b257a007401c8bd301d62bb40dcc49307b641c2090c12116d103ae18692bd0632096c17382e900f600740298039000e0b8c0758ad5161e2c242198025048e102c233806513261edc3da87b91096218420e84cf03722bf48dc8b1b106a48d424a91cb163a19542b28b2303aa15743a68b2483730bc458683a705822bfa075c30d0632096c00382e505c62114479818903720cd412382db132626540758b9885b7102c21982da866b11d456e41b9971e2d240dc8b6485b7009417282e31326265403287b701d62d2c5b382c1815e1e8a075c2f106b22d12034c0e901d62f4c8228b1505ce0ba403d801d00a600e42da841308622eac01480830f82212c3e487ad08ce107c8d385bb1e3e01a2075c0e9167e411457d82e705d200a404187c710f203ac59682db003a426416042db85ca01f47778b2a85830c6418d818780b204462da8439082503ae00382e505c60442074c0eb01d22cda088c26907e20b041d183a116761c1c39381791686404c59540f3848e2642074c03101d603a4079811115e600ec18c831b062e0c3401b8b0108da007c00580830f821f0c1c38e751096217c147809717e206a443f8bb5081610cc8e287a1092a14ec05786f2822300c400f800b000e044413c827f051e061c33982d584d246020c3c5b508da001c5cb8ae10106180443f865b205600ec3e18b691722217c1cf8433092a15947e8411180620c6418b830d05c604442da902b04d2096c1528186822300c400f831706320abc18682e30b6a044412d81879322101c4d7411184d2407c2fc903281e700d458a40e9806a2c540758b37022211b400f80830f8239d43e287b90f921eb401b800b000e07bc16d80e915a639b45b0887f169a10cc8cf8e891f7503a65cf801f01061f2440582f1045604440758bd3003e1dec0b682f108da00ec04187c11cea025c0d487c50fc2212c3e487ad0016001c079818701d2231a0c3c69d062e0c6c1748bab0a6e10e425d80d3015e0b54951845709fe40bc21440f38f9220f400f800b000e07bc16d860110fe196c5b48707239a2eac23687c11cea3d4c3e1885f10961f1401d840b0866231c47d87a52386471436980f30f061022088c0eb006e00c401a801f00160b6c56a8af315b22b4456e8ae305e205b404187c90f82202c3d6883d1cea061c30086ef056219843bd822b0b52186c38381110706473456f8357066a4024578887f15ca3a0440c823103862032377c2e304de26920c3cad91cda2bd2075c03101d62bcc018803515aa001c005801f006e2b740c38ae122ba1f243d68e8f15ea1bbc1378ae30ef616a481546ef8c0200d40188ad5000e002c00f803715ba061c570830d0632096c17183a715be45040aa85b50cb62da4393839f15f2195452143a785ca0ba40e4817902810b0617282e30e62064c1d341879f662bd489c81870bf62bc456f847521c609a446c40eb806e03ac5a941218e4e09ba075cbd3001600d4075803106320c340908b231f66096c584824705820b8c1378b0d05e22a0a160c0350c020b04123801f001648d443f8b0e8583193432a8b7b1649048600382c102411ad640882bc8583189418b830d0632061c57f81b9161a09a412d82a71612091c140899083730b9417181b8830f0b941748a70824344e434e8625062e1d7c58e82e505c6061c4d289ad16120bc43a08b0d164a0fc438040eb803e020c3e287b901d604841608bab100e0f6e1238b94858310e4075800b000e1a8c18d91cf09be48dc0058319062e21fc153412181d6007c04187c9104a002c003848f086210cc5ca8bab0242091c43f9237129a40d2075c00b000e44e4075843108660482139c56711d90486351831b1756137c8e740eb800e002c89c8fb30d460c6c075848709be10e421440eb9756007c4428f6101061f0442587c90f5a03a647d8069a50a2f6a003c319062e0c3418d8007056201a4075807b17164af457980e91e5600dc12d8b010242091c59040e980d203ac95e8af3171623c401c8053176a10cc89480e916b9061e1588319061a091c12d898e81d72cdc003827f01d6001c158806906320c5c1528273134501a600382e3102601a416088230f9220940c383db057a26ec4d189af0c2a101e11489b687b70a045a0418790461f0c42f82c100d223c44098a81170e001c1588317061a0b9417183db080e22f435a83a50dde061c0cc8917093215e41408bfa922f112c23584671ace2ee45be903112a51bbe1ed88230f86217c1608069170e1bbc5b146b5917a208c3e1885f0f8e21e4160806911e22a045c380070e0e1cc45b18e7b0d6922f600388230f921eb441282c1170e245c8678bfa87b719bc1ed4711891613cc23146ef88d6))) (q (q (ReplayFast.packedGroup 6 0x227444888af0b821a1437041338266262a14acacd078e0efa0c5c39513fa02c41ae89d105ba00cc9218eb5112e0ac40c4848f0cfe1dcc50f84a1094a11f424081e51316062c50b85e50baa267c50c832f04660a544df82c513ea0ec42c987610f16289c31586d30cb2170c44e84190fb6281407684e2852b09e435e82d68317120423e81e5131619fc50f82dd056208a44cf82c3059217744df89f514320ebc19686d3046a18b40c58893103e20cc14a81bb0366070c6bd439581620d744e885eb0bc6267c1148a16869703744b741e388fa490c01980b1159a27840458eb5031201e450f82fb094216041a589f503c6381c3b8877f144e288c2a686fd0bd61d6431f82d686970b1416483950696100c4df899f13a225bc195834d046203bc51186cf0d5e0eda0f1c37113a203741ae896f144607cc3bf8a7c8267490c019836f159a2784045818900f20e844fa837113a2035c1ae854f1446079c0f181330da2014404f870105ae0d0c53d868b1da51c064fa86810cda29f44088781144e46ec50746d188fa3ad403c801d1d7208ec163822705f616942a384628a9f0b8c1898323064e040c769868f0e010e8616f8eb505620dbc03c82cd058a0b244df899f04620ed4106810317ce399c0f2839b8b020bea106ca1f03ce078c17d80910b02153c2a5839b041a289c502832b12de1b4431783a0826714d41b7837107b2274407180dd06ba28044b78a2303fa04cc50788ab0a9e3c3c2a48a2697cf0dbc189831b06460c9c08184030e0227d43478371066f3b4c4e84195832a0cda18ec31d061e096a19ac025066912f680184bc956f400c30e49ad88da26b41c54a9d88fa160c0ea81df014e128c54e8ab71e9d2f8e010902312892f060e48f44977700dc2d68412977300dc0884bb5888a39fa5d7d0851ce2470248ac16f1b751fde80a87f712292ea601f8afc974f45f422e820e974b15ec5ccc47d09392e5e2e3813c824f0a8c0934b918a0614047ea433784da0cda5c7cfef1ee2097a587c57102ba476a55bc69b09f618f42af4a9d8ab6157427e863c8b8719642e1889111392a668d5865889cb1a6434d84e50646174254bc343023529f61ac8d7e94f70b8c1a1832894f30f3c81f49259f5e380a48bc6af1dae440221dc43b152e29ec29f8a9c887710ec53c853914f910ee29d853d15310136026843b006240740388ecb0bb249c2460c38d226242f220ec40b007e10cc492429d853a32e48a2841d0fa240f214ec4331e761f0414e8ab6883b10cc3dc8b0f0866119c01f884f083a451465c8f3b053b133c21984670f821f0c73a885f122e206446084951c0a06a432685650a76380431d829c971742647014b89804a091c7484b81806210ec026807296ff05a40b08d5095631db45584b7d84d23e4a5bdc1ef21c115de6a0857696df05f45b74b67881641f21e4c0bb079103360b080cc96cb13ec86948e788fa239a3aac6772249075e0eb875496c7122483644b589163fea080c10109692d860348bc096bb00ac3d048e989e623a219ad03d1d360cd25a6c2470f4d0a1e23d9221005a0a1c2ed922e9697130c7ea4b498392396a5a1c27f2065271e23389c71e092d06022874d09122cfe324864304f216ec77f4b2d8b060bea592c4891e592c8e0238f27212526b642f89ad10b92c86012824700c92c7601a811096371fe40e24335866a091c218910b04592c3e12391a080af10e402b4b0d80424a02584cfb3014a452a580c87f0016044257fc4bb0a6d2bf623384332269252e23f894a95f711247494af9921e0a9257ac643121e3ed2579c0350a1d2bc6142905495cb116430d4ae38d3e1a3c2664ae188861e4a56fc4c7006e479a56ec4431da12b6623c910495ab149449d4ad3884e015602a902e9577112433d925e956f212c8e2463d8c7a0f3c3ac4ab58dde0a9a495c92b15762ad45698ab695771da43b8876515752b4e3bf876d15a52ade3b48763156d2b4e3bb8ace95631d8c3b58ab095a305948614abd838240547388818951f00ec0328a839d1242b2540d0e50f9d29c6785816921da21f400087cb229d1fee28187fa9487058476f8ece947306147ff4a378e4a4242431c1b70ace13a428b887510fa21e473a880110c6026c10182b723f9023e8eb808f0c3214c251ad1d70c3628ae25d908093cb12b421446f9a04e1be242bc4ff00fa215a4ebc26d1525271e3298e7510ba48ea4d6c7ef1cea39924c9d13f08c5254e241804d0856176403849178f9e213442f8916929b1114108490b898e242a498c44511d5245e94391ac91e3065476248eb88fa47b2470c1dd0abd237e2c28fe491bb01e449d88d99f32458245ec15d1f8d2216329846b09311f5e10183750fad0ede1db91d88f2b1afc87b46bd869a1af43ca86ea904728ac51c8377146d204e4098823155e1dc456348238ede1e0c55e48138efe1df43b48ab281f703e407d80a282b332ec6468159193520364068e3b0ace38ba408c76d0ec627d2406c5690ada389a258ce411c5215cc71a413d8c06169a06cc0ff027a0364258477ba0a2381a380c227235e0ca2377ceb9079a028a2a6c54d0a8a118a2bbc4871fc115c60ae8080892710cc233914c88eb15dc2b8436d80760db2230c6bf0dd5101e4cd8997056e26421edc81b04c90e9e89188fa874303c440e439380a6121c21541378fde) (ReplayFast.packedGroup 6 0x1fcc4a88911016a07cc5fb8bf917ea31f472b832924460cac2de85bf054107ce1cd8e3c817301e405c81f3035206b4114870d0236029c72d82c71c4a0e6c70f411b9a4e046c69642299c36396c69140b986b2139c2778e1b017247843b986810cda0b1c1668e4f1c9a45b41ec8d23051e2a820f9c35900f204e43fa87ad125a097c13282790bf207cc70d8e491c9a02e433686490a8a128a0f9c70d041a07cc71e420d8d0219b472b41f3873639120f6c1e3006643ec44b92430116052c04f81890162373406e91b10fde22043fa87ad09e206c41ac89251c6e39142b581ed04ca1cfc226854283db1a04496825f04ca390c13c85f90c910376240847d01ba07cc0f681ad1a4d07ce6d481b719e1037623d848108fe11940f98d911b5a33c42fd80dc83e7120423e847f06b207b47248e511a4e3fbc7b88e6c83db0d6423f91b10fea1eb41c241e3806602c40c5d0fb1c0504ce763893a8263132c8eb412f8b42089a094c69f0d32141208dc681073503be113869f0d32169493b40e38902118a06ec28f09ad02e623d8462813f490c0198eb5112e02c487d82b10312031403c80dd0e723b343b08681013e038c08d873b0dea02e450e8a210dee1e3423e8481141627740f289870a7a0d747008371139902e615887390ec2046c39d868101de0b0c05c411b8d861aec09889df142a041e196812881731ce437a86ed01720eb41d789b081731d84247810701da02e45124107820e04cc4de85dd1371041e51285dd143503be1e987390d021d8415882d7020e04c439d80ef075a046c1ae812e8237273c37b811b06220c3c75141318d761b1c4e741078e721d8419681070e761b0c35d89df142a04a644683711db607b2083c73901de0dc470140ef8dea1bb434c8761091e277c4f1878d0dee0ecc252847f2052276c076c62b0251038e04f83d3112e02c401990fb0e721a043b092431d9a0ac424780c500f21b7c07182d7020e03bc0768995220222cc44f86590c4a08a44ec86c30ee61cec34c8e61088617d2077c0c51d9a041c19c80ef075a0ecc4e189e30d8e1bd439d40ef8e721d8424780ef025e1cec34886a70d1e1b84459889f0cb2189430581310946118c2c085048263189423e847b14f2398472c412f891e1a6437686f50dee274c23f847b0252398431589ca820f1ce43b089dd01da2734077c6c702361cec188830f1d461bda076c33901d9038e04f8339112e02c401990fb0e721a043b092431d9a0ac40628a9701c627744e680ed8d5e3162071c0b1152e00cc75a82c3013e0ce444b90fb0e721a043b092431d9a0ac424780c501c61e1c37a84a50e76177c35386e1116e1ec4076888d135e0e544e540ed93620e544ed40e38672038c076891706e2278c31789b081db26bc31789d281c7196444e889b115e3c3c37091010d0626bc1de89d2813f225c058803321f61ce434087611d6a0ac4247809f05860b2454b89b313e2271407189f3066644041ca88b313de227c32c862f13ee1e1c2ef84a481c71ce405cc78d0bd6129204fc897016200cc87d87390d02490c7668eb5091e02e404f832b067a0cbc08d89cf0f1e271205cc7390ec20ac44cb899b132a1e2416289a113220ee40c5409f912e02c401990fb0e721a043b092431d9a022c1588189091e01e407689f113aa0b5c07789f301c622ac4598f0f113e027c32c8787079e189417d9040813f27c43b0848f13ee1e741dc86f10b0204a431589ef047a152408389e90a7e26140f283cd013e02e400e410792720074212810709c5038e88086e1138a1ab407189e681df27c439c8761091e1e143c689f705f6128c4f58dc508fe120423d869903ca39844c289ef026218ac07740ed912e02c401990fb0e721a043b092431d9a3ad40c48789058a1e44097878f07f20bec251847f090207940768a1d131228944de8a0d0c5e14f46948dab035a375a076c2fb24860624251848103ca03b44d88983136a26bc4e08131118a4402076c2b1091e03b44f189dd138618bc54c910081db08c417d92430312128c24081e50562123c16f83b501da282c4c38a21026223244578a8d237a25b476389fe81db0ed416f823101da062e37881338c5e04a63a280ef8cb2227c46540ed8d9e26344e99101115622cc3d9880f01da03bc125897100b604a206ec03324863ad444b80b1056206240c58a230cfe287c09980dd0ec21da43bf877d144e27d45078f25078a0b1416489e1080626fc4cf82df076a0c4c11883a082670ce419e89f50592267a06ec67f143e1dcc0c58a230d9e00cc04592431d6a02c41588189091e0ec445588b3113e196431280dd13ea0b1416489bf133e0a541ca862f0462278450c8a2705be0ed41e287b301da08344c581e301ea1d7c2728a0481bb0ac4247867f143e00cc045818b14460ec4459889f0cb222dc3d8880f11561b3c75a80b101ba2864316862b137e289c1618f25133e278411982df111a0eb43d9824b13a20f84085834a81bb0ac4247867f143e00cc045818b14460ec4459889f0cb2189445b87b10ee6490c75a80b1049e26fc1618e61052a1a3c4f0888d075a27441ee83e101ba3b4c4b7830f03e604ca127c3d30c4a287c15882790c5e0b5c513824f04aa3c942e889e10d1e223419b43b18dc2440435689d101c628021cac2350c5a0e521d0c20d1316078c2c943958cb2)) (q (ReplayFast.packedGroup 6 0x380c5808e0486771f143dc87c11cea02dc700914d1b6e00845d08b9d018a169468181d51cb604068a68db7016e38040ea848b09a2159419d81010ab5134605b8e01229a36dc0108915092a353c42f81750f8615c46c341019bea008426781011eca21343e180810ae2052c0a18d86867737d401f840b00b60a7405b8e010042139c27f8d87117a05743e087c50f86231c425882d0f72217c7b291ef100e018c24a85e501e2189c1199156816f45346db802117422e742b38835122a217c42e88610f8639d442587b90ae216946c38d03169237d4205803f15fa3d94403833b09a2134c08987e7016e1e8a2f5c5651081154625985510a09179601f8467117a05748a687c10f86231c6db884b10be1954329841f106a381c70285bb167238022f1d199238113268e081c109e202bc09bc1370f9d130622e84c90981177e37781e68bab443404145c38d6a3a3a092c03b233e1f3474e40f781ee0492290c5250a4214a47ca45bf8c02198478e45a3811a168c7ff45a588da2a3a2a0c44308250efe01b841516ca0efa238c4890cba3dca1e6c3cd221d116e35f88d2868f1b041a3830287731aac371431783da3bd430f42e588d6193c484424b811a44bc7ff420b833647d208cc119009601246ba411980de01c41288118829f11b42358c8681db1c1c81240cd8bf611c442d405980be092a017cb950a26128c02c92b90062033426b84450ee61284768841108fa12ec0178bc501da2cbc5d98a71170503b695c84d7019a144c2228ed1094211f42518031082212ec0178bc505d20b94934831b062e07ac0a484a50aca2e1c2e188751cea03b459e8ead16f103b65388b36805f144c2528565005e052c5e68bc509d20c1a066c4d70062144c22287730822144c3498319061a1a8c12b88d50999016657684d7172a110c2d284a30a260c6418d82e505d203342528773165a1284934858900b2116c795803701da051c105814881db178c5e68b3717562d4c55e8b70819b30245c38b950946135c2d28443019a0c6c18b85bf03d603b42ea40cd829605a4066814f0ffa2ddc7688b4481db0c6c5ca84d70b4a0c5c25185bf03d6110c28982e505d2159424e846508ae052407691510ad61f0459e8b791cea403a076c51309ae2e542218565093a116c2d28319063611ec02c8f2b006e0ba41728317094616fc0f5845702921a743c9875f0d42174424785df0bc615045168a31145e28cc1dc86f10ede03b22f1cbe516762d5c5d78b768bab00a42ea85e3178a15062218ed10a81178e76a85df8bbe06dc0d88b3b117e2caa2efcb3d17ca06b445f8b788bab45443e08e75179a1fa459b45c382d20b941748f0b0a2e139c277814916f116fe221851306320c6c23e8ba5093a15942c085c300b21a4c18686eb00522e1c59b8bab178a16fc85d854116e200dc03e8f2a8b871a4c18686eb0aca2e1c59b8bc50b7e15045dc8bd28b7f00ec29a851302d245443e287c70f721ffc04f8201048606a40d685f70b6a1bca2d2c5130b43110c74b454f89d2159c81245498e0e3d622a3c10d05e22592251cb150d261a8c01a89810a8e1524027808b0a9e128c29284cc8947144c18c831b094a128c222848100b1153e22184108a9300d487d8b608a8f00d475a826b0a261dcc5b0454584f239aa29fc48b0afe07547a4453d9cda39bc81c452d8052487c041451389ae19c45e944e588864612271c03b048e0a1423c923e805f0b8c174802e89af01a45de44bd886e3afa258ce6f236d10968538f75088a2b5220cc18f1ffd0f767ff83dd0119100e0c9821e87c310cc01091a687bb063c13843c793a20dc44f043c590fe002c21c900b0c12104420984ad1fa90b7e01d846d01062c3416f9070877f16e425e43bda52a496a1dbc3c50eb5054e3f581531942324c0a68caa876b122c02843b38d2e13321d8ce750fb9054e0a98ee11915054e0b2815319110eb69478a88874311dc816439b864a3f5a028c05101450e565bd8dc8870b37740b9815f19310d2e40684b0865f1a042514159865e0564423816f1b1105661978158867b02b461e43399cba17da19bc6d70db21e5a197c32f066e32240af8c92866f055c77b432f82da211a196c32d065e299429f8a6e865f14f429d8a68865b28fc51e853914810bee02891be853b340c6fa829d18a90b7e3e287b90f8239d40108a82859b45f43da404d92a60132163c60908c5023e2798079032e3f04263808f0a5a45dc2be86f71f7d0b1673b90bc852f189c8f74295921e4592127c04508e62cfa125d15102d23e5a118c1b715b103ee2468047014a01bc03886ef01f6494a114c46b08ce11b47028df504a6340a106c439072507ce0ae808483db1bf43ab41e38cbe12720d7c43718b906ae03d848d1d5504e62218e9282371c945b440dd8aea448489640b98ea20f342af40b19e2e35dc2898cee813f0094030404f806643ec9218da1006643ec44b92430116052c04f81e3031202c475a8dcd01ba07b405c804f1c6d040e737825e81c717ec879404f86b201e438684ef0e1e1c2402781390fea1fc43d6884f125a097c132820d04f217e4250843101c6046c4a285bb0c8e395c1cd8e5081c7128c05380e31cce040c2a381e71ca222e4729404f86b206a40d681ab035e046c95c80a701463db413c82c705360a5c027825f0942205440b8431109e) (ReplayFast.packedGroup 6 0x154c2ec8ecb170107ae2778f2e81ab065c85584f901a903e61c985c710d503967ce851481ab02ec01990db02860f240f5866d01f2425417f80e481a3035400180d08f6301142398b73000642ea3cecfc50e8d1e6e4ee897d06ee27321e5c3cb01d220aa3ccc52910451e163c282aa8f2f10cc5c4479191f649fc79d473b82d21cea3c7cdcd1c7a06dc68e4233846617023c5cc6d0f1337340868d648f0f1bd435d903a8db31b5c36c87988dcf1b9c35246b38c0a1aca349c1930d2507de13481f6819b102c066432f89020cba0d7c445035d1e069608b3483c711fc0f146a9844237722a9c4450d5112ce25985528ef749943cd40c79cd2031a3bbc47316810176000805c8ea31214939459fa516167a3a3c46b259505460128150817f03cc05f43b990aa16aa19fc33f07711d1623980450e7706dc85c45d19cea212c943423984721742389c24708391c3e142908e858f13f4163428996f60a22384ca5906e20df452e470182da4962379c69125751af62b9929082e305c435e816702d6058c64946f19356263c15a89a28dc70e7c37142c5858a3b3a375c43920151b8e29490208dc30f4c32682b9080d05c669d86bd191605c465546bd8dc22dfc35e8cba8dc334ec652437b89fe122c47043099bd60bde96a8d1c819303241bd82f71052209c3d788430612044a36fc10525111b46279852e8d87091c01d846d248102a643480a88d830d3423046bf9e22411a35ec16502d632321ebc6010cb6190a15fc3d7057d1ad63378ebc8d6719bc38b861a8d5f0de452246a98062104204ec0af01391a6647f81aa898307544ab43bd8e62496c26083bc8d0311b4682433b867605543408c308d27162c35946818d261a04443436186c20e92340c16d02aa05846bb86810d323682353c4470a3d1a6694b82208d031a6484c868102c205546bb816d02961aa435385650afe36bc6d4865508d21ab68ba915c8d53162c353cd8716ea2dc434e46a187ea237a34ec031088e465420885af0b6e12fc7de871f0a5d1a660aa8d828d2705540b78d9d067605840aa8d77004e1a4c618890d1b1611142c491851eee33bc23f808315e2368a349c16102aa35dc19d8c311b06162422282f88a67115c93744e58ce2129219dc16102aa35dc3408533067616242728cee86770cec4434533867605546ca868102c205546bb80270a6600ec29e8da3012a419c6c1453388623ddc23f853d1b4513de36e86db084d13d647f862087c319c423d843d09390cee340816102aa35dc0b6833b02c205546bb83e10a66162c27b8da487c305540a5802702c235dc34984f508720f846c5453396e22dd43268da10e6214cc89f8b6889eb45743e287c30f72217c34c84f51b1608a401f8d8300c60fc48f144f596e22dd400b84f48d3315942bf849508d2367a349c16102aa35dc0a5843108662dd45b88d8b002e13d42b2857f0b16367c6d2846922ba1f0c42f849909ef19546d092d11b0513d629787311b41005e27a84f71faa103c262845708ba3ef42e385a7002e10aa347d227012d1a165638ac90eee2aca341cfbd1f0d1a060aa816f1b3919b6189830f03d5196639883bc824b091c01281248c7f119c219912c8aa7154c8f4462f887212fc20743c3878607aa316c3af0e8d17d67bc81c9002a02822f2c26b0111169627f814288bf159c274845e8a3f199c12b8fcf0231088614e82210a3e340c2b8c67f0b41147e29e81391c09134e23c8e9889a312ec389429d9bfa02dc110cb8b18a9062e13f908e809b00c402640b7816e32e401a822103163772110c2211bfe0cec6db8575004a091c14e84d31bea119c01f84332436125214ec247004a02dc65c9235053a37d219dc0b719723ffc0bb8d8703120cec6a780af004602dc65c808d1bba091c05b8cb9006a09c4088841d1be90cee05b8f9b1971088611080b719720a7658e8e02844302dc65c803500b6123c6fa829d007e10cc79f82211c0a02b46ee8025048e019482987b6844302dc65c8e030b6a180432d81ab23ae147c30d40b7816e01fc02d82211b6e0cec7d88d4f02463b3c0b0810d0f86217c2688ddd09a6256c4b08e8b12da067413b8e010c1a215a268c2211b6e02dc19d8fb11a9e3b3c3e1885f0f8239d4086805b024610e45d18b9f09a24824702846b2596380c70385b50a6e19cc2add13f20a113466db807f1a0600ec85e903912c2233c7008e0501d209d219dc2211b6e02dc02d848f1bea0cec3ec82b11a9e1aa47684221816e016c2478ba3173e08846fa829d08660cec158906b1c0a380c2da86730d5227ec207864f227e1dea19dcdf51bba08a62199062844308a46ee84d3048e457475b87c90f821f143e18279104a39d43dc885f1e960f4c8b68d0308da00ec04b84990442027a114c0b717462e7c70181110a6e2c04339800b001a44fc7028f6f0a7a121c68140b79c060cec1148d4f1bfe02dc2198df51e761f0473a8537160212ec7028273207238048ee8d02867737fc1148d4f02de01fc02d8db7034e048c8574229816e10cc6fa8bb91c05040601b8ff91722104a05bc2291bfe008403f914d1b6e13442b285731c0e04042b88ddd016e361c45e87c1067639cc6a781a5202a06a42ad40b7a29a36dc05b8e0109a215cc7038101127a2d24702853d1a0515c62698f608203016c080829c8ab70ff410f44d38ca6))))) (q (q (q (ReplayFast.packedGroup 6 0x1fec45584e9036e4a3443187d302ca05ac44188671c06150c39f863f0db60c8419282a5041118fe31f8d649157001c22391950ff624ec25d89c7115600ac0b285a90aea40f43e787d510ee145c22990ca915746542db844712760ac443388879aca130c5eb90c91c79219e5f98d6f02fa18fc7af47fb8aea24ec25d8da10bb33ab487590c488bf119c22f923a80d738dc0f8848f0d3215d468e84471276465401680471f1201bc06f85d900d627e42c881df12b118fe26187fb1fa90b5e3f18e0283e31a6471b82d703e231b21efc1831ffd07c631f885d1cea3a0442588fb046a1b4c21984671eca21843dc885f10ee0f7c0d981b5008a23042ba840b004a467c85682e1049207c486642d78d3238dc16b8c6c907312ec86242d7807e10cc31f88610f72219c4008575091e221c0128065048637ac68e80ad1c863ffc333829f1eda052c91282d68f0f02b463d46319c9a02b4691410fa132043a255c38f05a1043e08784ab208a1a643188c050c0219cc219803f0c7e2174430884b0f7223ec2dd8f1f004a019464082430b6a45045b488230bde09a43c34631980a123c31f885d1cea334405690ff190112ae08790451995107624486f711250e061358630821f1a640878381083a4264457441da1321a6432d860108ce00d42da914116d2105475f826d0e0e12ec21887dd02d603721c0c10f1996426430086990cb62da42da91410e0e3afc136843108ce2f1c6f38bc318d21f740128797048e0f543db87bd0f6a10744028839104a212c115838105763d9417882ed04fa09ec25592c6821f1a64455810f213222ac457ccb1110e3012087d099021e1a642ba8467225a217c43088770f7222bc62680350b6a00fc83284151a8e12ec86292431b0522be42f8e9f0d32221c7478c6e915742646f38e3918d2227e32985c2827b171409e489b87aa3ee2449c489234a3a94231488d821a2ea2443c63f0f7f1efc3cb40fb805a03ea435ce8f181921a663b8653189d216e398861a90ab122423380831e421f042b28ba6909f25fc82b8974908f011425848438dee14121c4c4ff07121692420d20b2465204632d81ab11fe2042099c257088e04cc03a483184f22c9234cc69921323732403d19920bd040e13f81028fc70bc47ff814b04ae111c8ca8075127616a408484bb045e1f8c0684777898a16dc8eb410386b2040c84b46b380561e8a22fd05b10b90cf6300865d0eed0a4e8088fee84970a4c247824b25720cf47d9800b21f63112125c0070d661a6422f81e70495117e01a845f11e6373222fc6b30d32023422f883104e1117e04682710d661a647ff814b20b206a48b982791aee06ac273845f1b6e0d645c7445f9b720d644034327886212ec22f41e7a41a12347a1905900f203a40f38327052920c682c81ab027e429a403cf7f04bd1ace7ff86b303361a64046909904e11ace3598807213236fa403c6b31b82373c40390991b65201e2058fff011a42646e982712316060c40346b3806a37041498c39188e30f46228c410502194c20588f31876462c15f83db09d231246bb8c430b6a19bc66c86b321be26ea413c35910be21744028839238e08ac159837e8d330a4c61f45e7a27e155e337905089730a7c33385af0b6e179c79982091f7a3e1416b860909722c242ab83b6852b18040d5865b091a01e4074869911fe171430d9051052a0f5a1edc5fb09de0d641ed80cc8ffb009401f840b10ba0b8442e859d10961b4c47d46418db649b2318d2191f65156e1338a928527373414980250ab636f401f8467086619cc3fe86011e3a18c42da914316d241443838f3b1ec241c479087c9101620f49548f231ba20884952822e8c63210465445c18c0219cc2468f1f234a171434c42939b9a21042ad8dbd007e10cc33985b50ffa18948a0860104d22da41498cf90b8218c44138f3b20e21f041218823041e19043c385ee904f32b465547fd9b7a00fc3fe8cf90962373a318c02508ce10cc79091c3160a2c0c2ce8caa8b83119c21984890eee083c3e0885d1e7612546558573195d0a4e23384331e3e16ec47d884d109e1f0c4308f3b092a32ac65685731df632ba148c53b1ec9093601284670866102c42f885d1cea212c2e88e81103223ec7b29235052218c414980f5049220c412688268b3b009401f84670866102c42f885d10c239d442587b91d02206447d8f6500ca08d41dd80f504921f6c41987f9112617042ce8831231a13bc0e248418ab641146e6482984d64502413c7db09de2c6a3fec55b0ffa373a3c8cf1f0b761e42411c03f1cea212c8db908311f5207e27990168ab737342ad8db0902309bc30e455b9b7a08a46548dbd08661e5c3dc8861048e009440892352396193432a855b0c0216d48288dd08ab7001c2da855b23ad205e0b68fc68ab72e342ad8dd8902337346de88111b9236c4012846708661e5c12387b50f7248d442588610caa23ec41a84950b763ca46e884890e9a0f5a408cdbd1b9e20440129235048e36c2408c6531b61203e3df88348d331804246807b0d3241a2258c28f096239b2403c4ef1aed1ff624780ad1b790cf695c833d188d170e14082470b851fae0bd8530817702ec76e42e185c21e821a1c6cd06860c0a3f3c1c108ee057485c47dd816e3152301c60308c51f362568413006e13323d9c6c91f4d0bfe45392211202) (q (ReplayFast.packedGroup 6 0x194335840b0072484487d8e031b4e31d46b5803f004608ce057835902371e943d58453242500e60328d9d00ca08cc71b803500ca19ac233840b049a046c01c8035049a008c01f80af08161c4c13d4039989e315c60b815700560bc4413803910d2125a01cc2f100560d640d5893f09ce2b343d289c300720c1489c86910d1a141208dc035049a046c0118045015e102c19a827b8f5637743d68359255e1e9208dcc4f0236315a119c0350cd62d545ac8d49184a35ac1268d5106b2009412387970e261edc3da80b3016a201474f91c70456099413e827b05da0bcc2ff85fd0541046e015840b008a02f422987a480cb19ac08d85a302361efc6d080352422380c032807f094619ac1ed87e316be1a9c6b74065806a484470183db06b213bc158846708161ff40578397068a1fcc3db884d10be115424b84950bfa15cc32b889d112231b401f802311f608cc03247fd8cd635923dfd04502350d163f7834487bb008c2ba888c826b15d434c411b823601fc20b83dd00d5046e84c813500fe105c035811b1b0600d4277802b049a37742058c4d0d9700fc3d2468780561e92126c18f153d04d603f841700d60f7484c824d00fe105c035811b083200ac6188d87048e04d43cb424d80fe105c035824d07b90e9e36591d6849b046c03f841700d64264057846700561c4c20c83a710be125c1268c54874f02bc3f789510fb9093601580af06b2254417887f510161eb4773411b80fe105c035811b046b42641ee411b8cd6351c1ee8235049a01a43358d3709de0e9c08d91ca874f19ac23383a70f7e125c32a87970f6a212c47d85bb0cd6339c6b38b391ad10e9e03c8c290d0e00d42da860108322da420a86c50e6d09363358d37074e472c43087b90cd6093401f8c22874f19ac23383dd074e193424b88610f721a1c01f824c8d0f196c61443a78cd6358c27784670816159c41a885f10ee36d42fc85b5146909363358b21184508d63358467082e08d434c912d135a217482d8d30846b08d433590991ac908d60f7866b046a093419a8d4a849b19ac23386870ffa125c1d3885d0da639d47fe8b4704991ff633586531a8d1a1e23387fd092e19ac32687fd106a470c2b98d670cd6216c6b142358cd6308a0e2c02d11e6068404540f590323a044a291c5077608d407a81c50d0e1fe23d2c157015e0d643d287f11f1d201e0228806910735ac8c38c2490cf19ac6b04863867a37ba335c07f082e19aa42dc60109120cf41078def0f6a1e5a408c1310e6d1fee2b38d1a8e6f1224163841d0e6e171488442c789120b1a3c3c4fd08c51c4669c88348cd706240354633891645c2304c66b1cbd046e5b3885e80d71a64035808f0236001c3048ccf08ce32043198ccd0a8e450c0db8433004a451c31fc10d192118ce64090b30a8e327c8a1843321ce3242304cccf0bb31234300865b0b8206ac8d2881111fe216a08dc08f19a2211c08d4547a132301208dc08f091e333c6688c81213202b4602889f1961023e035808f0235126e0c28a2881f70434673408f811e03ec0228699047638f494687cf0fa21fbc3dc849b18da3e7c8778d64893727b444b8d648477180432d85b516d2475c2948ffe81f71a6404780070476126c68e8bd718da111c07d449b83e20e7684c8c1484771ddc01a805b0476225c7d4855b1aca048c70183050a8d08ee219839d1c7a37ac11d8796873b016c003860103e2196c8a185b516d2346c673812323ae15bc086852312d502f62ec903c811f001c34c808f00f203a4279846708162f5c6b2802b11ba1ddc2188447247a31b425f803f13da1edc3da87a3109602ac3198f64811f122403c80e917ae1ddc91e84bf006a13cc0cb90ab011e02f41ce917688bf1804828423b8f7245ba0f8c6010cb60a5424691a4823701ac08d81f1108e390a0f8c06b0236211c0f88fa9213200d44eb809118a2316c3bb914305520c14614827f245907c62198fa907a237b208dc11b03e23474247823b25721e1a11dc23b04e2066c8538c6c8477485c63641f19a3a123c72180ad113e37aa08dc1f1011a001c84c823b0cde046a202cd67015a339a1ecc5b50d690afe01f84330f2e41946a341f1a13207c415f808c847709ac308831523ad01b60168079220e122c44b80471eb60a9c7c68311047603dc03642bf84da09ac15f42d798de02b460a42bf98de3c6c63887dd057e31320f8c699011a09ac1368405007e10cc02d840b091e117c2cb91430246016c3ee81f1113e37bc6a3857907b2043451d41f185ae07c46f6445f84da09ac012805b000e00d42da914323ae0c5422f91030fba33bc67387a91a3d0c562da860d0629117e03c8710862b44fc18a832504b6223a16bc5790ade39520f8cb210f72218424d91d3004a37bc7038653048e2c846b881358f6e0bc494c410fa1d23342035c10f00d6333a099d1f10b3d01ae71b81f10d3201ac22f80450d32111c49d84bb0266241487641338d32211c09a863f088e24ec8ca8575026605943fd82d709fe18240d488190fa61ffc100810900ee37aa16bc2d71be104ce8ca85b7088e24ec00388871ade04cc6f946098b5e001c24790090912182479b87b3218d1fee6f982d7a5820b5a31fcd850266168a22fc63f08bd176613f8ea0826b15d44d681350bb118fe32689c7056202442ba8467000e111c8ca893b0976) (ReplayFast.packedGroup 6 0x9e415e8c6d05cf199c158802f04ae00c4945851e857b0af401480830f86217c17385650932193478d8ff7042e01da173c1a918da0ac401788ad17ae0f9c20188ad04ae0ac401783e719f50af693d8c6c82430194233812105ce0c5420e82bd007e16d49689143056200bc2e092b90ce600a4233840b01063c8483887c10aca1f74121884b0836223c7b280bf099e3c34254864f0ada38fa254ce471ad21ea46d2441d856200bc2e092b900523c847b085651e36106e2da8673056200bc1fe92a70aae499489f43158052119c205914325a20e7401f8f210aca339c110816d170a02ac0578cef09f205ec858852e85cf048403282b1005e347417b82bd0c9a0afc2338bd71c86193c722858b017e36844ae884b04523d9427884cf1e1a38f215fc29f0c8241aa15ec029234d048603282b1005e10c421982bd0ce60e7495c85c1057e2bbc78d85b502410afe1ce92b90ce6450c96885b51846088420782f1098a0c144e642bd88660bdc0324229881608a2150c0af100d0a5e2b284671a321fec244874d127a0f5c67785bb083e106c00284cf232606a42ae40a59c72159c71f40658072029465880a500ca37b414b82bd014a105c01482a1057e1a62150c2a108ce479424a885f0f86453c6f342bf83de379c15f80c503fe313215fc1ef0542119c1738a55189a07fc233840b1fd624543e08de90aca212c2e891ef1dfa0afc67f42e78542119c2b389151a8d0afe31384cf00f6122c0ea882d0c7612a215ec297014a105c15e86991bd6450c01480830f8a1ee415f8c4c857b029414b82a108ce37ac0148f610b6a2e54326864f1bde1ad495383150aad0a862198c4c852f02942ce4229905a212c14b40a5814a45743e487ad1d1e0294032822918de426472141218bce4a9a052c0650072019c32987750a8e333a033c03919a1019603280a500ce0a8401c82bd024237aa15ecde7057a313484c8308857b00a423384170866453434c80831e421f042b38573109637a415e8dee8543019c0328cfe80cf0294150806705ce4af40189099088e2f5c03942e7845200e40908c6c80e7123403d8411082613142d7868280cf45743e1885f045200a4233841705ce011c018915d0f8e1ffc3e4880b0052019c84c84470d3238dc2ba8169119a01cc531822c85cf119c03d8c6915da19ac638866318da18045b487070e4e1c8462a873702e6153c63542bd85ce47ba150c0a500ca0a8484c8d1c854308a460a40a580ca00e465880390d1a0294061812180d21762061c039199d029620b806b0d1a019c2468039014a048420e86010cb6301401c84670866091c3cb87bd0f6a209442591ef0b76191c13c80c30579048609081d500f6198c59c88a916c6171422e84fd09f601a420e88931faa1c8430d412180723332052c039091e048440680a50187195466940a58072301421992390f2d019e246807b0062111c0238bc11e8a4af459188e3039e029403780710d2a1a5c061822700cd0486331803902420a82346c03919010ae60d881ea80e7090c15c922b00e519ae32a890884fb16d413e800d0825107601c84671816321466d8433048e1e5c01281d5246a1ed432a884b19be43548f742a1807233546058433101e1e5a032c065083a42641508dea883b1074032418f8912011473a884b0132206413c81a90c8e3fcc7e4406580ca063c3358029189a3cec3e08e75103206a44258467082e10cc4b38f651e421a64267853b1f9237a2335c2a1031f00e40c78cb0876f45045b4873104dd063e20b806b007201941db8c0b0c02196c2da8b692286155c3958731031e2ff21dbc039008a119c21982470f2e009454a87b5035239d442580991eca09e42678fc9199e180432d85b516d2208c2ab871d22ca0edc18e840688ab426471b41b98912198c3a68749041206e42dd8ff10ac5019622a859d00c917ae0b98f688b3b42646f544718c0211c2251c0290caa15cc34044558542107403243f587ea09ba20ec0392132333a0dcc4fb1faa4652032c065189a0a840dc43978c0216d45b48345081e104c38384e70976003401b851d101205bc61343458b6a2da4515840e854341748ae427d8cb618042da8b69081e104c3628011027a107463541f590aa31aa0dcc06504f9063e6078bff060a19540dc4065808a1894233840b08660a84010806502963f1c2888be321721f043e287c30da639d442582e10f72217c7b28063092a14ec0fa818f1aba3a22032c2a1004210cc233841700c90a8621986250072119c20b806b03de0a8465b8cb3160e2c2c2ce8495106a15cc4318cb4854310cc1e841218c0204848a0427d80723012032cf3b161a3c843e185eb0d3100e60328038846b148c5b4403984fa01fc20b803900d610cc3358c69046a0a844414235807201fc20b806b086609f411a8c68854300d490887e31bfd09f603f8417007201ac21984310cd609f412690451d7e10642d48d651c061f8c61a80af045e466c4a8427d807210c475f807f082e01ac20c9113011909ee8228d22807301fc20b806b007209360bb8ffe831f39d442580f4811f167441a406580fe105c764808e8073105c01c807f011d00e6764807f082e01ac0328d9d049a00ac01c8fff031e019420580af04f6461c95c8e031a46046e1ac8045023509ee0468fff031e09c484c8038849b01944334039806a))) (q (q (ReplayFast.packedGroup 6 0xafe0038d5a81df141407784b700390a6657c86468523001c688426580fa43c423142298ad61fb20edd09f202905061448dc2824f42cc3ad81db024e00540a0421b800e330a0facc1f02e630920f9c7c303e5074682a8ece82eb16444bd413782d205846b64121956a3ae2087c16f2095034e0eb83fd24ca207c424916b03a21ba414c8d730b96182205fc65d08bd023e2b3926a80d718143c34067881a14aa032cf0d1e06228a031c4f50a6100f609b8818807302bc0ab80d2800f023c0878025007e10cc20b800700d6019401c80bf024207d4339803d0b6a019c19e84890c024504859820f049e2da413487b50ea6018c8108109082a3fa400681a5101215342aa821a807b19cc02d8039121616d464b8cd10fba32440eb80e921660bc4445803d070e327a090c847017f023c0328417000e01ac05f80390d1a447c66840c389e601ec88f8e6b091614fc231829b256502fe047810f00ca105c003806b017e030c02d80390b6a19cc158802f08ce102c6408b1919960754735848b22720ed40ef85fb04f20a6c00a800b1cba158420a8be10fba0f6c8008c9f09ce05d409592a2817f023c0878025007e016c20b800700d6019401c840b0afe048464b914319022c643ee8c91017e1ea464f412189e61894640807b0916077c786853f08c63d3c37e9136811f04840038039045233340878417000e01ac0f78265086600e45898b17011e332a114c007007233341148121021e019420b800700d60a440fa42bd89f242c42918297801e1052148c673007e10cc01c8467081633448a185b51922117c669856d092a217c42e86b31cea208c05788191056499c64f427d9cea212c14888188453211c090c10f082e001c0358065007208a43468ccd056200bc01c812104cb10cc01c840b0e22332a114c1f500ca0ac4003802f0072320411485c119a108a620b800700d601940878039199a00e402d82070ce6009401f840b22864b443128cd319221f743a0864f0f52288464f80930be9081e2c5841a83eb001c06141b98b1e282a090cb1920d63342087c065000e00e496b80070072043c2238c04821f019420b800700d600e46408c0505ce043a07ac7c124a103c61148264800f001c07880f504fa00a48a787c310be0e2c21887c710f2119c2ba81691cf2193402290b9036e259c0908c6d072e07d2090c065008a03d401490bb04fa119c0b490b9035206dc8a787c310be1f0473a8e8104f20e2c21887c70ffe212c2ba8e790c9a07bc158802f0072123c205909917ae368471e84ff09622e1472180ab037205240a185991c8a04841b7838f040d09f64b3845518d103d60328297082e1a6407a802901061f0473a8e8104f21f0c42f82b1005e011415e8673213212c463791410c0209a45b482210e0e05cc2a78c6b10aa10c413e42bd98da111c173927b1c860b947224297882e1a6414b8c6901eb10cc07a429780ca111c173802901061f243d68e6d1c71081e158802f2132095c0188e0325160b441e983e307da081c0848fcc84530d5485a41ff8ace13a41a241219c0609d439c870d153503c6003806502420a5c15e8493007e10cc01480650562119c205808320e23d8479087c10f8a1f2c1218249048a19342b9856710960b843dc91ef1eca018c2dd86d301e2455431281ff045216f431580c509da13ac285850909aa21b4439887110b220cc45a82f507561b9435c85a90bde0d1c4e8878513a50af671b8791086600a423380831ec21f243e092c31c710a5e219802908ce105c68c84930d3234740418f21057a1f042b98e7310960a5c69042bd886600a423380831ec21f243e092c31a3d0486158802f0052105c09092b9057a4b5433982bf15de18040d5906b16d2139c34c870702d215d481242bfa57200a4247840b01061f243e08c6f05ae1eb477890cf0a8a31aa15ed2b918d104861ce8d1c81fb199c15f40078242105c34c802900ca00e404187c11cea03f4003804512ce42ec94682bd213231ac169d0b318610af684c81f5896231ba003c007082e1a640fa85d92132450c60a87d919cd07d620b8699091e450c84c82d70fb2101207ec029082e1a6404187c11cea001c0fa896701fa31b43338e8104f2095c01884471e26104494585b7097e3f547c282bd09121d4c32442bda51a38f207ec02901061f0473a881903524a344b387c310be105c6368bd71c7a03f472187471c8903f62238f130062104425f8fd50b5e16dc12b867d0afa1c643a58c1d0aba0fe41f480fd1f9907d601484170d32020c3e1885f0f8a1ee43e0884b0562119c15e862503ea0bdc219803f20e247bc7b28063092e3c84122810b0af245520fac02901061f0c42f81f4857b123c68e80ad1c8507d6158838d08660c22090c06503de00a409082bd05a603d484c867308ce020c7908f6103ea1f02169c2bd02420114014806508ce102c218843322864b4484c85b518460884209816d170a003c85c80af035245fc61842bd8242019415e81ef0052119c0418f211ec20b4c07a87c10c9a07d62e88e75109620648e2853b03ea31ba068c2f102da034207ac0450052119c20580831e423d843e085d11cea212c1708819128a4714369853b05be03d40aa8d5c85a7019412b80290072119c0418f610f82193473a8e8104f20b4a15ec431086600a401c846701061f0473a8e811032) (ReplayFast.packedGroup 6 0x1f1c43c8344828f159c234870a8283177c051413b88e2385a098c0031979046e7808ff4822b0c441ff410f84de188a081c0031c19034e0ae8d80817f0ac465e80bf089a11b46808ceb22ba0d6449140bf85621aa40148f210ae6362c70b883124b9023e42f8877011d02d632e87270d41021622b90b10c35001601582328007000c41481028007040c00182692281000e10d8005000601f408182b1005e19840038601010a02d42da8b691a220a7c2468f1f0356190488a86f70b8a140479286a50e421b140938fe9034d02d6042800702060ac401786610c02044c6884085800a000c0038dfd010a05cc7134085810a1804081866116d21c1c85985b52132001c3e087c710f238a4239800718ca389c2748519094e09f425d91c8800b001c661800309f206ac0038d11000a001c05a91431af102d6022800300fa180427c846308ca040c33085b516d2496405f87c11cea212c40c8e81035209e40598431083e16ec10483cb20ea05242948296816713e4209840f001e14a48584005800613e40d5829112ba01142058e75103206a48bf802901561e82001c2f5000e37f4081866101a600140d18d97000612240598cc5194e0d6405a8c7f053e44541b48976816b11cc02282d08167040c001848901a6001c00281a31bfa365c330802924ba09e4098400381a600140d18103000e37f433086010006331c6628ca708de13c41ac856b236206c43fa87f30fde1eb43e9888104be20642a1827918fe1cfc24686488007001c6fe8d97020619840018141053e12340984003800e000c71887b11b8d0016087810301a60ac401786610c02189408980b50436122429a860102061984158802f022607bc0038dfd02b6046c68984ef22ba00a41ac925d0f921f043e382790f5a39cc425887906ae191c94d92b112a2345c2dd83bb000a02cc3868421038e146428d87f910de045208dc48902061984300901f0b6a2da401b84150826132c218833d0e66093a05ac0071bfa02d46638cc503e231fa05ac0c5000e37f408d80b4822712348d2906a816b056c0f782b1000e102c68a8d1316622ccc23781f322ba00a41ac925d0f6e1f243e087c704f2202c3d6883d1ce63bcc43c92b112a217f42ff8f69077606f400280b51a2e097493d82f305da304c344881d0f5e0914089809e8237056c00380031c6236648ae87c710f216d45b480370a921052087c10301a6001c6fe840b021e323c08d8cc500564ae427786cb1805043e069810302b2043c0a38489034a001c6fe866124b21f0473a8e73031e04ec14f8131a22a0da4098418f800e102c0228ead05ae34f20a3c489000e37f408186610c02447c08d92590f8239d4739813b041e3a0421882790b6a2da42078357222a1bd4810413b9a260b04672410f81a605640d281030cc2043c14f848d222a0da40038dfd02630d644bb40d3a286034a08dc40b191e31fc01580af0235034e300813122c2001c6fe80d3193a067446840d38c0204c48b0807b000e37f408182b1005e19840eb857f159a034c09d8c8f18fe33240ab82f106b2051c49a8933106e1e0c1bf413b8c02458403d80071bfa040c330815b24b21f243e087ad1ce6051c67280af06b24abc09d414788e6063a0a0ccf71a2a00a48d991b08263450c08182b1005e1704087c0071bfa04c40038dfd081601140878045000e37f4205815b000635746af4003900e3c040019042826331fc68a8ce509e20bda087ccc7191e13c43434103800e37940a38141021e001c081819500f2196c30085b516d204c45de87368207051c0a0810f2486082c00381470282043c0ca8dfd00f2426432d82df0c02040c2da8b6903ce3fa424681ab0986210a105c147028206240874103800e37f4081833518cd07c60af804508e60a4a0f3cced19ee08a468a410f821e086a0a3c14703ce13e40d5829083cf079c087814706120a44764820b052a065c01981f105d20b8c18d830d15ad0a5600381e7021e051c184860100f2458418a834716da2dac14a4347800e079c08781470612180403c9161062a37f41a3803f004a06ac273840b0f4a2d3c5a88294868f2bac5748294862b102c6098ced1a2a00fc01284f10416225c6fe87a519c90c260038c7f162217620f3c147021e001c10d8d11005a3dac03c80471e56079a0a3c0071bca043c84c80071986011423980070816225c63280c71ab5040e0818007028d031e01280c6821f42640038de5021e0b7c03f86010cb60eda17bc3591521043e283810f000e45743e287b918ca091c01f84dd1e610afe7f486f71fd9031e12392050602031c3e84141800e389c087c0071bca0afc0a0810f000e351484c8c2120ba3cea15fc0071bca0afc00390991a2205047f587c710f21f143dc816f0cb61804003807b091a16d45b484630e0e139c28d84bb081e3194173c4311711050617380072132086c6f282f7028201142398007081648143e786b3015e051e19a8c2e82830bdc32d8601000e42cc0a0817700560114239840b240a09fc3e787a31d3e02ac12f835505c2051a063c0c700c105062da8b6923ae0f7c2c886c51bfa0c14178814113910bde0038d45066a308217ac0071b290b9e003821b1a22196c30081ab05c316d48eb84af0b6a2da48ef91d685bf001c713425d84ba3a1c11542d79aba35da149c35903820a4a168c1ad0525)) (q (ReplayFast.packedGroup 6 0x4de00d87610ada06e200dd2d10c9e000c00d8007163a385200dc2910ec216540018269062e193c134856d000e373c2da8623003604dc66b8cc102ca2ee464a4137826e05a45dc8e1c803706ac1cc80e100350a46327800303de08a40018dcf0ec215b42c78761000609a418b83f1035506c623c900e827f09a43988fe30ec214ac09f86c1036109f60f687570dfe118a12fc56d141509762bb826905b1093e1239240849741348ae423f80521a0211dc2fd06ba0d044094233807612c2114c7610e623c740c9826907e23f9c0f6909b125508968ae8eaf0bd5086e8469076842b29ac5548377154905160bc81448037006c3be876f14e902fe1a5858f017d083e3278dec837b101c10786e10379083e4f882b31375082e29582150a6102d605a8acd00fa118a0fac1f5143d07ee14289ba83eb27c41be89cc82fb07d40be8a1d0ed628820faca11141a1da450541f183f607d2064c1f9019107860f081f084131b743d941f389f21faa0f3c31903cd02ee03e80ba81930cc406441f183320ef200bc439002d0136206804c83cf0c8c1cd40e388f2038a0ebd1dd153906fe1928321054a19020dec2b51365037606e869881af035c0d24157993e055c648413f957e04fc56041bb943a28843b18a1e83632b0c5608767155906ae4f58a0b0ee228420bec77d0ede28920adc973134e0dcc4d4413f8ec62b0a093c127027e1dfc3b88a24827f28743b68a20827b1c245278a5706ea294209dc69b09bd04a63428ab1158a1d9c557412793e227cc3b489f6822729fc1e3837506fa270a081ca4b0d5e291a05fc81315962afc3b68aac803729b43b48a6e8007000c58081028007000c11d801a816b1c141b3408f821a00ec56840038036000c136808c8007049c05a801b00d2000c30080790912118c27d82c70cb646942d6861b0e6e1b148eb4003817e049c00d80030226023c6f08d09215210c41e8408f8cb6006c00186010b6a42a45b491d708621c1c25d8129011e20d2094cd0b07a2378a05fc0bf003606ac03480790c02196c1708b690b6a204205fc01b00d206ac24681272132000c300812918be31845738c53017e01a44228265027a092a094c01b00d206ac09d80bf825206ac24680790c02196c17085b5234a02fa09dc003024e01a400d8381035612343008845049604fc123815b07aa04ec5d88e1904ca15bc75f84311e72193492182e08277211412581ab09ce180432d8b690e0e04ea0adc01b108a092c0d584e7091a01a400186011bee38045cd857504ca3afc218883510be21dc32d8a34827f01a45c98de11bba378c132813d82d6475c1938ebe82770f54246816b0aea146443d887d104a200415d8fa11f01049e093801b0276044c859813c8277044c00d8127027604f603c8fd9090a180483d865b02f904ee0938113003601a403c8fd90a02140c24286010cb617248d28af50b5a186c390813f1d4d049e00d805300f23f640ad801b00d201e47ec85010a063504242860120f6196c2e485ad0546187430d83d706ce04ec09380791fb204ec32e86010c321c8409e418f9bde15cc6f3405d90161f8402e417d8b92056c11f829882bb3ca42b3839482b712142e483d7085e1bfc2a84089806605f40444147848e266209fc4850b9e169c1128298827b12148d28ea70b9e169c008808a827704fc72d41318aea45e2089d04500372c0400d810281db1d842c740d3934a269c1b889a8817f0afc30d40b58006426462e401ba132000c00d8b0118b9006e00d8b010261006e05a80690c022c0432d85d900360edc00180bf0862196c30085bf16d216d48a180b31bea341c3bc8d530992362a05fc6010cb611a40128b690e4a3c842b68e168037000c05a8b010cb601a43008e11091203a48d2800d00362da42da872b0e3a105409e913c816b2c0405a80031c1d02d605f81310226000c09d80d30aea15cc34c91411c22385c05a826e81a742640c78029091a01ec00186010cb6034c8ae87c710f203b4218846309ce0d12076d15d0f8e21e4123865b0052123403d86011e42112c3d385a916d203b4383816902de05cc0ae85150d3212ec20a8fe9001e35546a688f51a69034e32d86011bc603b485980d2827704c4300865b028e10c48ae87c710f207fa089c0290c021234330807b00d2044c34c857502d203b62318b6909ce03b205fc003017e32f4707800321323174300815b1a0e45743e08e7508da128c7a98279027638420add15d0f86217c3e38879106a47f4218864d03fd02fe0018e0f2132000c65e81b102b602fc6ef800318ba362c7088d07117a1f0473a843108da3d4c13c86010cc21224324875308e2407c5b485b504d2192a05fc1bd1bbe341c014862508da00ec8ad80bf117a05743e087c30a2242e4739885f049209140dd81bf1222470c8d685730cae22745d687da817f180405f8d8e837b18046308c2d1822312c4d680bfa03e09a405f418f800631720adc469000600a4300818f18be34246f08d8d0076070485c815b1bee09a480f418f800600a40de843103ae063c67e8d8123461f9a0c7c4e90ace18043308d8b031e22f20ebcc2d161e30420dec56708d23c820d8c1b1000642cc70841b1800600a43008469037a37842b384e90cb606c20dec003037a383a0e3c03b0e7506f627485670cc211a4014860103633c840418431031f) (ReplayFast.packedGroup 6 0x29a06ec21f08d6037465e421f8fbe32f206ed045049a029e701822b1b210166053869922a21f1c43c87c90f5a202c235914d086205a409a800701ba384c3ee85b5081e016425d851c81bb00840b4879d000e087a053c00708d6037479d87c10fba2f2c6c581c91e761f243d680a18bf60984496827906aa028405380150c51037600380dd117a1f0c42f82e5043f384c96d8e1681bb001c283848f1b160fc40e481791112087c2c792db1c250026235825f0012083c0f685b50ce600d4854826b0bca475c2188623029612ec38380dc8013001c0049045197900266868cbf0076093420c81891b22380c0048d5684bf3cec00387c11cea40e468340238046097c14b82d11c86411466842bd8726014c03d80351276022c11e82bd1cb50b461688507005e10e48e7848700a635047218e3f0a6e2ee433985b509b61e54377833885a314d40e78e42852f097c14b42a38f021644921812312d604346a9425f804648a4003848f05c50976339825c8047008c02e825e843b1614241867d087213fc8bd894f0abe136c26c8e5d0e963f542fb82a30be104260f7821d021201842048a610922297a12fccd11c860084283802f052e2f7c0e78673022214dc5dc85b50872120c0058d6708523fac26c87950f921cb42fb880b04be38120e7ce3f0a6e2ee425d82731acd05ae2478e070036380202ec48f005e000c107805780ba121421c84f700ad0176333848908721bac2e484f709b613641e28643121e1d4c72e8fd50be1015e333843900ae073a011c03502d64114126818924223ffc0a58e03004600ec6d080091ac9008e6788ce909de008c0578951089e0bc43fa87f100ba1e920b5c16b05be15d4168846d135a403c21887cf127621dc41c416b805e05ac6d1848f000636820b5c2e92582123c00382d70d320b8401d816b248635620b5c0031c062edc6ab816b16de12ec26584c321da432470f42e9891e0b5c34c83dd1c2a0b8e0018e1285c3343c0018d0c85bf373c24780031b990b5e01a82090222390a168cd1f091e000c68e420988723afc2d7893b00f21bac02a82c7041108ae27782038bf647543d6844f105d041e0d48e8480b30084496837906ea0164115405fa29a1e748a887c70ffe1f243d6880b02d200842fd8261125a09e47a381a904063a14100805f0f4e041c11542c189fe1be215fce9f1d1e33420afc15f193d0af606c801c852b11a414a42279272137c00e869f044d08a684c804d0451085e22990328233064c0188411097e3c4c2d7869d1faa1c7c10b836102310ad60038d088567499438d42a587de0f9419442a38b8e1b9a14cc0071c1d098e0578262852f001c70a429588da4a4a000c2850bf6414c81987cf00010a4e6d88c4d021a351a148c6db08590a2e0038dde84bf090c8c4425994d6299c29c8a7284a30c6c18c919c8003000474e423b8096167a11cc477038d08a6715820f800e384a07fc18506c642248a483a501fe0f0a105c56f1b99071e01081c683ff1a2c1d941ed800e32f2070ced10246038464841cf878a1d420ddc56718d105160e5835f028905f60c4817c825f058c8e840f78bda08e42fb40dfa3f63192037c4471d7e01e401880471f12037c037825104b204bc07b41878aca23b202ac4390b92121402a86ea82fb00d421c81871d7e24ec8e7813f8b5e04ac10440a989be0c4c18f81cf21fa02a2076c0b1130d0386086896c80371d8400d80031dea03845ec80070ec2006c076813f01c211a42b680030376148c29b817c83771d842c780ec8373005c29b8487132506ae5dc91df0a6d05f63568cc0809b240c0268422827f04fc30c808c827f00d420a85230b1d03b6070825e80372da4001876103da16d4070801b00d2097c2cb81bb0b1e1b5c89f91d7252a064c08740e18036000c32a820e803715b43b080ed0b2e282c3b080ed0b2e000c0f6801b0ada04fc32784690ada06ac7d4817d0ec2426c07041ab82fa1d844a487070b6a15b403486d70d7642341ad826b037104fe001876103da165c0d541378b72186a076c01b056215b40348761000604dc3a0864f213216d40f68ac3027e03b48a1872b0a4e148c53982bd0a6e103c766830505162aac1bb8aa6827f000c3b081ed0b6a0ac45b4862308ba163c09f8b6908ba2b3c2da90990dae0d7489f8aa70a6e082c2078ab906fa0a2a0f9c6ab0b360ee209bc137208a11a42b680030d5a33420f3c1e70ac104de822801b08d215b403487610006001c09b81ff213216d48a181ed045207cc38385270a460af429b8d931bf635646608f91255907ce2da8b6908ba07cc09fc92b059204fc10541f38c0a117436b835d227e14dc0f9820b1bf60dac0894229a28606ac11d817d01c31c743b080e1213a3b04187835106ce2a1466891430b6a4264003822918b6318c614853702da14a452d422980423c84218805f081e1e643ee41ff826e006c3b0800303da163c0ff41ed83da3bd45b441ff8ada06ac3098707208a15b40dcccd1213206e462d8c7709d23ac20dcc46900423cec79087c7086221e40ff8e38835728443b28a0e826f001c82284690ada000c09b80ed213216d48a186230a4614dc2078d5919823e442188f20826f1d8400183170b6a188c09b817c827f223c89f41378ada03840d5401b8372006c3b0800304d20c5c2b681370b2e04fa0dcc0030452)))) (q (q (q (ReplayFast.packedGroup 6 0x1e7c3ca842881af0a5436a84988047332c01180d701c219cc08885370b6a081c06e8011098a12fc069871d043503863398bb90a6e081c0b584c5060a037476685290a46085206ec5b50a6e10e45b48ae509ee44fa011cccb0046035e21c867301c232a2069cb1f0ada2c9a05dc40d09ed02d66d08d1d1aca02a65d78e3c80d7082c71e40238ce604442da800f00d605ec39e91490046072c05a406b990608cc66b4043999e05b46b2400980123134004828b001201ac1298043017637ac21c91cf177214dc0918293095a396c36f896a808737ac06b850702fa10e41c985cd0b8e473c24380531a8200bc5dc85370b6a37b425d812b095a13348ef86cd01ba02a491b84db054a010c0a591ff01a61f0c42f82e51bde19bc15940dd9bba0e14087866f1bde1af443e87cb01a5035e2838deb005e10e46a081c90202121c029906f02fa473c08885370b6a003c09584ad0f2a06ac06e817911ea43f406b40dd890e014c83781c9091e043c3378def031e18f406e85a523fe0dea06ec4df0b1e0c4c200812881af24e426f85010285034e7e38cb0817715d46d8406b801201ac24780031bd502de29e8dec80d737b429e8cfe8013002403580a7800e3172035c00900d6017c004806b24520024035802f017631b406980b7014e31bc6368c0501de30fc907846b1862037401380d681bb307c5e580f4814f02dc05380ef0a0e07a42438d4100f603746068c3709de31ec77183be81bb11ac5dc8102814f02dc06e80a7181a30dc6238c79057230a2053cfdf08d6044c60280a71c0208ac61940dd98de2ee42358fdf022502ee017800900d602ec01780e681a7141c02c40bb816e121c28380bb03ba3d1c160829b016902ee05b80bb01a502de8ee8e5b0aee037418980b704ba121c03d84df09661a6c34f927881bb396c0d48b4923ba03746068c79186e3e0c63d8bb91851037602981d316922b341fb91dd1fbe141c235811702b206940898313016e133c72d81a9090e01ec07280dd1856307c3fb8e0081bb137c25980dc822f11ac5a491dd1fbe2ee4089ce03040630d2035c02f00d6015c6374105891e000c637406b80d6411463641039c0608ac61a40f99d3e39b2035c02f00d503be2ba8c3e80d701ac073c50700b231b2072c56718d5035e28381f10a6e12ec8c740bf835a07aa035c06b017e30142358c231fd61f046188bcb18a9034e2838171034e141c247813102e902fe0358c0518da02fc42b85f91846009c9308c14817f029c6138feb0f921eb47368c18814f141c0f8856709d23b8c29b408595fe09ca035cbb918d9008e22c8084803b00dc8028fe88013008c00480a7003a017e21c82bc803b008c0538009005e00740538009005e035c2ba848f005e002405380bf00be034c091850700d5035e069850700b23732035c48700a6396c7728153033e25ec4ad85990a961e243aa80e7239d017e00480a7017e00bc06984871a8201ec02f85730aea37346e880d708ba07da02fc009014e02fc903802f01a6121c6a0807b08d6141c0358dcd199e00841d6805e80d709a403583bf01ae12ec26184e720062adc3108bbb0c9a1c1c21880e523ed039e2eb842e817f123c0178009014e034c283859102ba02fc091896b00b21e2205fc48700a6396c05f8141020a02da05fc17f03b202fa069c0b723ba15dc5a480d31cb606a423584cf01ce097471e8da11aca159c78340e784ba333a069c3110626014c03d80d3016d03763488463060a2924309813c81a700dc11340bf9e8202fc05bc439239d007605b8507003a034c72d81a901b6333c6e68d6503d6368206dc439239e04141c985cd1a8214dc33980d9095a095486e84de81b310e429b85b50f2a17da069c0b70a0e05c40d3848f1cb6077406940b586ce1c0c05a401d816e014c6a0807b0a0e00dc05d81a303d210e408883931c06173407c8e5b06ca437411e801d0822036c13a8a4902060fe439c40d780d60efc3018fec81a705740ba40bf806e039c26184de8177014c06b80ba816f2d2402981d3159a15dc1fb8507016e05640d287dd12f225dc1b88375109d02de5a480bf016e05cc0af40bf8aee141c24780b7023a2d2402981d3159a0fdc18891dd006e396c243805300f602fc069801d01af08f410640d381ae0364069811304ea18647f440bf92ee056c111897904ea163c1ba897f0c261c5c0778462814f00240538233163a3472053c0dd0012029c05f8507022e33cc67c8d1d1772069c09190af19cd045e89d80be81bb02fc0538009005e44ec2838d1d0a6e2ee425d81ff08d63cec3e1885f05ca34846818ce7045609cc6778d1b039a087205fc2331901029e004802f0a0e014402cc673087214dc0888bb90b6a09a40ff800b150e279439640518a7a3472004c02f0012016424780a7015a02fc0289045049a380c1ed8da080a302fc24780ad00f618942838ccf0ce616d406e848b03aa480c73581df00d60144005829b082a3c0c09a845d09f618745b482c32042477c4478585022e47aa09ac1d5091613042b185850eb1037623580dd026a38041158ca2826b13a4066881b1972475464f40dd999a072427480cd1036028205fc48f015a189428383f10832333c33985b504d24b6c311861d150e34bc16c82ab1d1a079c25a80bf164d029e02c846b0a0e123c10f80dd0d3204d465e90450546) (ReplayFast.packedGroup 6 0x8b44018eb31d1e0824695405580a201740048d1d08da2ca43e787c300c50146004805d00a201a421c81110b6a14dc00580110c5e131402c8b970d4a1c7406e864d0d86123c00185c31a3d014658e8051091e0024158805d00060aa45dc80550b22057409189b5011a25aa02ac537177204ac0ff8111001616d421c8051091e0024158805d00060aa40348065063a0d0c3af805500d619bc2ed85e90b1e0d2c5048a07141a272419981f280d70d0c4e6806b0bda1e54216406b8012284c35b82b10b9a177412d831306920d3c03589f1024e25b406489ab12fa0e7c1374055891e000c329805519a10196158848f00060aa4032866f0b1e0d2c0a34065856217dc37881bd069a0fd4230405180ba0194241848f00120ac400182a9087204445dc85b50a6e002c091842b0852173426c87cd0f2a06ac3668073048e029412d85db06560d244dd8a1312da287450f89cd13e207d402886cf067e0b741d7862d050622dc0858832814b26444af808d80a20a1407d8cf880e7048c00482b10c9a194c2fb805104b6258c1a482b712d10196004805d00d207bc24182b1091e000c154843902222ee42da853709ee002c00f842b0852173426d84d90f2a06ac032806b0bb601cc1b782a5048e26444ce899f0c5a265a039c2b104de091c4c7406b83de26ec50e810f143e0dbc152862d13e1019624780030c9a194c5b485f91a3e2d0c66840639e76333a02ec05310fe00241588439048101460288d6680ab073c71c4051821a373a017c89f0011005e003848f0006385200ac0e5002d004e236846b1a49002600a8c4d0012004c00a828b1a8201ec01781b91bd5004e00a800900a20a2c017887f0dd610e400580130dba104446c805480a3005467f8015016d002600a80091bcd005600a8051014d006e00d8f5480a3014400480150f7631a202bc1ad107501460178057005e002400a8c6900a231b460a807b1a8206e2028c01518de14b4602401d8b6200747de893920e5005e0dd8c72802b002400b805d00a200bc046806300ca001c0178d070cce00d403c848d053e3ecc7b68641002a3ffc039852123ae175c25c4065856a123c07e86990b461e04003815d0545018e04682991d921a6401a855b000e048c032818500d6018c086812f1be9023644b829880a3014402e405fa2661aca02ec0170012017402f848f011a00d482282671c060294764889722061a640038d571c46025c6c840a5a08a02341338e030122386c205803f0c6209340c48da7000a35aa035c305098a0e9a02fc01700be0172032c063000e06046c5405d802e002402e806500d5025e0a887430fc901ae7d48d1c80cb00d479e806500d6048c01a855b1e7a3ea43bb8e030f120c146b2818102c60bc424d8da080d700ec01a81970bca12c47214065806a3cf41198dce80bb0174119827a80bb4114726401780ba005a028c02f00ad008e33983f104d2064c5be873105b20ea40f08ed880373a0c8ea4017801200bc0118017053207b400d869900a2083a031c0071aa501460038f3b0f8a1f0c3f0885f1c2a16d49689143000e008423587471aa637d470b810d01a203d41ec85570976014200dc20f00c6001c10386731c22001c247801b1c2d018e0ef8065018501060e480a0802f008c004802f002e0102028c61123923c82021c2690e62064c03140179a82121c03d8439002e06e41c991cf08c6171c028848700f6350400b846308720e4c2e385cd239e06e40218fb109b6182c37b8ccf00d6390c0108dcd1aca39140b0879c80d719f42be8ec30ef50146305869b0c1d010e21c83930b8e121c03d8d41002e118c8e791dd0aee0c4c09d860a808300bc71b848700a62ee406d80a2804701040118009005e010c68c84f3090610e427b800d1a39010e0048023005e03b429e848309e610e427b8e43001b044429b800d1325008e0118041800e341c003853d1c29008e004802f0046010c020805080b31b741484041891e19340208059256e390a02cc48f0c9a010439483f30db2333c7d880170d2601ac3c48d650f1e290c6e6404184d23c747d287310206116430280bb11f219640c981990b2e09a41f9927d01ce01041d1405180b238da021c02301da0a5406980a51c063ec402180b30aca01ac8ae87c11cea347401d8051016a025c1fe915302f624640d484c50e6a1bec83a4051a2ba01ac2b2802100a205ec05a40438042193414a8bd117aa390c68e8e3d1aca010c05a864f00760b147e390b91c8a37343e087c50352070c1fe858b02f639d43dc8109070502ce0108f20814b193421c8bb90a6e16d406e84c5097e148c29480b30e3a1c9418281011d9a05ac0898491014a0b2407541138ef225ea081c623126e187c7f180bb0a55034e667864d08722ee408885370b6a037400884c5097e148c294871d0e4a02cc0b5810301a6086a081c15712f5040681b84f7125d02ee05d913e81db346406bc53d1c7101463e287b90f8239d401d868f2159008e01180d700a2390a073c50d1db24a7c16740d7a5a20162011c023199e3cec3e487ad1c8639b468e40238046035c07381e50ce603b207ac5650e4a19dc2da9051066e44fc52940e7887219cc2da80b301b9035e21c8673177214dc2da820701ba05ac262871d0a5202cc182836b0f3502964478fdb0be1008e01180d71a3214f405240e195ca)) (q (ReplayFast.packedGroup 6 0xa06ec65f00050356262868281a30c4c12d40cf8b72132c7f440b18cfe037c80f8b69025609a4810407780ba11142a9803124c601dc4aa867f04ae116c11d409d8e021f243e2880b0fc20344268822e81271624252405f921a08a2024c47f0005004e04e806303de012407c8093030a13e406a80f901ba07bc31282a900be02ec0f780f901ba02c4577801280bf048c0c284790526351c626803b051e017a058c1850c4a03b40588285019e091c7fe80ef0faa04344128d4f07aa0aea067c0b103de315407a8c22816307bc09182931a8e04bc3544093809203e404980b1032a015c6d040b1819e0a14027819708f207bc075803b048e04947fe80ef247e10c43ea864d104a2e9415d80b103ca07e444d81fd0b0e28fa067c04f00ae360a049c0f901ca066c8c18093184602ec6a34093819e040461881ad01262b62067cc4d1b0602bc0a680cf0bc612ec7db8de881cb037407e8c231a9e03946a340fd81fa03fc080c10d01dd03fe07e80eb850a189462a80eb186103f66268d830d5205441d881b081f3015c05b8897030a01a40f78123000e0234077805101ce156c00780fd0e79039e0c2829d01da04ba024c1ef0c4a03e41438449214e483402488eb029602c40f280ff050a039a07fc8971a8e37a46ef82a11b0503e690680f881eb058c17883d514a203d452640fd835220ea07cc057016d035685580d521b60f242bd86d1072223a202fc83b013223f40d4805f0f9d03d615683c1022903ae1ea82a901d503be012803b048e41e2076c3050d8e1b348504013830a35f4221893b097e00d42a085af15ba1ddc7ea871f06c6004c83a857b0cda0c0c07f40eb86de07bc0d689830d7e26ca073c2a91305039614282471ffa0f545ad406380c6332a071c44323f1036e22288e4818711ec2158ad30016479a03ac5870e5d018e017809d00c6320406d8c05196200ec0618ffd048e01d2070c671088647e425285b501be148c57240db81b6320206fc44325a5036e6678679180a00ec06f843d174a036a06fd0e91979034e07c87ce80eb1f4421887b91da218fc04f4063805e027403a8c81089211e46678671174a32c4031847b24423e2c2dd892119ba194444a406399620a143128cbd00c63a0203ac02f1eba00bc04e81ef0c4a1124069867f04ae01d4955859f06a6235206dcccd036e038a04ec01f1b92007c06d805501be34640c48443006a3ffc2a0841104223f740a585b7099a12b40708de71ac2383c71a809d1b39038623d87730ba6109a06fc01f01b6015433f8b2d0312358471a8419049a37fc90a8d9c81b7332c00fc01f1952037c67c804d087a11ec7c5828701c203946d882850c4a01e413e8dcd0ce202ec3128c49188619443a080da81cb15ec8b18dcc81c34a0c02640df9952037c67c804d01c223ac44b80351ffe440c0a58d771b6236f469f809d1b9503862188449187e04946d840df9952013406ec67f0886129449d85251ffd012633f804f005a095c024895481b70aa455140d38cfe246a064c44312020bfc910857b0ba62e62025c44304ae19fc456804980ea012c0248132803f3b2400f40bb9ffa024e82987ce803f007c218802f0b123204272801f005e024c017858908623014252864d0cfe138c658409388621624252867f0a2623ac4868abb0c4a3d742a9890100620bac2f0807100ea012c08f8947163232446588ccd02320a1413b8cb901260bc41e68a8a812729dc049843a803f3b24017801f0176320460280c3824a32c205dc5890cfe110c2524007800e037a05bc0071b2902d60038bbe8167001c71540a7800e10d2052c0071c5102360038d5a810b001c7164073800e38ba035c0071c1901a60038c6480cb001c688401f803e11242c484a50ce23dac6674063857e1f3a02ec94d05fd0166016921712360b2c9174055800e389a028c0071bc901360038dc2805f001c661401f800e330c7b58dc2802f21044d7401590a20c2a009c4f9030a14ba008d1871979001e0039099041e013400340098256133430584af08c5001e003801100123172008c009041e002401780168013015458e8051020a014402e848f00120ac40018653182a0a1415489bb13461854137861706de26fc24780090562017400182a9136e1ac4329806900a2004c00a82950a0e044421c85370c5e002c0088059098a2e5c35286ed0e2a230c41f85ab0b36225200ac48f000613cc241801515ee003200ac009091e000c15882a909e6120c3298015050a236c4dd89a30c1a118a00ac4f309062b6c0064013963a01a4028805d0026007c0318c17180e005411f406380d2014402e8013003e01742478003052a002402880e500d6217c74f86ad10d5007e5dc848f00060024158865310d2303463c80851851004e00980630906123c001800908720444005801f085616ec0328c17180e000463b4065801203bc035885f10ca1f0c44c8083181a053c31a4013891e000c0318483001210e408884f70016007c214842b09b2136c2dd85cd0356019460380130baa31da032c009091e000c088801f001614dc2da8bb908720194035885f0f863a7c041886a80d7002424c888508da306a032c5650ae631c433783eb01c1018e24780090006194c637405598da014602a805100ba0024031803b08da01a41048e430ca6093a031c4391d7e16a40348025048e) (ReplayFast.packedGroup 6 0x110c006800f042202a46d0400f804a003c3e08e75000e110c00680c5004604cc931804191ca116405840238886009400787c11cea00347fe80e500450096221858308fa458a007c33b1f8e0032003c443001a0094024800f000e06a402987cf0f86017c00680490886009400780070352014c3ea88250f9e1f0c2c484f902f6010492a8a37102e38143548e07050a19449264041809238f423b8443004a003c72180070b1200340d480530f9e1f0c17c8deb050a091c380911d1c06194403a8e44801f162423f80eb17ae04a46d04007809200942c48443001a00ec003800f1b42017c3e08e751d3a01046c1405f86763f1a007c58901e624640bd8ebb22fe16cc37d800f018224e4209805f179e16b471e405f8df60cb40b6805f072210ea02fce03174616b2003cda31c8638fc92a817b1d7645fc70285b31272001a029cf7b06da11e471f404988860842012c02702aa020401287c0808319e40494025801a39d409690390b12110c3c9800d004611f48b18e42804738fc5d78da2803b2ca46f6401b8a7a003600d800d003a008c0128c5502da01fc62a8049008206bc1378aed18de037423f902b01a204d408d4049923a31ac6378095117631a41128c708083412c6264025804600740068027004a3154626816d209d009633c891d0ee631ac62e8221081649d40708c68804700340118269203e0034011801d0cf21dcc62e840b05aa09a44948237123a31ac04885f908ba18041d082af028a30c2011c023097600740068027189a09fc0128c6902de062c10b8001035e0c1c0768c6e804b00740068589192e49546358c3106763f0a011c00d01be0076034801ba1320036059800d18da390c222821900350036636844500ba00747098deb001a3c142288e36803b00743128076803b0864721401b801a390c71b847f129a154c24f8e3d0976061a006c02700be23ac7bb847f1c8600346f4870f1c2100367bb847f0b1212943268e4300be384c2fd8deb1e0a1f5444c82850c6e2aec722400782da0cb2002c0650166006c0248085000a02b4035800d000e460c0174007816a1cc4134848700a6013495c806900f6135c14684f5011a001c2318161227e3f1c29587c7014615943ff90f8801b02b4035804d257201a414e800d005e039c44b80b7012e0232006d2b900d2009424384d7016a059c04387c90f5a475405b84f90019001600d8049016a008c02492b900d2006c0c8802f0042021414e801d00d6102c01f9143011a001405b8f79039202ac85280a0803b135c05a91dd1692029405b9215003a023200dc04900364114059401b805e02cc02a8049257201a40428041009a02b48a8806b0f921f043e380530f5a1ffc43c892d219e09e47a381a900360a74134806d016e18cc05285910512249c778406d89ae02d40f582ef0119006e02a8169003602dc31980a505121f5a020c055009202142fd8041053a01b40468feb0f921f043d6826104f239ac8b680a50e4601aa036c4d7016a0bba020d24f00361f2405b87ad00810126059806f009200bc0288085027e01340398069112e01b4452920d027901ce7478eb3104220547348281048e00942e1822d057619442d483d500e60a7413686b4827f3d3416d8845031204f6052829d016e4854046406f810a0124017813d00de0124017808500a201a474788150f722c7485482e700d504f602a805105b621140c4829d016e098c0464131804241340414049810a092c0284029826231ac61f8c69005206dc024914e823731ac08d8c30826f04dc001413b800604ec04a8219027a333c6e68da1009e06046b2413d98da4114602413b800611fc51c81250c02333a09bc4430eb9039e0268897011a048c00380e6826b18048d28264826737a48e08d82826337346368e3d047238da001c003016504be02284731c7a1cec71b41139c22023c707404989d215ac02440ed8aca03aa008c9130021036616691f2815f38f4722810d036e1fa485f8204807b02bc0a681ad007900b601688a081a3160c5cc40cf8a1e002c221867101be426423d83e1085610a40768583205e173406880d8808719d42c6849c803b033c48584c71f820634021801c805b00b485381130426250a095c05d0451030e2e480c2825303cc03e9153024a181c06a4127897a10dc49d86c9099a1a8c10441098c7204242ac86f3095a435a092c07d09f2118a024c0490f81026e257809a823f04e4001411d800611fc06e860101be08d4322411988ee318c0e38e1c822f38845388e1c8137477c09b84cc809311dc06e8e7510a6026c2a182790e7e012208ac4bb0aa5044e21f901a813f00ec04f41118cca1dca04fc2470602027a081c47f084a040a082c47f0ee610dc082410b8a26094421b8ba4821315ec27984e12489040e222847f1cfa040c7ba40378cca06fc01b4059809e086402c4037806e110c2a08b4b0821022e03c804f006a022c75a8267034203f40808443127503c60d487ad01e1041624f81038cd2164a080cae321e903e6055814302920e2425540f78ce2110c07180df0b6a11ec57280e1094a2b8c2c9878d01ed032601888a7019203e207fc0370a1d03f623e8e9481f310dc8f3813f082503d684383050d9a475a077d0c11ef5016602c804a81db162424e40d997720362061c43701850126024911481d7078c00140e59cfe))) (q (q (ReplayFast.packedGroup 6 0x343201cc00119c500de0008d068063000467c402f80023202015c00119cd00a60008d1e804f00046814025800233d2011c0011a5900760008c14800b0004002401b8002019200cc0011a35005e0008d1c802b00046904013800233fa007c4490062240446b8070801b3464000c001002a2bcc0074001802e0054007800d000202446f58e370026390c23f842518da00740068e37002a003c04880010026390c01a8f3d1b9a11fc2128c6d17ae2f4c00b8deb086e2b7c8cb88dd015e359200bc00d0002024471b813b0026390a00ac001199e0034000809100c6332c08e8cd08023180406e861b00ce03aa007c00d00aa000c042800d01220004009400d801a006c00c8e42801b00440068af3001a0044007804f002a07bc5e98deb002e040c1048c6d003b0cd47094017801a00445e98091001e013c03c82c7006d003e00680110a0e003c00b8019024e35946368e130076102c23980c7026e37aa00bc00f003600446b38c6f002e00748228dec803b0054086809e802f0054007801b18de359c0868017013e37b200bc01b002a003c6378d67011e38fc0f78011004a0032007c01503de004400680590022006c0069217214e00740118091001e009c6b38e0505e20aa413f8449002d009e57d800c804709b40c18da0803b0044006802d002a07bc283812d09de07146b2803d1c25003e0078dec8037005402b801d0046360c00892430046007400a81ef003631341498026803700740118011001a00b400d4027802a008c31281ef0122016c09182a9051e258a011c023208a0042011c01d002a07bc008800d004637ac02792c11aca1aa417880270f16048c07a8964804f00540f7801100b20032012c5070115008e00e801503de004400685071b06013c2d1401d817617ec00c8c6d056200340089217214e09c44788183005a02f46c54019801a2bcc0084015802a00440068af31b990056008800d031200d4579841908863f746b28e03042224ec6d082f1005638f425d801c80230004667811f000202440088019199a00541548001001a19c423e80111962008c3288f5719a5008e000800d0ce200440fd8cb08033000400a80111962006423c800d2132033c07f8c05197a3004648840b018d006600a8001124232a200ac00119a10046008800d000204e46684011851e0034008847914050046000803b008a0044602400d801a0004017400d801a11e400a801901660b6c851829d02ee08ac05b401d8382076c01c4019803a006400a85070b45007600e829d00320054006808d08f20a3c2fd87e300d200ec7508098803b4b0400a4019816600cc00a819504d6461c2f2829d0112052c034804d0076003423c828f01321f3c3f7874f016d00561148015007601a200ac051001a034c74e40018a5a000409c800c800300340008d6701fe390a007cbb51bd5001e0c987310a66458a000c001001e10dc23d849f0aca00740038019021a00ec0b08001082e009c7e387c10f8a1f1c73a87b90fc21ffc81c91f300c2241c1008bdd014e091412481b3036a005200cc01d003231bc0078001086e001c011892118d5008e00e801918de003c475921d18d1007600781110001006600084410a5a003c0008bdb018a0322003c0070a5a373a000c001000e006408f8dcc8033001c0008dcf0a7a001c0008c3f0002003c00380c5003200746d8821900950076013818a803300040038dbc8003003c00380c500020064312801d004601140258c5c8047134c00c401d803211e401d801d1502026200ec28f0033009c0128019003a11cc02280231c721cec71f4023804e047c097401d80320094000800f000e008c10c8113005100660128001003238547098e0f216602fc6c54019801e009c85d8019043201ac007802721760114239840b02c2043408f8ae11c6e36842b2914f201213fc0778b850f9217e40784019801e11f401380c51c72007400c914f01fa1f043e287b9008231bc2a980db0201010673a8e8104f2009c0b08473008a42e40d484ff0816003c086912900c210c4121867f013a2d7407c8e04804b00040b0800f000e009c03f8025008211f4279857b00be42ec0368c6f01b210c433f8ba480db15ec279847d11d610c406c806b85a631b202fc0c5024613cc62e8e15021a384c40485bf2166014e0ce88f6808300940008161026e01047108c6308ee06dc0654041826e01141628e3e804b00040b0800f004e24c410c8e3f0e8a3852011ce21022e045408c401d9c7202fc6d14001803a008c0b0804100020076011801d004e37b46ef8de722b2453a011c161004a003c23f80e2803b003c013801d08fe014c30081250046377c85d8d828047003c00e847f00a6180409280270046362c0d6827f2031014e0b080259bd6412c709401d80a6009400e805f050a074202fc161004e384485b823080a70074007847d0046038c7094041a0963852012c01d1c2a008e0b0904a803b37b400dd0e91bbd003e001852d0109001e00d8007001b000c0424007800e00740068443001e38dc0628bc51792008c06b401d809200347f587c11cea003c0038443018a00745e68bcf1c7a4a74011c07d08fe0374300846304ca026c207401d801a3fac3e08e750886008c23b801d165237aa00ec47701ca40e400e4023801a3fac3e08e75000e110c06292630eba010481c8e42801f) (ReplayFast.packedGroup 5 0x6c0038449000a000c4a0801680070014003801b089211f429a8003004600848b14003802e00140038003003611f406d80128007001400180310056012400b40078036001409c803e800b0064000800d0022001c00d8015000a0bfc00f802f009600ea00fc0250072006c0028553097623ba00ac01b002200040828007006d00460038037000e004400a80c30035005600d800500ba00da008c0010019001e00f800709760004006802b09d2009c00a856923220042013c01b0cd211fc25d80271ec600c2013c001001a00ac4778010803f001c25d840b003600040068029005600142748445002e012c017816f009e145c78580550ad200c40218014800f006c0008553007a04e400d40018002047400b4001802e001c00080f700350046019802e800f00a40088007006e004c00d8589086e11ec24e864d0256170c00e40078036110c01484170022006c2c481ef0002007c03f802b0026006400b85b50ce2127406f8007206e043c17580270e3a1c9477a86e302da005432882588023006c33f801b0886024a000c035005a01fc02c801b0af613cc001804d088a00740918001002e03a485980110e620104029404d91d6006a01ac01b126200fa016c01b08fa00bc0168425007d00b600d802f009600b4279801b08fa013423186070af600bc0258f35006a042c46e80d5086e015c7db4059800600c2016c079005a429c02bc19b11ce15ec279847d12960422024c04b005e059476787c70ffe11d40869099003900fe00d803d088623aa01ec0050019008600c8581002900160028017004200cc017844301fe037c25d802b11da159402a91628043006400b8049006600bc0148005003a11f4001803102d200fc2058b850156008404187c90f8e1f2c3d687ff019a24b427384ef06aa00f432280ff02921594083802a809300dc48f80048067012c00b401d98da007403440038092006c02b81d7000600140ea8585091647740ef8e6b006602e41e78f508067075417d8e6b000600cc153405780060012019c58500060cbc0024003800622c40eb400980660022027cef110e9007600e86710b4100ce4788033009e3eb202ac56508b2015c02c848108fe11ec02d805500be018433c84a5002a012c01781f7056200dc01486a9081649d4010844500390186240804b005e11fc00a802900262aec098801c80bf0164240801680ab016424080550031016e02c848100aa006402c84810ad600c202cc005091a006a02bc0550ad202942b4848100310156245847d003501461888120809b01e403d802e80972bcc00d404580060012000c00101f501060008ce0807b0004677403b8002)) (q (ReplayFast.packedGroup 2 0x2d32001c005000e16d46f540018002000c7ff8443000e12048c285b70b6a24ec29281390b5e0022005c0010902011c007400780021204221840f094219ec2a0800b1cce04e40068001000a1bbc7c68006801b0004002805108c1001e2f986ef07f5001600085710089000e03d80018036005c07f8001001a) (ReplayFast.packedGroup 0 0x1140018001000e16d466740038006002c00e80070b52))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27912 : (runProg 6 (evenMask 217) (s27912,get4 s27912 0) p27912).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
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
  have Z300 := (m.sepC 6 (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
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
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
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
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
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
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1372 := (m.upC 26 0 [30, 10] (by decide))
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
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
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
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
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
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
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
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1897 := (m.upC 36 1 [38, 4] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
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
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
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
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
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
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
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
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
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
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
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
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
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
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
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
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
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
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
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
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3895 := (m.poolC true [7] [4, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [4] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [4] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [4] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [4] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [4] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [4] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [4] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [4] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [4] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [4] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 41] [4] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 42] [4] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 47] [4] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 49] [4] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 50] [4] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [4] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [4] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [4] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [4] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [4] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [4] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [4] 1 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [4] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [4] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [4] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 28] [4] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 28] [4] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 41] [4] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 42] [4] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [4] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [4] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [4] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 28] [4] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 55] [4] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [4] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4594 := (m.poolC true [41, 47] [4] 1 0 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [4] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [4] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [4] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [4] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [24, 58] 1 0 (by decide))
  have Z5887 := (m.poolC false [9] [24, 58] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [58] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [24] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [58] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6041 := (m.poolC false [5, 15] [24] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [58] 0 0 (by decide))
  have Z6053 := (m.poolC false [5, 23] [24] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [58] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6073 := (m.poolC false [5, 43] [24] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [24] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 43] [58] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6137 := (m.poolC false [6, 39] [24] 0 0 (by decide))
  have Z6139 := (m.poolC false [6, 39] [58] 0 0 (by decide))
  have Z6141 := (m.poolC false [6, 43] [24] 0 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [24] 1 0 (by decide))
  have Z6143 := (m.poolC false [6, 43] [58] 0 0 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 12] [24] 1 0 (by decide))
  have Z6185 := (m.poolC false [9, 23] [24] 0 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [24] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 29] [24] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [24] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [24] 1 0 (by decide))
  have Z6209 := (m.poolC false [9, 45] [24] 0 0 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6211 := (m.poolC false [9, 45] [58] 0 0 (by decide))
  have Z6214 := (m.poolC false [9, 46] [24] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 54] [24] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [24] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6265 := (m.poolC false [12, 43] [24] 0 0 (by decide))
  have Z6266 := (m.poolC false [12, 43] [24] 1 0 (by decide))
  have Z6267 := (m.poolC false [12, 43] [58] 0 0 (by decide))
  have Z6268 := (m.poolC false [12, 43] [58] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 46] [24] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 54] [58] 0 1 (by decide))
  have Z6290 := (m.poolC false [12, 63] [24] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6321 := (m.poolC false [15, 43] [24] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [24] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 45] [24] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 54] [58] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [24] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [58] 0 1 (by decide))
  have Z6505 := (m.poolC false [29, 43] [24] 0 0 (by decide))
  have Z6506 := (m.poolC false [29, 43] [24] 1 0 (by decide))
  have Z6507 := (m.poolC false [29, 43] [58] 0 0 (by decide))
  have Z6508 := (m.poolC false [29, 43] [58] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6514 := (m.poolC false [29, 46] [24] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [24] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 43] [58] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [24] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6629 := (m.poolC false [43, 45] [24] 0 0 (by decide))
  have Z6630 := (m.poolC false [43, 45] [24] 1 0 (by decide))
  have Z6631 := (m.poolC false [43, 45] [58] 0 0 (by decide))
  have Z6632 := (m.poolC false [43, 45] [58] 0 1 (by decide))
  have Z6633 := (m.poolC false [43, 46] [24] 0 0 (by decide))
  have Z6634 := (m.poolC false [43, 46] [24] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 46] [58] 0 1 (by decide))
  have Z6641 := (m.poolC false [43, 53] [24] 0 0 (by decide))
  have Z6642 := (m.poolC false [43, 53] [24] 1 0 (by decide))
  have Z6643 := (m.poolC false [43, 53] [58] 0 0 (by decide))
  have Z6644 := (m.poolC false [43, 53] [58] 0 1 (by decide))
  have Z6645 := (m.poolC false [43, 54] [24] 0 0 (by decide))
  have Z6646 := (m.poolC false [43, 54] [24] 1 0 (by decide))
  have Z6647 := (m.poolC false [43, 54] [58] 0 0 (by decide))
  have Z6648 := (m.poolC false [43, 54] [58] 0 1 (by decide))
  have Z6649 := (m.poolC false [43, 63] [24] 0 0 (by decide))
  have Z6650 := (m.poolC false [43, 63] [24] 1 0 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6670 := (m.poolC false [45, 63] [24] 1 0 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6682 := (m.poolC false [46, 54] [24] 1 0 (by decide))
  have Z6686 := (m.poolC false [46, 63] [24] 1 0 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6707 := (m.poolC false [53, 63] [58] 0 0 (by decide))
  have Z6708 := (m.poolC false [53, 63] [58] 0 1 (by decide))
  have Z6710 := (m.poolC false [54, 63] [24] 1 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 43, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 43, 54] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 45, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 46, 53] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h18 h21 h22 h38 h44 h54 h72 h82 h85 h98 h102 h108 h116
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u1 := Z1
  have u65 := Z2
  have u17 := (R u21 (R u18 (R u1 Z836 1) 18) 21)
  have u27 := Z1360
  have u91 := Z1361
  have u34 := (R u98 Z1712 98)
  have u37 := Z1871
  have u101 := Z1872
  have u52 := (R u116 Z2647 116)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have u97 := (R u101 (R u98 (R u65 Z1692 65) 98) 101)
  have good : Claims4 f s27912 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3475,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z799 u8 8),(R (R Z4874 u8 8) u72 72),(R Z799 u8 8),(R Z799 u8 8)⟩,⟨Z1654,Z6722,Z1654,Z1654⟩,⟨(R u101 Z2729 101),(R (R Z7713 u44 44) u108 108),(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),Z3752,(R (R (R Z269 u5 5) u8 8) u38 38),(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨(R u21 Z1152 21),Z5297,(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨(R u101 Z1988 101),(R (R Z6894 u44 44) u108 108),(R u101 Z1988 101),(R u101 Z1988 101)⟩,Z2905⟩,⟨⟨(R u91 Z554 91),(R Z4130 u22 22),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1356,Z6040,Z1356,Z1356⟩,⟨(R u101 Z2320 101),Z7119,(R u101 Z2320 101),(R u101 Z2320 101)⟩,(R u121 Z3144 121)⟩,⟨⟨Z704,(R (R (R Z4769 u8 8) u22 22) u72 72),Z704,Z704⟩,⟨(R Z1524 u22 22),Z6290,(R Z1524 u22 22),(R Z1524 u22 22)⟩,⟨Z2469,Z7334,Z2469,Z2469⟩,Z3283⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3545,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z828 u72 72),(R (R Z4900 u8 8) u72 72),(R Z828 u72 72),(R Z828 u72 72)⟩,⟨Z1791,Z6756,Z1791,Z1791⟩,⟨(R Z2804 u102 102),Z7789,(R Z2804 u102 102),(R Z2804 u102 102)⟩⟩,⟨⟨(R Z347 u72 72),Z3830,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1193,Z5521,Z1193,Z1193⟩,⟨(R (R Z2060 u72 72) u102 102),Z6926,(R (R Z2060 u72 72) u102 102),(R (R Z2060 u72 72) u102 102)⟩,(R u121 Z2943 121)⟩,⟨⟨Z612,(R Z4334 u22 22),Z612,Z612⟩,⟨(R u91 Z1389 91),(R Z6090 u54 54),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2362,(R (R Z7157 u44 44) u108 108),Z2362,Z2362⟩,Z3195⟩,⟨⟨Z720,(R (R Z4798 u8 8) u72 72),Z720,Z720⟩,⟨Z1547,(R (R Z6507 u44 44) u108 108),Z1547,Z1547⟩,⟨(R u121 Z2523 121),(R (R (R Z7380 u44 44) u54 54) u108 108),(R u121 Z2523 121),(R u121 Z2523 121)⟩,Z3317⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3614,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u91 Z980 91),Z5072,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u116 Z1854 116),Z6787,(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨Z2849,(R (R Z7826 u44 44) u108 108),Z2849,Z2849⟩⟩,⟨⟨(R u65 Z450 65),Z3875,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R (R Z1227 u8 8) u22 22),Z5848,(R (R Z1227 u8 8) u22 22),(R (R Z1227 u8 8) u22 22)⟩,⟨Z2150,Z7007,Z2150,Z2150⟩,(R u121 Z2976 121)⟩,⟨⟨Z665,Z4546,Z665,Z665⟩,⟨(R u91 Z1421 91),Z6162,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2404,Z7196,Z2404,Z2404⟩,Z3219⟩,⟨⟨Z739,(R (R Z4825 u8 8) u72 72),Z739,Z739⟩,⟨(R u91 Z1584 91),(R Z6618 u54 54),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R Z2616 u52 52),Z7459,(R Z2616 u52 52),(R Z2616 u52 52)⟩,Z3372⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3691,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u22 22),Z5144,(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u22 22),(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u22 22)⟩,⟨(R u101 Z1903 101),Z6851,(R u101 Z1903 101),(R u101 Z1903 101)⟩,Z2889⟩,⟨⟨Z501,(R (R Z4006 u8 8) u72 72),Z501,Z501⟩,⟨(R u57 (R u27 Z1270 27) 57),Z5982,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R Z2220 u108 108),Z7042,(R Z2220 u108 108),(R Z2220 u108 108)⟩,(R Z3074 u52 52)⟩,⟨⟨Z682,(R (R (R Z4736 u8 8) u22 22) u72 72),Z682,Z682⟩,⟨Z1477,Z6226,Z1477,Z1477⟩,⟨Z2433,(R (R Z7272 u44 44) u108 108),Z2433,Z2433⟩,Z3264⟩,⟨⟨Z770,(R (R Z4847 u8 8) u72 72),Z770,Z770⟩,⟨Z1631,(R (R Z6649 u44 44) u108 108),Z1631,Z1631⟩,⟨(R u116 Z2686 116),Z7654,(R u116 Z2686 116),(R u116 Z2686 116)⟩,Z3415⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u17 17),Z3493,(R (R (R u1 Z18 1) u5 5) u17 17),(R (R (R u1 Z18 1) u5 5) u17 17)⟩,⟨Z804,(R (R Z4884 u8 8) u72 72),Z804,Z804⟩,⟨Z1658,Z6726,Z1658,Z1658⟩,⟨(R u101 Z2740 101),(R Z7720 u54 54),(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨(R Z294 u72 72),Z3763,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R u21 Z1161 21),Z5402,(R u21 Z1161 21),(R u21 Z1161 21)⟩,⟨(R u101 Z1998 101),Z6901,(R u101 Z1998 101),(R u101 Z1998 101)⟩,(R u57 Z2929 57)⟩,⟨⟨Z565,Z4154,Z565,Z565⟩,⟨(R u27 Z1372 27),Z6054,(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨Z2330,Z7139,Z2330,Z2330⟩,Z3168⟩,⟨⟨Z708,(R (R Z4781 u8 8) u72 72),Z708,Z708⟩,⟨Z1529,Z6326,Z1529,Z1529⟩,⟨Z2476,Z7347,Z2476,Z2476⟩,Z3294⟩⟩,⟨⟨⟨(R u18 (R u1 Z41 1) 18),Z3569,(R u18 (R u1 Z41 1) 18),(R u18 (R u1 Z41 1) 18)⟩,⟨(R u18 Z898 18),Z4908,(R u18 Z898 18),(R u18 Z898 18)⟩,⟨(R Z1813 u97 97),Z6762,(R Z1813 u97 97),(R Z1813 u97 97)⟩,⟨Z2808,(R (R Z7798 u44 44) u108 108),Z2808,Z2808⟩⟩,⟨⟨Z352,Z3854,Z352,Z352⟩,⟨(R Z1197 u85 85),Z5689,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R u57 Z2076 57),(R (R Z6939 u44 44) u108 108),(R u57 Z2076 57),(R u57 Z2076 57)⟩,(R u57 Z2947 57)⟩,⟨⟨(R Z616 u108 108),(R Z4354 u22 22),(R Z616 u108 108),(R Z616 u108 108)⟩,⟨(R u91 Z1393 91),Z6102,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2374,Z7165,Z2374,Z2374⟩,Z3200⟩,⟨⟨Z724,(R (R (R Z4802 u8 8) u22 22) u72 72),Z724,Z724⟩,⟨Z1552,Z6526,Z1552,Z1552⟩,⟨Z2541,(R Z7389 u54 54),Z2541,Z2541⟩,Z3323⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3620,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u18 Z1003 18),(R Z5091 u22 22),(R u18 Z1003 18),(R u18 Z1003 18)⟩,⟨(R u116 Z1863 116),Z6792,(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨Z2856,(R Z7834 u54 54),Z2856,Z2856⟩⟩,⟨⟨Z471,Z3883,Z471,Z471⟩,⟨Z1238,Z5852,Z1238,Z1238⟩,⟨Z2162,Z7015,Z2162,Z2162⟩,(R u121 Z2980 121)⟩,⟨⟨Z670,Z4658,Z670,Z670⟩,⟨(R u91 Z1425 91),Z6186,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2414,Z7232,Z2414,Z2414⟩,Z3239⟩,⟨⟨Z752,(R (R Z4831 u8 8) u72 72),Z752,Z752⟩,⟨(R u91 Z1591 91),(R (R Z6632 u44 44) u108 108),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u116 Z2626 116),(R (R Z7468 u44 44) u108 108),(R u116 Z2626 116),(R u116 Z2626 116)⟩,Z3378⟩⟩,⟨⟨⟨Z181,Z3708,Z181,Z181⟩,⟨Z1136,Z5171,Z1136,Z1136⟩,⟨(R u37 Z1960 37),(R (R Z6863 u44 44) u108 108),(R u37 Z1960 37),(R u37 Z1960 37)⟩,Z2893⟩,⟨⟨Z509,(R (R Z4022 u8 8) u72 72),Z509,Z509⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5998,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u37 Z2278 37),(R Z7050 u54 54),(R u37 Z2278 37),(R u37 Z2278 37)⟩,(R u116 Z3096 116)⟩,⟨⟨Z686,(R (R Z4740 u8 8) u72 72),Z686,Z686⟩,⟨Z1496,Z6258,Z1496,Z1496⟩,⟨Z2438,(R (R Z7277 u44 44) u108 108),Z2438,Z2438⟩,Z3269⟩,⟨⟨Z774,(R (R Z4851 u8 8) u72 72),Z774,Z774⟩,⟨Z1641,Z6670,Z1641,Z1641⟩,⟨(R u116 Z2691 116),(R (R Z7668 u44 44) u108 108),(R u116 Z2691 116),(R u116 Z2691 116)⟩,Z3434⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3517,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z813,(R (R Z4888 u8 8) u72 72),Z813,Z813⟩,⟨(R (R u98 (R Z1760 u97 97) 98) u102 102),Z6739,(R (R u98 (R Z1760 u97 97) 98) u102 102),(R (R u98 (R Z1760 u97 97) 98) u102 102)⟩,⟨Z2786,(R (R Z7777 u44 44) u108 108),Z2786,Z2786⟩⟩,⟨⟨Z300,Z3787,Z300,Z300⟩,⟨Z1167,(R Z5431 u22 22),Z1167,Z1167⟩,⟨Z2028,(R (R Z6910 u44 44) u108 108),Z2028,Z2028⟩,(R u121 Z2933 121)⟩,⟨⟨(R Z587 u44 44),Z4182,(R Z587 u44 44),(R Z587 u44 44)⟩,⟨(R u91 Z1380 91),Z6070,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2345,(R (R Z7145 u44 44) u108 108),Z2345,Z2345⟩,(R Z3180 u54 54)⟩,⟨⟨Z712,(R (R Z4785 u8 8) u72 72),Z712,Z712⟩,⟨Z1535,Z6458,Z1535,Z1535⟩,⟨(R Z2483 u108 108),(R Z7367 u54 54),(R Z2483 u108 108),(R Z2483 u108 108)⟩,Z3306⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),Z3578,(R u98 (R u65 Z65 65) 98),(R u98 (R u65 Z65 65) 98)⟩,⟨(R u27 Z941 27),Z4933,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1818,(R (R Z6772 u44 44) u108 108),Z1818,Z1818⟩,⟨Z2819,Z7803,Z2819,Z2819⟩⟩,⟨⟨(R u1 Z415 1),Z3861,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1201,Z5736,Z1201,Z1201⟩,⟨(R u121 Z2100 121),(R (R Z6975 u44 44) u108 108),(R u121 Z2100 121),(R u121 Z2100 121)⟩,(R u57 Z2951 57)⟩,⟨⟨Z624,Z4422,Z624,Z624⟩,⟨(R u27 Z1397 27),Z6137,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R Z2380 u102 102),Z7176,(R Z2380 u102 102),(R Z2380 u102 102)⟩,Z3204⟩,⟨⟨Z728,(R (R Z4814 u8 8) u72 72),Z728,Z728⟩,⟨(R u27 Z1559 27),Z6580,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R u98 Z2573 98),(R (R Z7427 u44 44) u108 108),(R u98 Z2573 98),(R u98 Z2573 98)⟩,Z3339⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3658,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u116 Z1025 116),Z5116,(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨(R u37 Z1883 37),Z6827,(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨Z2868,(R Z7846 u54 54),Z2868,Z2868⟩⟩,⟨⟨Z482,(R (R Z3978 u8 8) u72 72),Z482,Z482⟩,⟨Z1249,Z5875,Z1249,Z1249⟩,⟨Z2181,(R (R Z7020 u44 44) u108 108),Z2181,Z2181⟩,(R u57 (R u27 Z3012 27) 57)⟩,⟨⟨Z674,Z4714,Z674,Z674⟩,⟨(R u91 Z1429 91),Z6204,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2420,Z7242,Z2420,Z2420⟩,Z3247⟩,⟨⟨Z757,(R (R Z4836 u8 8) u72 72),Z757,Z757⟩,⟨(R u91 Z1598 91),(R (R (R Z6641 u44 44) u54 54) u108 108),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2646,(R (R Z7473 u44 44) u108 108),Z2646,Z2646⟩,Z3385⟩⟩,⟨⟨⟨(R Z190 u72 72),Z3722,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R (R Z1143 u82 82) u85 85),Z5179,(R (R Z1143 u82 82) u85 85),(R (R Z1143 u82 82) u85 85)⟩,⟨(R u37 Z1970 37),(R (R Z6868 u44 44) u108 108),(R u37 Z1970 37),(R u37 Z1970 37)⟩,(R u116 Z2897 116)⟩,⟨⟨(R u27 Z522 27),(R (R Z4038 u8 8) u72 72),(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u18 Z1324 18),Z6010,(R u18 Z1324 18),(R u18 Z1324 18)⟩,⟨(R u37 Z2291 37),(R Z7065 u54 54),(R u37 Z2291 37),(R u37 Z2291 37)⟩,(R u57 Z3118 57)⟩,⟨⟨Z690,(R (R Z4750 u8 8) u72 72),Z690,Z690⟩,⟨Z1501,(R (R Z6266 u44 44) u108 108),Z1501,Z1501⟩,⟨Z2445,Z7292,Z2445,Z2445⟩,Z3273⟩,⟨⟨Z778,(R (R Z4855 u8 8) u72 72),Z778,Z778⟩,⟨Z1646,(R Z6702 u54 54),Z1646,Z1646⟩,⟨(R u116 Z2696 116),(R Z7679 u54 54),(R u116 Z2696 116),(R u116 Z2696 116)⟩,Z3445⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3524,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z824 u72 72),(R (R Z4896 u8 8) u72 72),(R Z824 u72 72),(R Z824 u72 72)⟩,⟨Z1773,Z6743,Z1773,Z1773⟩,⟨Z2797,Z7782,Z2797,Z2797⟩⟩,⟨⟨(R (R Z323 u5 5) u8 8),Z3824,(R (R Z323 u5 5) u8 8),(R (R Z323 u5 5) u8 8)⟩,⟨Z1181,(R Z5487 u22 22),Z1181,Z1181⟩,⟨(R (R Z2035 u8 8) u38 38),Z6920,(R (R Z2035 u8 8) u38 38),(R (R Z2035 u8 8) u38 38)⟩,(R u121 Z2939 121)⟩,⟨⟨Z596,Z4242,Z596,Z596⟩,⟨(R u91 Z1384 91),(R (R Z6076 u44 44) u108 108),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R Z2353 u38 38),(R (R Z7152 u44 44) u108 108),(R Z2353 u38 38),(R Z2353 u38 38)⟩,Z3187⟩,⟨⟨Z716,(R (R Z4792 u8 8) u72 72),Z716,Z716⟩,⟨Z1542,Z6498,Z1542,Z1542⟩,⟨(R Z2487 u108 108),Z7372,(R Z2487 u108 108),(R Z2487 u108 108)⟩,Z3312⟩⟩,⟨⟨⟨Z88,Z3599,Z88,Z88⟩,⟨(R u91 Z971 91),Z4995,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u116 (R u98 Z1847 98) 116),Z6781,(R u116 (R u98 Z1847 98) 116),(R u116 (R u98 Z1847 98) 116)⟩,⟨Z2834,(R (R Z7821 u44 44) u108 108),Z2834,Z2834⟩⟩,⟨⟨(R u65 Z434 65),Z3866,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1219,Z5749,Z1219,Z1219⟩,⟨(R Z2112 u97 97),(R (R Z6985 u44 44) u108 108),(R Z2112 u97 97),(R Z2112 u97 97)⟩,Z2972⟩,⟨⟨(R Z642 u5 5),Z4506,(R Z642 u5 5),(R Z642 u5 5)⟩,⟨(R u27 Z1401 27),(R (R Z6143 u44 44) u108 108),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2388,Z7182,Z2388,Z2388⟩,Z3208⟩,⟨⟨Z734,(R (R Z4821 u8 8) u72 72),Z734,Z734⟩,⟨(R u27 Z1566 27),Z6594,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u98 Z2584 98),Z7438,(R u98 Z2584 98),(R u98 Z2584 98)⟩,Z3353⟩⟩,⟨⟨⟨Z139,Z3668,Z139,Z139⟩,⟨(R u116 Z1035 116),Z5127,(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨(R u101 Z1896 101),(R Z6836 u54 54),(R u101 Z1896 101),(R u101 Z1896 101)⟩,(R Z2884 u52 52)⟩,⟨⟨Z492,(R (R (R Z3991 u8 8) u22 22) u72 72),Z492,Z492⟩,⟨(R Z1253 u72 72),Z5958,(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨Z2207,Z7026,Z2207,Z2207⟩,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨Z678,Z4730,Z678,Z678⟩,⟨(R u21 Z1455 21),Z6211,(R u21 Z1455 21),(R u21 Z1455 21)⟩,⟨Z2429,Z7263,Z2429,Z2429⟩,Z3259⟩,⟨⟨Z761,(R (R Z4843 u8 8) u72 72),Z761,Z761⟩,⟨Z1622,(R (R Z6645 u44 44) u108 108),Z1622,Z1622⟩,⟨(R u116 Z2677 116),Z7488,(R u116 Z2677 116),(R u116 Z2677 116)⟩,Z3401⟩⟩,⟨⟨⟨(R u101 (R u65 Z227 65) 101),Z3746,(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨Z1148,(R Z5214 u22 22),Z1148,Z1148⟩,⟨(R u37 Z1974 37),Z6876,(R u37 Z1974 37),(R u37 Z1974 37)⟩,Z2901⟩,⟨⟨(R u91 Z544 91),Z4054,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1345,Z6026,Z1345,Z1345⟩,⟨(R u101 Z2311 101),(R (R Z7075 u44 44) u108 108),(R u101 Z2311 101),(R u101 Z2311 101)⟩,(R u121 Z3137 121)⟩,⟨⟨Z700,(R (R Z4757 u8 8) u72 72),Z700,Z700⟩,⟨Z1507,Z6274,Z1507,Z1507⟩,⟨Z2455,Z7301,Z2455,Z2455⟩,Z3279⟩,⟨⟨Z789,(R (R Z4861 u8 8) u72 72),Z789,Z789⟩,⟨Z1650,(R Z6708 u54 54),Z1650,Z1650⟩,⟨Z2700,Z7700,Z2700,Z2700⟩,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3488,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z801 u8 8),(R (R Z4876 u8 8) u72 72),(R Z801 u8 8),(R Z801 u8 8)⟩,⟨Z1655,Z6723,Z1655,Z1655⟩,⟨(R u101 Z2732 101),(R (R (R Z7715 u44 44) u54 54) u108 108),(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨(R (R (R (R Z270 u5 5) u8 8) u22 22) u38 38),Z3754,(R (R (R (R Z270 u5 5) u8 8) u22 22) u38 38),(R (R (R (R Z270 u5 5) u8 8) u22 22) u38 38)⟩,⟨Z1155,(R Z5314 u22 22),Z1155,Z1155⟩,⟨(R u101 Z1995 101),Z6895,(R u101 Z1995 101),(R u101 Z1995 101)⟩,(R u57 Z2915 57)⟩,⟨⟨(R u91 Z555 91),Z4134,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R Z1357 u82 82),Z6041,(R Z1357 u82 82),(R Z1357 u82 82)⟩,⟨(R u101 Z2322 101),(R (R Z7121 u44 44) u108 108),(R u101 Z2322 101),(R u101 Z2322 101)⟩,(R u121 Z3149 121)⟩,⟨⟨Z705,(R (R Z4770 u8 8) u72 72),Z705,Z705⟩,⟨(R Z1525 u22 22),Z6314,(R Z1525 u22 22),(R Z1525 u22 22)⟩,⟨Z2470,(R (R Z7336 u44 44) u108 108),Z2470,Z2470⟩,Z3284⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3546,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z829 u72 72),(R (R Z4901 u8 8) u72 72),(R Z829 u72 72),(R Z829 u72 72)⟩,⟨Z1799,(R (R Z6757 u44 44) u108 108),Z1799,Z1799⟩,⟨(R Z2805 u102 102),(R Z7794 u54 54),(R Z2805 u102 102),(R Z2805 u102 102)⟩⟩,⟨⟨(R Z348 u72 72),Z3835,(R Z348 u72 72),(R Z348 u72 72)⟩,⟨Z1194,Z5583,Z1194,Z1194⟩,⟨(R (R Z2061 u72 72) u102 102),Z6927,(R (R Z2061 u72 72) u102 102),(R (R Z2061 u72 72) u102 102)⟩,(R u121 Z2944 121)⟩,⟨⟨(R Z613 u108 108),(R Z4338 u22 22),(R Z613 u108 108),(R Z613 u108 108)⟩,⟨(R u91 Z1390 91),Z6094,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2367,(R Z7160 u54 54),Z2367,Z2367⟩,Z3197⟩,⟨⟨Z721,(R (R (R Z4799 u8 8) u22 22) u72 72),Z721,Z721⟩,⟨Z1548,(R (R Z6508 u44 44) u108 108),Z1548,Z1548⟩,⟨(R u121 Z2529 121),(R (R Z7381 u44 44) u108 108),(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3319⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3615,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z989,Z5084,Z989,Z989⟩,⟨(R u116 (R u98 Z1856 98) 116),Z6788,(R u116 (R u98 Z1856 98) 116),(R u116 (R u98 Z1856 98) 116)⟩,⟨Z2853,(R (R (R Z7830 u44 44) u54 54) u108 108),Z2853,Z2853⟩⟩,⟨⟨Z455,Z3876,Z455,Z455⟩,⟨Z1228,Z5849,Z1228,Z1228⟩,⟨(R u98 Z2152 98),(R (R Z7009 u44 44) u108 108),(R u98 Z2152 98),(R u98 Z2152 98)⟩,(R u121 Z2977 121)⟩,⟨⟨Z666,Z4550,Z666,Z666⟩,⟨(R u91 Z1422 91),Z6166,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2406,(R Z7199 u54 54),Z2406,Z2406⟩,Z3231⟩,⟨⟨Z742,(R (R Z4826 u8 8) u72 72),Z742,Z742⟩,⟨(R u91 Z1585 91),(R (R Z6629 u44 44) u108 108),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R Z2619 u52 52),(R (R Z7461 u44 44) u108 108),(R Z2619 u52 52),(R Z2619 u52 52)⟩,Z3373⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3692,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R (R u21 (R Z1066 u5 5) 21) u22 22),Z5146,(R (R u21 (R Z1066 u5 5) 21) u22 22),(R (R u21 (R Z1066 u5 5) 21) u22 22)⟩,⟨(R (R u101 (R Z1904 u97 97) 101) u102 102),Z6854,(R (R u101 (R Z1904 u97 97) 101) u102 102),(R (R u101 (R Z1904 u97 97) 101) u102 102)⟩,(R u116 Z2890 116)⟩,⟨⟨Z504,(R (R Z4010 u8 8) u72 72),Z504,Z504⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5986,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R Z2221 u108 108),Z7044,(R Z2221 u108 108),(R Z2221 u108 108)⟩,(R (R Z3076 u44 44) u52 52)⟩,⟨⟨Z683,(R (R Z4737 u8 8) u72 72),Z683,Z683⟩,⟨Z1483,Z6234,Z1483,Z1483⟩,⟨Z2434,(R (R Z7273 u44 44) u108 108),Z2434,Z2434⟩,Z3265⟩,⟨⟨Z771,(R (R Z4848 u8 8) u72 72),Z771,Z771⟩,⟨Z1634,(R (R Z6650 u44 44) u108 108),Z1634,Z1634⟩,⟨(R u116 Z2687 116),Z7655,(R u116 Z2687 116),(R u116 Z2687 116)⟩,Z3417⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3495,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z807,(R (R Z4885 u8 8) u72 72),Z807,Z807⟩,⟨(R u37 (R u1 Z1672 1) 37),(R Z6728 u54 54),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R Z2748 u85 85),(R Z7724 u54 54),(R Z2748 u85 85),(R Z2748 u85 85)⟩⟩,⟨⟨(R (R Z295 u72 72) u102 102),Z3776,(R (R Z295 u72 72) u102 102),(R (R Z295 u72 72) u102 102)⟩,⟨(R u21 Z1162 21),(R Z5418 u22 22),(R u21 Z1162 21),(R u21 Z1162 21)⟩,⟨(R u101 Z1999 101),Z6902,(R u101 Z1999 101),(R u101 Z1999 101)⟩,(R u121 Z2930 121)⟩,⟨⟨Z570,Z4162,Z570,Z570⟩,⟨(R u27 Z1377 27),Z6055,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2332,Z7140,Z2332,Z2332⟩,Z3170⟩,⟨⟨Z709,(R (R Z4782 u8 8) u72 72),Z709,Z709⟩,⟨Z1531,(R Z6338 u54 54),Z1531,Z1531⟩,⟨Z2477,(R (R Z7363 u44 44) u108 108),Z2477,Z2477⟩,Z3296⟩⟩,⟨⟨⟨(R u18 (R u1 Z43 1) 18),Z3572,(R u18 (R u1 Z43 1) 18),(R u18 (R u1 Z43 1) 18)⟩,⟨(R (R u18 (R Z904 u17 17) 18) u22 22),Z4914,(R (R u18 (R Z904 u17 17) 18) u22 22),(R (R u18 (R Z904 u17 17) 18) u22 22)⟩,⟨(R Z1814 u97 97),Z6768,(R Z1814 u97 97),(R Z1814 u97 97)⟩,⟨Z2811,(R (R (R Z7800 u44 44) u54 54) u108 108),Z2811,Z2811⟩⟩,⟨⟨Z406,Z3858,Z406,Z406⟩,⟨(R Z1198 u85 85),Z5704,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u57 Z2080 57),Z6940,(R u57 Z2080 57),(R u57 Z2080 57)⟩,(R u57 Z2948 57)⟩,⟨⟨(R Z617 u108 108),(R Z4358 u22 22),(R Z617 u108 108),(R Z617 u108 108)⟩,⟨Z1394,Z6106,Z1394,Z1394⟩,⟨(R Z2376 u102 102),(R Z7170 u54 54),(R Z2376 u102 102),(R Z2376 u102 102)⟩,Z3201⟩,⟨⟨Z725,(R (R (R Z4809 u8 8) u22 22) u72 72),Z725,Z725⟩,⟨Z1553,(R (R Z6574 u44 44) u108 108),Z1553,Z1553⟩,⟨(R (R (R Z2562 u34 34) u52 52) u54 54),Z7390,(R (R (R Z2562 u34 34) u52 52) u54 54),(R (R (R Z2562 u34 34) u52 52) u54 54)⟩,Z3325⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3642,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1014 u52 52),(R Z5100 u22 22),(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨(R u37 Z1879 37),Z6820,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2857,Z7836,Z2857,Z2857⟩⟩,⟨⟨Z475,Z3884,Z475,Z475⟩,⟨Z1240,Z5869,Z1240,Z1240⟩,⟨(R u98 Z2163 98),(R (R Z7016 u44 44) u108 108),(R u98 Z2163 98),(R u98 Z2163 98)⟩,(R u121 Z2981 121)⟩,⟨⟨Z671,Z4662,Z671,Z671⟩,⟨(R u91 Z1426 91),Z6190,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2415,(R Z7235 u54 54),Z2415,Z2415⟩,Z3240⟩,⟨⟨Z753,(R (R Z4833 u8 8) u72 72),Z753,Z753⟩,⟨(R u91 Z1592 91),(R (R Z6633 u44 44) u108 108),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u116 Z2627 116),(R (R Z7469 u44 44) u108 108),(R u116 Z2627 116),(R u116 Z2627 116)⟩,Z3380⟩⟩,⟨⟨⟨Z187,Z3716,Z187,Z187⟩,⟨Z1137,Z5174,Z1137,Z1137⟩,⟨(R u37 Z1961 37),(R (R Z6864 u44 44) u108 108),(R u37 Z1961 37),(R u37 Z1961 37)⟩,Z2894⟩,⟨⟨Z510,(R (R Z4026 u8 8) u72 72),Z510,Z510⟩,⟨Z1307,Z6000,Z1307,Z1307⟩,⟨(R u37 Z2281 37),Z7059,(R u37 Z2281 37),(R u37 Z2281 37)⟩,(R Z3101 u108 108)⟩,⟨⟨Z687,(R (R Z4744 u8 8) u72 72),Z687,Z687⟩,⟨(R Z1498 u85 85),Z6262,(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨Z2439,(R Z7280 u54 54),Z2439,Z2439⟩,Z3270⟩,⟨⟨Z775,(R (R Z4852 u8 8) u72 72),Z775,Z775⟩,⟨Z1642,(R Z6678 u54 54),Z1642,Z1642⟩,⟨(R u116 Z2693 116),(R (R (R Z7670 u44 44) u54 54) u108 108),(R u116 Z2693 116),(R u116 Z2693 116)⟩,Z3437⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3519,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z816,(R (R Z4890 u8 8) u72 72),Z816,Z816⟩,⟨(R (R u98 (R Z1761 u97 97) 98) u102 102),Z6740,(R (R u98 (R Z1761 u97 97) 98) u102 102),(R (R u98 (R Z1761 u97 97) 98) u102 102)⟩,⟨Z2788,(R (R (R Z7779 u44 44) u54 54) u108 108),Z2788,Z2788⟩⟩,⟨⟨Z317,Z3792,Z317,Z317⟩,⟨Z1168,(R Z5432 u22 22),Z1168,Z1168⟩,⟨(R Z2032 u38 38),Z6911,(R Z2032 u38 38),(R Z2032 u38 38)⟩,(R u121 Z2934 121)⟩,⟨⟨(R Z588 u44 44),(R Z4194 u22 22),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u91 Z1381 91),(R (R Z6073 u44 44) u108 108),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2348,Z7146,Z2348,Z2348⟩,Z3181⟩,⟨⟨Z713,(R (R Z4786 u8 8) u72 72),Z713,Z713⟩,⟨Z1537,Z6460,Z1537,Z1537⟩,⟨(R Z2484 u108 108),Z7368,(R Z2484 u108 108),(R Z2484 u108 108)⟩,Z3307⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3579,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u27 Z945 27),Z4936,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1825,Z6774,Z1825,Z1825⟩,⟨Z2824,(R Z7805 u54 54),Z2824,Z2824⟩⟩,⟨⟨(R u1 Z417 1),Z3862,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨Z1206,Z5737,Z1206,Z1206⟩,⟨(R u121 Z2102 121),Z6976,(R u121 Z2102 121),(R u121 Z2102 121)⟩,(R u57 Z2952 57)⟩,⟨⟨Z630,Z4486,Z630,Z630⟩,⟨(R u27 Z1398 27),Z6139,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R Z2381 u102 102),Z7177,(R Z2381 u102 102),(R Z2381 u102 102)⟩,Z3205⟩,⟨⟨Z729,(R (R Z4815 u8 8) u72 72),Z729,Z729⟩,⟨(R u27 Z1560 27),Z6582,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u116 Z2578 116),(R Z7431 u54 54),(R u116 Z2578 116),(R u116 Z2578 116)⟩,Z3341⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3661,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1032,Z5120,Z1032,Z1032⟩,⟨(R u37 Z1885 37),Z6830,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2869,(R Z7847 u54 54),Z2869,Z2869⟩⟩,⟨⟨Z484,(R (R Z3982 u8 8) u72 72),Z484,Z484⟩,⟨(R Z1250 u72 72),Z5887,(R Z1250 u72 72),(R Z1250 u72 72)⟩,⟨Z2188,(R (R Z7021 u44 44) u108 108),Z2188,Z2188⟩,(R u57 (R u27 Z3014 27) 57)⟩,⟨⟨Z675,Z4718,Z675,Z675⟩,⟨(R u91 Z1430 91),(R (R Z6206 u44 44) u108 108),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2421,(R (R Z7258 u44 44) u108 108),Z2421,Z2421⟩,Z3251⟩,⟨⟨Z758,(R (R Z4837 u8 8) u72 72),Z758,Z758⟩,⟨Z1606,(R (R (R Z6642 u44 44) u54 54) u108 108),Z1606,Z1606⟩,⟨(R u116 Z2674 116),(R Z7476 u54 54),(R u116 Z2674 116),(R u116 Z2674 116)⟩,Z3386⟩⟩,⟨⟨⟨Z191,Z3724,Z191,Z191⟩,⟨(R (R Z1144 u82 82) u85 85),Z5189,(R (R Z1144 u82 82) u85 85),(R (R Z1144 u82 82) u85 85)⟩,⟨(R u37 Z1971 37),Z6869,(R u37 Z1971 37),(R u37 Z1971 37)⟩,(R u116 Z2898 116)⟩,⟨⟨(R u27 Z528 27),(R (R Z4042 u8 8) u72 72),(R u27 Z528 27),(R u27 Z528 27)⟩,⟨(R u18 Z1325 18),(R Z6018 u54 54),(R u18 Z1325 18),(R u18 Z1325 18)⟩,⟨(R u101 Z2304 101),Z7071,(R u101 Z2304 101),(R u101 Z2304 101)⟩,(R u57 Z3123 57)⟩,⟨⟨Z691,(R (R (R Z4753 u8 8) u22 22) u72 72),Z691,Z691⟩,⟨Z1503,(R (R Z6267 u44 44) u108 108),Z1503,Z1503⟩,⟨Z2449,Z7296,Z2449,Z2449⟩,Z3275⟩,⟨⟨Z783,(R (R Z4856 u8 8) u72 72),Z783,Z783⟩,⟨Z1647,(R Z6704 u54 54),Z1647,Z1647⟩,⟨(R u116 Z2697 116),(R Z7685 u54 54),(R u116 Z2697 116),(R u116 Z2697 116)⟩,Z3446⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3525,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z825 u72 72),(R (R Z4897 u8 8) u72 72),(R Z825 u72 72),(R Z825 u72 72)⟩,⟨Z1786,Z6746,Z1786,Z1786⟩,⟨(R Z2800 u102 102),(R Z7784 u54 54),(R Z2800 u102 102),(R Z2800 u102 102)⟩⟩,⟨⟨(R (R Z324 u5 5) u8 8),Z3826,(R (R Z324 u5 5) u8 8),(R (R Z324 u5 5) u8 8)⟩,⟨Z1182,(R Z5492 u22 22),Z1182,Z1182⟩,⟨(R (R Z2037 u8 8) u38 38),Z6921,(R (R Z2037 u8 8) u38 38),(R (R Z2037 u8 8) u38 38)⟩,(R u121 Z2940 121)⟩,⟨⟨Z602,Z4246,Z602,Z602⟩,⟨(R u91 Z1385 91),Z6078,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R Z2354 u38 38),(R (R Z7153 u44 44) u108 108),(R Z2354 u38 38),(R Z2354 u38 38)⟩,Z3188⟩,⟨⟨Z717,(R (R Z4795 u8 8) u72 72),Z717,Z717⟩,⟨Z1543,Z6500,Z1543,Z1543⟩,⟨(R u57 Z2490 57),(R Z7374 u54 54),(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3314⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3602,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u91 Z973 91),Z5005,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u98 Z1848 98),Z6782,(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨Z2840,(R (R Z7822 u44 44) u108 108),Z2840,Z2840⟩⟩,⟨⟨(R u65 Z437 65),Z3868,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R (R Z1222 u8 8) u22 22),Z5750,(R (R Z1222 u8 8) u22 22),(R (R Z1222 u8 8) u22 22)⟩,⟨Z2117,Z6986,Z2117,Z2117⟩,(R u121 Z2973 121)⟩,⟨⟨(R Z643 u5 5),Z4526,(R Z643 u5 5),(R Z643 u5 5)⟩,⟨(R u27 Z1402 27),Z6146,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2389,Z7191,Z2389,Z2389⟩,Z3209⟩,⟨⟨Z735,(R (R Z4822 u8 8) u72 72),Z735,Z735⟩,⟨(R u27 Z1570 27),Z6598,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2594,(R Z7441 u54 54),Z2594,Z2594⟩,Z3355⟩⟩,⟨⟨⟨Z141,Z3670,Z141,Z141⟩,⟨(R Z1036 u82 82),Z5131,(R Z1036 u82 82),(R Z1036 u82 82)⟩,⟨(R u101 Z1897 101),Z6837,(R u101 Z1897 101),(R u101 Z1897 101)⟩,(R u116 Z2886 116)⟩,⟨⟨Z495,(R (R Z3994 u8 8) u72 72),Z495,Z495⟩,⟨Z1254,Z5960,Z1254,Z1254⟩,⟨Z2214,(R Z7028 u54 54),Z2214,Z2214⟩,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨Z679,(R (R Z4733 u8 8) u72 72),Z679,Z679⟩,⟨(R u21 Z1461 21),Z6214,(R u21 Z1461 21),(R u21 Z1461 21)⟩,⟨Z2430,(R (R Z7265 u44 44) u108 108),Z2430,Z2430⟩,Z3260⟩,⟨⟨Z764,(R (R Z4844 u8 8) u72 72),Z764,Z764⟩,⟨Z1626,(R (R Z6646 u44 44) u108 108),Z1626,Z1626⟩,⟨(R u116 Z2680 116),Z7634,(R u116 Z2680 116),(R u116 Z2680 116)⟩,Z3403⟩⟩,⟨⟨⟨(R u101 (R u65 Z233 65) 101),Z3747,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨(R u21 Z1149 21),(R Z5215 u22 22),(R u21 Z1149 21),(R u21 Z1149 21)⟩,⟨(R u101 Z1985 101),(R Z6881 u54 54),(R u101 Z1985 101),(R u101 Z1985 101)⟩,(R u116 Z2902 116)⟩,⟨⟨(R u91 Z546 91),(R Z4062 u22 22),(R u91 Z546 91),(R u91 Z546 91)⟩,⟨Z1352,Z6030,Z1352,Z1352⟩,⟨(R u101 Z2313 101),Z7076,(R u101 Z2313 101),(R u101 Z2313 101)⟩,(R u121 Z3138 121)⟩,⟨⟨Z701,(R (R Z4761 u8 8) u72 72),Z701,Z701⟩,⟨Z1512,(R Z6282 u54 54),Z1512,Z1512⟩,⟨Z2463,Z7302,Z2463,Z2463⟩,Z3280⟩,⟨⟨Z793,(R (R Z4864 u8 8) u72 72),Z793,Z793⟩,⟨Z1651,Z6710,Z1651,Z1651⟩,⟨(R u37 (R u21 Z2716 21) 37),Z7703,(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩,Z3469⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3489,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z802 u8 8),(R (R Z4881 u8 8) u72 72),(R Z802 u8 8),(R Z802 u8 8)⟩,⟨Z1656,(R (R Z6724 u44 44) u108 108),Z1656,Z1656⟩,⟨(R u101 Z2734 101),(R (R Z7716 u44 44) u108 108),(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38),Z3756,(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38),(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38)⟩,⟨Z1158,Z5366,Z1158,Z1158⟩,⟨(R u101 Z1996 101),(R Z6898 u54 54),(R u101 Z1996 101),(R u101 Z1996 101)⟩,(R u57 Z2916 57)⟩,⟨⟨(R u91 Z557 91),Z4142,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R Z1358 u82 82),Z6043,(R Z1358 u82 82),(R Z1358 u82 82)⟩,⟨Z2325,Z7122,Z2325,Z2325⟩,(R u121 Z3150 121)⟩,⟨⟨Z706,(R (R Z4773 u8 8) u72 72),Z706,Z706⟩,⟨(R Z1526 u22 22),(R (R Z6321 u44 44) u108 108),(R Z1526 u22 22),(R Z1526 u22 22)⟩,⟨Z2471,(R Z7340 u54 54),Z2471,Z2471⟩,Z3291⟩⟩,⟨⟨⟨(R u18 (R u1 Z38 1) 18),Z3550,(R u18 (R u1 Z38 1) 18),(R u18 (R u1 Z38 1) 18)⟩,⟨(R u65 Z872 65),(R (R Z4902 u8 8) u72 72),(R u65 Z872 65),(R u65 Z872 65)⟩,⟨Z1811,Z6758,Z1811,Z1811⟩,⟨Z2806,(R Z7795 u54 54),Z2806,Z2806⟩⟩,⟨⟨(R Z349 u72 72),Z3840,(R Z349 u72 72),(R Z349 u72 72)⟩,⟨(R Z1195 u85 85),Z5634,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R (R Z2063 u72 72) u102 102),Z6935,(R (R Z2063 u72 72) u102 102),(R (R Z2063 u72 72) u102 102)⟩,(R u121 Z2945 121)⟩,⟨⟨(R Z614 u108 108),(R Z4342 u22 22),(R Z614 u108 108),(R Z614 u108 108)⟩,⟨(R u91 Z1391 91),Z6098,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2368,Z7161,Z2368,Z2368⟩,Z3198⟩,⟨⟨Z722,(R (R (R Z4800 u8 8) u22 22) u72 72),Z722,Z722⟩,⟨Z1549,Z6510,Z1549,Z1549⟩,⟨(R u121 Z2532 121),(R (R Z7382 u44 44) u108 108),(R u121 Z2532 121),(R u121 Z2532 121)⟩,Z3321⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3616,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u18 Z992 18),(R Z5089 u22 22),(R u18 Z992 18),(R u18 Z992 18)⟩,⟨(R u98 Z1857 98),(R Z6790 u54 54),(R u98 Z1857 98),(R u98 Z1857 98)⟩,⟨Z2854,(R (R (R Z7831 u44 44) u54 54) u108 108),Z2854,Z2854⟩⟩,⟨⟨Z459,Z3880,Z459,Z459⟩,⟨Z1229,Z5850,Z1229,Z1229⟩,⟨(R u98 Z2160 98),Z7010,(R u98 Z2160 98),(R u98 Z2160 98)⟩,(R u121 Z2978 121)⟩,⟨⟨Z668,Z4594,Z668,Z668⟩,⟨(R u91 Z1423 91),Z6170,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2411,Z7230,Z2411,Z2411⟩,Z3233⟩,⟨⟨Z747,(R (R Z4827 u8 8) u72 72),Z747,Z747⟩,⟨(R u91 Z1586 91),(R (R Z6630 u44 44) u108 108),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u116 Z2621 116),Z7462,(R u116 Z2621 116),(R u116 Z2621 116)⟩,Z3375⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3694,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u22 22),Z5165,(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u22 22),(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u22 22)⟩,⟨Z1958,(R (R Z6856 u44 44) u108 108),Z1958,Z1958⟩,(R u116 Z2891 116)⟩,⟨⟨Z506,(R (R Z4014 u8 8) u72 72),Z506,Z506⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5994,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2222,Z7045,Z2222,Z2222⟩,(R (R Z3077 u44 44) u52 52)⟩,⟨⟨Z684,(R (R Z4738 u8 8) u72 72),Z684,Z684⟩,⟨(R Z1494 u85 85),Z6246,(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨Z2435,(R (R (R Z7275 u44 44) u54 54) u108 108),Z2435,Z2435⟩,Z3266⟩,⟨⟨Z772,(R (R Z4849 u8 8) u72 72),Z772,Z772⟩,⟨Z1635,Z6654,Z1635,Z1635⟩,⟨(R u116 Z2688 116),(R (R Z7660 u44 44) u108 108),(R u116 Z2688 116),(R u116 Z2688 116)⟩,Z3418⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3508,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z809,(R (R Z4886 u8 8) u72 72),Z809,Z809⟩,⟨(R u98 Z1752 98),Z6729,(R u98 Z1752 98),(R u98 Z1752 98)⟩,⟨Z2783,(R (R Z7769 u44 44) u108 108),Z2783,Z2783⟩⟩,⟨⟨(R (R Z296 u72 72) u102 102),Z3778,(R (R Z296 u72 72) u102 102),(R (R Z296 u72 72) u102 102)⟩,⟨(R u21 Z1163 21),(R Z5423 u22 22),(R u21 Z1163 21),(R u21 Z1163 21)⟩,⟨(R u101 Z2000 101),Z6906,(R u101 Z2000 101),(R u101 Z2000 101)⟩,(R u121 Z2931 121)⟩,⟨⟨Z576,Z4174,Z576,Z576⟩,⟨(R u91 Z1378 91),Z6058,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2341,(R Z7142 u54 54),Z2341,Z2341⟩,Z3174⟩,⟨⟨Z710,(R (R Z4783 u8 8) u72 72),Z710,Z710⟩,⟨Z1533,Z6344,Z1533,Z1533⟩,⟨Z2481,Z7364,Z2481,Z2481⟩,Z3302⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3574,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R u18 (R Z906 u17 17) 18) u22 22),Z4925,(R (R u18 (R Z906 u17 17) 18) u22 22),(R (R u18 (R Z906 u17 17) 18) u22 22)⟩,⟨(R Z1815 u97 97),Z6770,(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨Z2813,(R (R Z7801 u44 44) u108 108),Z2813,Z2813⟩⟩,⟨⟨(R u1 Z408 1),Z3859,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1199,Z5734,Z1199,Z1199⟩,⟨(R u121 Z2093 121),Z6941,(R u121 Z2093 121),(R u121 Z2093 121)⟩,(R u57 Z2949 57)⟩,⟨⟨Z618,(R Z4362 u22 22),Z618,Z618⟩,⟨(R u27 Z1395 27),Z6126,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R Z2377 u102 102),(R Z7171 u54 54),(R Z2377 u102 102),(R Z2377 u102 102)⟩,Z3202⟩,⟨⟨Z726,(R (R (R Z4812 u8 8) u22 22) u72 72),Z726,Z726⟩,⟨(R u27 Z1554 27),(R (R Z6575 u44 44) u108 108),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u116 Z2568 116),(R Z7395 u54 54),(R u116 Z2568 116),(R u116 Z2568 116)⟩,Z3326⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3644,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1021,Z5102,Z1021,Z1021⟩,⟨(R u37 Z1880 37),(R (R Z6822 u44 44) u108 108),(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2859,(R Z7840 u54 54),Z2859,Z2859⟩⟩,⟨⟨Z480,(R (R Z3895 u8 8) u72 72),Z480,Z480⟩,⟨Z1242,Z5870,Z1242,Z1242⟩,⟨(R Z2166 u108 108),(R (R Z7017 u44 44) u108 108),(R Z2166 u108 108),(R Z2166 u108 108)⟩,(R u121 Z2982 121)⟩,⟨⟨Z672,Z4666,Z672,Z672⟩,⟨(R u91 Z1427 91),Z6198,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2416,Z7239,Z2416,Z2416⟩,Z3245⟩,⟨⟨Z754,(R (R Z4834 u8 8) u72 72),Z754,Z754⟩,⟨(R u91 Z1596 91),(R (R Z6634 u44 44) u108 108),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u116 Z2630 116),(R (R (R Z7471 u44 44) u54 54) u108 108),(R u116 Z2630 116),(R u116 Z2630 116)⟩,Z3382⟩⟩,⟨⟨⟨(R Z188 u72 72),Z3718,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨Z1141,Z5175,Z1141,Z1141⟩,⟨(R u37 Z1962 37),(R (R (R Z6866 u44 44) u54 54) u108 108),(R u37 Z1962 37),(R u37 Z1962 37)⟩,Z2895⟩,⟨⟨Z512,(R (R Z4030 u8 8) u72 72),Z512,Z512⟩,⟨(R u18 Z1318 18),(R (R Z6002 u44 44) u108 108),(R u18 Z1318 18),(R u18 Z1318 18)⟩,⟨(R u37 Z2284 37),Z7060,(R u37 Z2284 37),(R u37 Z2284 37)⟩,Z3105⟩,⟨⟨Z688,(R (R Z4747 u8 8) u72 72),Z688,Z688⟩,⟨(R Z1499 u85 85),Z6264,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2443,Z7281,Z2443,Z2443⟩,Z3271⟩,⟨⟨Z776,(R (R Z4853 u8 8) u72 72),Z776,Z776⟩,⟨Z1643,Z6682,Z1643,Z1643⟩,⟨(R u116 Z2694 116),(R (R Z7671 u44 44) u108 108),(R u116 Z2694 116),(R u116 Z2694 116)⟩,Z3441⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3521,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z819,(R (R Z4891 u8 8) u72 72),Z819,Z819⟩,⟨(R (R u98 (R Z1763 u97 97) 98) u102 102),(R (R Z6741 u44 44) u108 108),(R (R u98 (R Z1763 u97 97) 98) u102 102),(R (R u98 (R Z1763 u97 97) 98) u102 102)⟩,⟨Z2792,(R (R Z7780 u44 44) u108 108),Z2792,Z2792⟩⟩,⟨⟨(R (R Z321 u5 5) u8 8),Z3820,(R (R Z321 u5 5) u8 8),(R (R Z321 u5 5) u8 8)⟩,⟨Z1173,(R Z5443 u22 22),Z1173,Z1173⟩,⟨(R (R Z2033 u8 8) u38 38),Z6915,(R (R Z2033 u8 8) u38 38),(R (R Z2033 u8 8) u38 38)⟩,(R u121 Z2936 121)⟩,⟨⟨(R Z591 u44 44),Z4206,(R Z591 u44 44),(R Z591 u44 44)⟩,⟨(R u91 Z1382 91),(R (R Z6074 u44 44) u108 108),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R Z2350 u38 38),Z7147,(R Z2350 u38 38),(R Z2350 u38 38)⟩,(R Z3183 u54 54)⟩,⟨⟨Z714,(R (R Z4787 u8 8) u72 72),Z714,Z714⟩,⟨Z1538,(R (R Z6466 u44 44) u108 108),Z1538,Z1538⟩,⟨Z2485,(R (R Z7370 u44 44) u108 108),Z2485,Z2485⟩,Z3309⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),Z3591,(R u98 (R u65 Z68 65) 98),(R u98 (R u65 Z68 65) 98)⟩,⟨(R u27 Z954 27),(R Z4959 u22 22),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R (R (R Z1839 u34 34) u44 44) u52 52),(R Z6776 u54 54),(R (R (R Z1839 u34 34) u44 44) u52 52),(R (R (R Z1839 u34 34) u44 44) u52 52)⟩,⟨Z2829,(R (R Z7818 u44 44) u108 108),Z2829,Z2829⟩⟩,⟨⟨(R u1 Z424 1),Z3863,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1208,Z5747,Z1208,Z1208⟩,⟨(R u121 Z2106 121),Z6977,(R u121 Z2106 121),(R u121 Z2106 121)⟩,(R u57 Z2953 57)⟩,⟨⟨(R Z639 u5 5),Z4498,(R Z639 u5 5),(R Z639 u5 5)⟩,⟨(R u27 Z1399 27),(R (R Z6141 u44 44) u108 108),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2382,Z7179,Z2382,Z2382⟩,Z3206⟩,⟨⟨Z732,(R (R Z4819 u8 8) u72 72),Z732,Z732⟩,⟨(R u27 Z1564 27),(R Z6590 u54 54),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R u116 (R u98 Z2579 98) 116),Z7435,(R u116 (R u98 Z2579 98) 116),(R u116 (R u98 Z2579 98) 116)⟩,Z3351⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3663,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u116 Z1033 116),Z5123,(R u116 Z1033 116),(R u116 Z1033 116)⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R Z6832 u44 44) u108 108),(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,⟨Z2879,Z7848,Z2879,Z2879⟩⟩,⟨⟨Z485,(R (R Z3986 u8 8) u72 72),Z485,Z485⟩,⟨(R Z1251 u72 72),Z5954,(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨(R Z2193 u44 44),(R Z7024 u54 54),(R Z2193 u44 44),(R Z2193 u44 44)⟩,(R u57 (R u27 Z3015 27) 57)⟩,⟨⟨Z676,Z4722,Z676,Z676⟩,⟨Z1447,Z6209,Z1447,Z1447⟩,⟨Z2424,Z7260,Z2424,Z2424⟩,Z3257⟩,⟨⟨Z759,(R (R Z4838 u8 8) u72 72),Z759,Z759⟩,⟨Z1620,(R (R (R Z6643 u44 44) u54 54) u108 108),Z1620,Z1620⟩,⟨(R u116 Z2675 116),(R Z7480 u54 54),(R u116 Z2675 116),(R u116 Z2675 116)⟩,Z3388⟩⟩,⟨⟨⟨(R Z192 u72 72),Z3742,(R Z192 u72 72),(R Z192 u72 72)⟩,⟨(R (R Z1146 u82 82) u85 85),Z5191,(R (R Z1146 u82 82) u85 85),(R (R Z1146 u82 82) u85 85)⟩,⟨(R u37 Z1972 37),(R Z6871 u54 54),(R u37 Z1972 37),(R u37 Z1972 37)⟩,Z2899⟩,⟨⟨(R u27 Z531 27),(R (R Z4046 u8 8) u72 72),(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u18 Z1327 18),Z6022,(R u18 Z1327 18),(R u18 Z1327 18)⟩,⟨(R u101 Z2307 101),Z7073,(R u101 Z2307 101),(R u101 Z2307 101)⟩,(R u121 Z3132 121)⟩,⟨⟨Z698,(R (R Z4755 u8 8) u72 72),Z698,Z698⟩,⟨Z1504,(R (R Z6268 u44 44) u108 108),Z1504,Z1504⟩,⟨Z2450,Z7299,Z2450,Z2450⟩,Z3276⟩,⟨⟨Z784,(R (R Z4857 u8 8) u72 72),Z784,Z784⟩,⟨Z1648,(R Z6706 u54 54),Z1648,Z1648⟩,⟨(R u116 Z2698 116),(R (R Z7698 u44 44) u108 108),(R u116 Z2698 116),(R u116 Z2698 116)⟩,Z3447⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u97 97),Z3539,(R (R u65 Z34 65) u97 97),(R (R u65 Z34 65) u97 97)⟩,⟨Z826,(R (R Z4898 u8 8) u72 72),Z826,Z826⟩,⟨Z1787,Z6749,Z1787,Z1787⟩,⟨(R Z2802 u102 102),Z7785,(R Z2802 u102 102),(R Z2802 u102 102)⟩⟩,⟨⟨(R Z326 u5 5),Z3828,(R Z326 u5 5),(R Z326 u5 5)⟩,⟨Z1183,(R Z5493 u22 22),Z1183,Z1183⟩,⟨(R Z2058 u102 102),Z6924,(R Z2058 u102 102),(R Z2058 u102 102)⟩,(R u121 Z2941 121)⟩,⟨⟨Z603,(R Z4322 u22 22),Z603,Z603⟩,⟨(R u91 Z1387 91),Z6082,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R Z2355 u38 38),(R (R (R Z7155 u44 44) u54 54) u108 108),(R Z2355 u38 38),(R Z2355 u38 38)⟩,Z3192⟩,⟨⟨Z718,(R (R Z4796 u8 8) u72 72),Z718,Z718⟩,⟨Z1544,(R (R Z6505 u44 44) u108 108),Z1544,Z1544⟩,⟨(R u57 Z2499 57),(R (R Z7377 u44 44) u108 108),(R u57 Z2499 57),(R u57 Z2499 57)⟩,Z3315⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3603,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u91 Z977 91),Z5065,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u116 Z1850 116),Z6784,(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨Z2841,(R (R (R Z7824 u44 44) u54 54) u108 108),Z2841,Z2841⟩⟩,⟨⟨(R u65 Z441 65),Z3873,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R (R Z1224 u8 8) u22 22),Z5751,(R (R Z1224 u8 8) u22 22),(R (R Z1224 u8 8) u22 22)⟩,⟨(R Z2140 u44 44),(R (R Z7002 u44 44) u108 108),(R Z2140 u44 44),(R Z2140 u44 44)⟩,(R u121 Z2974 121)⟩,⟨⟨Z645,Z4538,Z645,Z645⟩,⟨(R u27 Z1403 27),Z6150,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2392,Z7194,Z2392,Z2392⟩,Z3210⟩,⟨⟨Z737,(R (R Z4823 u8 8) u72 72),Z737,Z737⟩,⟨(R u27 Z1571 27),(R (R Z6602 u44 44) u108 108),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2606,(R (R Z7454 u44 44) u108 108),Z2606,Z2606⟩,Z3357⟩⟩,⟨⟨⟨Z149,Z3689,Z149,Z149⟩,⟨(R u21 Z1057 21),Z5136,(R u21 Z1057 21),(R u21 Z1057 21)⟩,⟨(R u101 Z1901 101),(R (R Z6849 u44 44) u108 108),(R u101 Z1901 101),(R u101 Z1901 101)⟩,Z2887⟩,⟨⟨Z497,(R (R Z3998 u8 8) u72 72),Z497,Z497⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5962,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R Z2217 u108 108),Z7030,(R Z2217 u108 108),(R Z2217 u108 108)⟩,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨Z680,(R (R Z4734 u8 8) u72 72),Z680,Z680⟩,⟨Z1470,(R Z6222 u54 54),Z1470,Z1470⟩,⟨Z2431,Z7266,Z2431,Z2431⟩,Z3262⟩,⟨⟨Z765,(R (R Z4845 u8 8) u72 72),Z765,Z765⟩,⟨Z1628,(R (R Z6647 u44 44) u108 108),Z1628,Z1628⟩,⟨(R u116 Z2682 116),(R (R Z7636 u44 44) u108 108),(R u116 Z2682 116),(R u116 Z2682 116)⟩,Z3412⟩⟩,⟨⟨⟨(R u101 (R u65 Z238 65) 101),Z3749,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨(R u21 Z1150 21),(R Z5221 u22 22),(R u21 Z1150 21),(R u21 Z1150 21)⟩,⟨(R u101 Z1986 101),(R Z6882 u54 54),(R u101 Z1986 101),(R u101 Z1986 101)⟩,(R u116 Z2903 116)⟩,⟨⟨(R u91 Z548 91),Z4067,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R Z1354 u82 82),Z6034,(R Z1354 u82 82),(R Z1354 u82 82)⟩,⟨(R u101 Z2316 101),Z7109,(R u101 Z2316 101),(R u101 Z2316 101)⟩,(R u121 Z3142 121)⟩,⟨⟨Z702,(R (R Z4764 u8 8) u72 72),Z702,Z702⟩,⟨Z1513,Z6286,Z1513,Z1513⟩,⟨Z2464,(R Z7304 u54 54),Z2464,Z2464⟩,Z3281⟩,⟨⟨Z796,(R (R Z4866 u8 8) u72 72),Z796,Z796⟩,⟨Z1652,Z6714,Z1652,Z1652⟩,⟨(R u37 (R u21 Z2719 21) 37),(R (R Z7705 u44 44) u108 108),(R u37 (R u21 Z2719 21) 37),(R u37 (R u21 Z2719 21) 37)⟩,Z3470⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3491,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z803 u8 8),(R (R Z4883 u8 8) u72 72),(R Z803 u8 8),(R Z803 u8 8)⟩,⟨Z1657,Z6725,Z1657,Z1657⟩,⟨(R u101 Z2738 101),(R (R Z7717 u44 44) u108 108),(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨(R (R (R Z272 u5 5) u22 22) u38 38),Z3757,(R (R (R Z272 u5 5) u22 22) u38 38),(R (R (R Z272 u5 5) u22 22) u38 38)⟩,⟨(R u21 Z1160 21),Z5399,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨(R u101 Z1997 101),Z6899,(R u101 Z1997 101),(R u101 Z1997 101)⟩,(R u57 Z2926 57)⟩,⟨⟨(R u91 Z558 91),Z4146,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u27 Z1365 27),Z6053,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨Z2329,(R (R Z7138 u44 44) u108 108),Z2329,Z2329⟩,Z3158⟩,⟨⟨Z707,(R (R Z4780 u8 8) u72 72),Z707,Z707⟩,⟨Z1527,(R (R Z6322 u44 44) u108 108),Z1527,Z1527⟩,⟨Z2475,(R (R Z7346 u44 44) u108 108),Z2475,Z2475⟩,Z3293⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3564,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z878 u82 82) u85 85),(R (R Z4903 u8 8) u72 72),(R (R Z878 u82 82) u85 85),(R (R Z878 u82 82) u85 85)⟩,⟨(R Z1812 u97 97),Z6759,(R Z1812 u97 97),(R Z1812 u97 97)⟩,⟨Z2807,(R (R Z7797 u44 44) u108 108),Z2807,Z2807⟩⟩,⟨⟨(R Z350 u72 72),Z3849,(R Z350 u72 72),(R Z350 u72 72)⟩,⟨(R Z1196 u85 85),Z5649,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u57 Z2067 57),Z6938,(R u57 Z2067 57),(R u57 Z2067 57)⟩,Z2946⟩,⟨⟨(R Z615 u108 108),(R Z4343 u22 22),(R Z615 u108 108),(R Z615 u108 108)⟩,⟨(R u91 Z1392 91),Z6100,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2371,(R Z7164 u54 54),Z2371,Z2371⟩,Z3199⟩,⟨⟨Z723,(R (R (R Z4801 u8 8) u22 22) u72 72),Z723,Z723⟩,⟨Z1551,Z6514,Z1551,Z1551⟩,⟨(R Z2537 u97 97),(R Z7385 u54 54),(R Z2537 u97 97),(R Z2537 u97 97)⟩,Z3322⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3619,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u18 Z1001 18),(R Z5090 u22 22),(R u18 Z1001 18),(R u18 Z1001 18)⟩,⟨(R u116 (R u98 Z1860 98) 116),Z6791,(R u116 (R u98 Z1860 98) 116),(R u116 (R u98 Z1860 98) 116)⟩,⟨Z2855,(R (R Z7832 u44 44) u108 108),Z2855,Z2855⟩⟩,⟨⟨Z462,Z3881,Z462,Z462⟩,⟨Z1231,Z5851,Z1231,Z1231⟩,⟨(R u98 Z2161 98),Z7011,(R u98 Z2161 98),(R u98 Z2161 98)⟩,(R u121 Z2979 121)⟩,⟨⟨Z669,Z4614,Z669,Z669⟩,⟨(R u91 Z1424 91),Z6185,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2412,(R (R Z7231 u44 44) u108 108),Z2412,Z2412⟩,Z3234⟩,⟨⟨Z749,(R (R Z4828 u8 8) u72 72),Z749,Z749⟩,⟨(R u91 Z1590 91),(R (R Z6631 u44 44) u108 108),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u116 Z2623 116),Z7463,(R u116 Z2623 116),(R u116 Z2623 116)⟩,Z3376⟩⟩,⟨⟨⟨Z175,Z3696,Z175,Z175⟩,⟨Z1135,Z5168,Z1135,Z1135⟩,⟨(R u37 Z1959 37),Z6858,(R u37 Z1959 37),(R u37 Z1959 37)⟩,(R u116 Z2892 116)⟩,⟨⟨Z507,(R (R Z4018 u8 8) u72 72),Z507,Z507⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5996,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2276,(R (R Z7046 u44 44) u108 108),Z2276,Z2276⟩,(R u116 Z3089 116)⟩,⟨⟨Z685,(R (R Z4739 u8 8) u72 72),Z685,Z685⟩,⟨(R Z1495 u85 85),Z6250,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨Z2437,(R (R Z7276 u44 44) u108 108),Z2437,Z2437⟩,Z3268⟩,⟨⟨Z773,(R (R Z4850 u8 8) u72 72),Z773,Z773⟩,⟨Z1640,Z6666,Z1640,Z1640⟩,⟨(R u116 Z2689 116),(R (R Z7667 u44 44) u108 108),(R u116 Z2689 116),(R u116 Z2689 116)⟩,Z3432⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3512,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z810,(R (R Z4887 u8 8) u72 72),Z810,Z810⟩,⟨(R (R u98 (R Z1759 u97 97) 98) u102 102),Z6730,(R (R u98 (R Z1759 u97 97) 98) u102 102),(R (R u98 (R Z1759 u97 97) 98) u102 102)⟩,⟨Z2784,(R (R Z7776 u44 44) u108 108),Z2784,Z2784⟩⟩,⟨⟨(R (R Z297 u72 72) u102 102),Z3784,(R (R Z297 u72 72) u102 102),(R (R Z297 u72 72) u102 102)⟩,⟨(R u21 Z1164 21),(R Z5424 u22 22),(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨Z2011,Z6909,Z2011,Z2011⟩,(R u121 Z2932 121)⟩,⟨⟨Z582,Z4178,Z582,Z582⟩,⟨(R u91 Z1379 91),Z6066,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2342,Z7143,Z2342,Z2342⟩,Z3177⟩,⟨⟨Z711,(R (R (R Z4784 u8 8) u22 22) u72 72),Z711,Z711⟩,⟨Z1534,Z6450,Z1534,Z1534⟩,⟨(R Z2482 u108 108),Z7365,(R Z2482 u108 108),(R Z2482 u108 108)⟩,Z3303⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3575,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R u18 (R Z908 u17 17) 18) u22 22),Z4932,(R (R u18 (R Z908 u17 17) 18) u22 22),(R (R u18 (R Z908 u17 17) 18) u22 22)⟩,⟨(R Z1817 u97 97),Z6771,(R Z1817 u97 97),(R Z1817 u97 97)⟩,⟨Z2815,(R (R Z7802 u44 44) u108 108),Z2815,Z2815⟩⟩,⟨⟨(R u1 Z411 1),Z3860,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R Z1200 u85 85),Z5735,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u121 Z2096 121),Z6945,(R u121 Z2096 121),(R u121 Z2096 121)⟩,(R u57 Z2950 57)⟩,⟨⟨Z621,(R Z4366 u22 22),Z621,Z621⟩,⟨(R u27 Z1396 27),Z6134,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R Z2379 u102 102),Z7173,(R Z2379 u102 102),(R Z2379 u102 102)⟩,Z3203⟩,⟨⟨Z727,(R (R Z4813 u8 8) u72 72),Z727,Z727⟩,⟨(R u27 Z1558 27),Z6578,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u116 (R u98 Z2570 98) 116),(R Z7396 u54 54),(R u116 (R u98 Z2570 98) 116),(R u116 (R u98 Z2570 98) 116)⟩,Z3337⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3645,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u116 Z1022 116),Z5115,(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨(R u37 Z1882 37),Z6823,(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨Z2867,(R Z7841 u54 54),Z2867,Z2867⟩⟩,⟨⟨Z481,(R (R Z3974 u8 8) u72 72),Z481,Z481⟩,⟨(R Z1248 u72 72),Z5871,(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨Z2170,(R (R (R Z7019 u44 44) u54 54) u108 108),Z2170,Z2170⟩,(R u57 (R u27 Z3003 27) 57)⟩,⟨⟨Z673,Z4710,Z673,Z673⟩,⟨(R u91 Z1428 91),Z6202,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2418,(R (R Z7241 u44 44) u108 108),Z2418,Z2418⟩,Z3246⟩,⟨⟨Z755,(R (R Z4835 u8 8) u72 72),Z755,Z755⟩,⟨(R u91 Z1597 91),(R (R Z6636 u44 44) u108 108),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2632,(R (R Z7472 u44 44) u108 108),Z2632,Z2632⟩,Z3384⟩⟩,⟨⟨⟨(R Z189 u72 72),Z3719,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R (R Z1142 u82 82) u85 85),Z5177,(R (R Z1142 u82 82) u85 85),(R (R Z1142 u82 82) u85 85)⟩,⟨(R u37 Z1969 37),(R (R Z6867 u44 44) u108 108),(R u37 Z1969 37),(R u37 Z1969 37)⟩,(R u116 Z2896 116)⟩,⟨⟨(R u27 Z518 27),(R (R Z4034 u8 8) u72 72),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u18 Z1321 18),(R (R Z6004 u44 44) u108 108),(R u18 Z1321 18),(R u18 Z1321 18)⟩,⟨(R u37 Z2285 37),(R (R Z7061 u44 44) u108 108),(R u37 Z2285 37),(R u37 Z2285 37)⟩,(R u57 Z3112 57)⟩,⟨⟨Z689,(R (R Z4749 u8 8) u72 72),Z689,Z689⟩,⟨Z1500,(R (R Z6265 u44 44) u108 108),Z1500,Z1500⟩,⟨Z2444,(R Z7290 u54 54),Z2444,Z2444⟩,Z3272⟩,⟨⟨Z777,(R (R Z4854 u8 8) u72 72),Z777,Z777⟩,⟨Z1644,Z6686,Z1644,Z1644⟩,⟨(R u116 Z2695 116),(R (R Z7672 u44 44) u108 108),(R u116 Z2695 116),(R u116 Z2695 116)⟩,Z3443⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3522,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z822,(R (R Z4892 u8 8) u72 72),Z822,Z822⟩,⟨Z1765,Z6742,Z1765,Z1765⟩,⟨Z2794,(R (R Z7781 u44 44) u108 108),Z2794,Z2794⟩⟩,⟨⟨(R (R Z322 u5 5) u8 8),Z3823,(R (R Z322 u5 5) u8 8),(R (R Z322 u5 5) u8 8)⟩,⟨Z1180,(R Z5481 u22 22),Z1180,Z1180⟩,⟨(R (R Z2034 u8 8) u38 38),Z6917,(R (R Z2034 u8 8) u38 38),(R (R Z2034 u8 8) u38 38)⟩,(R u121 Z2937 121)⟩,⟨⟨Z592,Z4210,Z592,Z592⟩,⟨(R u91 Z1383 91),(R (R Z6075 u44 44) u108 108),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R Z2351 u38 38),Z7151,(R Z2351 u38 38),(R Z2351 u38 38)⟩,Z3186⟩,⟨⟨Z715,(R (R Z4788 u8 8) u72 72),Z715,Z715⟩,⟨Z1539,Z6486,Z1539,Z1539⟩,⟨(R Z2486 u108 108),Z7371,(R Z2486 u108 108),(R Z2486 u108 108)⟩,Z3311⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),Z3598,(R u98 (R u65 Z70 65) 98),(R u98 (R u65 Z70 65) 98)⟩,⟨(R u91 Z967 91),Z4984,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u98 Z1845 98),Z6777,(R u98 Z1845 98),(R u98 Z1845 98)⟩,⟨Z2830,(R (R (R Z7820 u44 44) u54 54) u108 108),Z2830,Z2830⟩⟩,⟨⟨Z429,Z3864,Z429,Z429⟩,⟨Z1210,Z5748,Z1210,Z1210⟩,⟨(R u121 Z2109 121),(R Z6979 u54 54),(R u121 Z2109 121),(R u121 Z2109 121)⟩,(R u57 Z2955 57)⟩,⟨⟨(R Z640 u5 5),Z4502,(R Z640 u5 5),(R Z640 u5 5)⟩,⟨(R u27 Z1400 27),(R (R Z6142 u44 44) u108 108),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2383,(R (R Z7181 u44 44) u108 108),Z2383,Z2383⟩,Z3207⟩,⟨⟨Z733,(R (R Z4820 u8 8) u72 72),Z733,Z733⟩,⟨(R u27 Z1565 27),(R Z6592 u54 54),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u116 (R u98 Z2581 98) 116),(R (R Z7437 u44 44) u108 108),(R u116 (R u98 Z2581 98) 116),(R u116 (R u98 Z2581 98) 116)⟩,Z3352⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3666,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u116 Z1034 116),Z5125,(R u116 Z1034 116),(R u116 Z1034 116)⟩,⟨(R u101 Z1895 101),Z6833,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R (R Z2881 u52 52) u54 54),(R Z7852 u54 54),(R (R Z2881 u52 52) u54 54),(R (R Z2881 u52 52) u54 54)⟩⟩,⟨⟨Z491,(R (R (R Z3990 u8 8) u22 22) u72 72),Z491,Z491⟩,⟨(R Z1252 u72 72),Z5956,(R Z1252 u72 72),(R Z1252 u72 72)⟩,⟨(R Z2194 u44 44),Z7025,(R Z2194 u44 44),(R Z2194 u44 44)⟩,(R u121 (R u91 Z3029 91) 121)⟩,⟨⟨Z677,Z4726,Z677,Z677⟩,⟨(R u21 Z1449 21),Z6210,(R u21 Z1449 21),(R u21 Z1449 21)⟩,⟨Z2427,(R Z7262 u54 54),Z2427,Z2427⟩,Z3258⟩,⟨⟨Z760,(R (R Z4839 u8 8) u72 72),Z760,Z760⟩,⟨Z1621,(R (R (R Z6644 u44 44) u54 54) u108 108),Z1621,Z1621⟩,⟨(R u116 Z2676 116),Z7481,(R u116 Z2676 116),(R u116 Z2676 116)⟩,Z3390⟩⟩,⟨⟨⟨(R Z193 u72 72),Z3743,(R Z193 u72 72),(R Z193 u72 72)⟩,⟨(R Z1147 u82 82),(R Z5208 u22 22),(R Z1147 u82 82),(R Z1147 u82 82)⟩,⟨(R u37 Z1973 37),Z6872,(R u37 Z1973 37),(R u37 Z1973 37)⟩,Z2900⟩,⟨⟨(R u91 Z541 91),Z4050,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨Z1330,Z6024,Z1330,Z1330⟩,⟨(R u101 Z2310 101),Z7074,(R u101 Z2310 101),(R u101 Z2310 101)⟩,(R u121 Z3136 121)⟩,⟨⟨Z699,(R (R Z4756 u8 8) u72 72),Z699,Z699⟩,⟨Z1506,Z6270,Z1506,Z1506⟩,⟨Z2451,(R (R Z7300 u44 44) u108 108),Z2451,Z2451⟩,Z3277⟩,⟨⟨Z787,(R (R Z4858 u8 8) u72 72),Z787,Z787⟩,⟨Z1649,(R Z6707 u54 54),Z1649,Z1649⟩,⟨(R u116 Z2699 116),Z7699,(R u116 Z2699 116),(R u116 Z2699 116)⟩,Z3449⟩⟩⟩,⟨⟨⟨⟨Z35,Z3543,Z35,Z35⟩,⟨(R Z827 u72 72),(R (R Z4899 u8 8) u72 72),(R Z827 u72 72),(R Z827 u72 72)⟩,⟨Z1788,Z6753,Z1788,Z1788⟩,⟨(R Z2803 u102 102),(R Z7788 u54 54),(R Z2803 u102 102),(R Z2803 u102 102)⟩⟩,⟨⟨Z343,Z3829,Z343,Z343⟩,⟨Z1184,(R Z5505 u22 22),Z1184,Z1184⟩,⟨(R (R Z2059 u72 72) u102 102),(R (R Z6925 u44 44) u108 108),(R (R Z2059 u72 72) u102 102),(R (R Z2059 u72 72) u102 102)⟩,(R u121 Z2942 121)⟩,⟨⟨Z608,(R Z4326 u22 22),Z608,Z608⟩,⟨(R u91 Z1388 91),Z6084,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2361,(R (R Z7156 u44 44) u108 108),Z2361,Z2361⟩,Z3194⟩,⟨⟨Z719,(R (R Z4797 u8 8) u72 72),Z719,Z719⟩,⟨Z1546,(R (R Z6506 u44 44) u108 108),Z1546,Z1546⟩,⟨(R u121 Z2516 121),(R (R Z7378 u44 44) u108 108),(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3316⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3613,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u91 Z979 91),Z5066,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1851,(R (R Z6786 u44 44) u108 108),Z1851,Z1851⟩,⟨Z2847,(R (R Z7825 u44 44) u108 108),Z2847,Z2847⟩⟩,⟨⟨(R u65 Z443 65),Z3874,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R (R Z1225 u8 8) u22 22),Z5847,(R (R Z1225 u8 8) u22 22),(R (R Z1225 u8 8) u22 22)⟩,⟨(R u98 Z2148 98),(R Z7006 u54 54),(R u98 Z2148 98),(R u98 Z2148 98)⟩,(R u121 Z2975 121)⟩,⟨⟨Z648,Z4542,Z648,Z648⟩,⟨(R u27 Z1404 27),(R Z6158 u54 54),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2401,(R (R Z7195 u44 44) u108 108),Z2401,Z2401⟩,Z3211⟩,⟨⟨Z738,(R (R Z4824 u8 8) u72 72),Z738,Z738⟩,⟨(R u91 Z1580 91),(R (R Z6604 u44 44) u108 108),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2613,(R Z7458 u54 54),Z2613,Z2613⟩,Z3359⟩⟩,⟨⟨⟨Z161,Z3690,Z161,Z161⟩,⟨(R (R u21 (R (R Z1063 u5 5) u17 17) 21) u22 22),Z5141,(R (R u21 (R (R Z1063 u5 5) u17 17) 21) u22 22),(R (R u21 (R (R Z1063 u5 5) u17 17) 21) u22 22)⟩,⟨(R u101 Z1902 101),Z6850,(R u101 Z1902 101),(R u101 Z1902 101)⟩,Z2888⟩,⟨⟨Z498,(R (R Z4002 u8 8) u72 72),Z498,Z498⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5966,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R Z2219 u108 108),(R Z7035 u54 54),(R Z2219 u108 108),(R Z2219 u108 108)⟩,Z3052⟩,⟨⟨Z681,(R (R Z4735 u8 8) u72 72),Z681,Z681⟩,⟨Z1476,(R Z6224 u54 54),Z1476,Z1476⟩,⟨Z2432,Z7267,Z2432,Z2432⟩,Z3263⟩,⟨⟨Z768,(R (R Z4846 u8 8) u72 72),Z768,Z768⟩,⟨Z1629,(R (R Z6648 u44 44) u108 108),Z1629,Z1629⟩,⟨(R u116 Z2683 116),(R (R Z7653 u44 44) u108 108),(R u116 Z2683 116),(R u116 Z2683 116)⟩,Z3413⟩⟩,⟨⟨⟨Z247,Z3750,Z247,Z247⟩,⟨(R u21 Z1151 21),Z5294,(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨(R u101 Z1987 101),Z6893,(R u101 Z1987 101),(R u101 Z1987 101)⟩,(R u116 Z2904 116)⟩,⟨⟨(R u91 Z550 91),Z4122,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R Z1355 u82 82),Z6038,(R Z1355 u82 82),(R Z1355 u82 82)⟩,⟨(R u101 Z2317 101),(R (R Z7111 u44 44) u108 108),(R u101 Z2317 101),(R u101 Z2317 101)⟩,(R u121 Z3143 121)⟩,⟨⟨Z703,(R (R Z4766 u8 8) u72 72),Z703,Z703⟩,⟨(R Z1521 u22 22),Z6288,(R Z1521 u22 22),(R Z1521 u22 22)⟩,⟨Z2465,Z7306,Z2465,Z2465⟩,Z3282⟩,⟨⟨(R Z798 u8 8),(R (R Z4872 u8 8) u72 72),(R Z798 u8 8),(R Z798 u8 8)⟩,⟨Z1653,Z6720,Z1653,Z1653⟩,⟨(R u37 (R u21 Z2720 21) 37),(R (R Z7712 u44 44) u108 108),(R u37 (R u21 Z2720 21) 37),(R u37 (R u21 Z2720 21) 37)⟩,Z3472⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27912 ok27912)
