import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1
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
private def s31084 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 3441009) (lf 155655) (lf 155655)) (node (lf 1315079681179164706) (lf 8265006135112823734324) (lf 1315079681179164706) (lf 1315079681179164706)) (node (lf 1613893) (lf 6493947545257412608012) (lf 1613893) (lf 1613893)) (lf 1639378441399517284)) (node (node (lf 13758603405) (lf 1026927927893983260) (lf 13758603405) (lf 13758603405)) (node (lf 1548429) (lf 98415686500364) (lf 1548429) (lf 1548429)) (node (lf 5704933395) (lf 8191093043734633545754) (lf 5704933395) (lf 5704933395)) (lf 206716307161144)) (node (node (lf 10805780631) (lf 1135032463510175844) (lf 10805780631) (lf 10805780631)) (node (lf 466983) (lf 936847140595564592) (lf 466983) (lf 466983)) (node (lf 14698569883) (lf 792723699068698660) (lf 14698569883) (lf 14698569883)) (lf 3547567)) (node (node (lf 2214846491) (lf 837753101628162072) (lf 2214846491) (lf 2214846491)) (node (lf 12953559227) (lf 6493884492663606050824) (lf 12953559227) (lf 12953559227)) (node (lf 1843421) (lf 1062957271447289924) (lf 1843421) (lf 1843421)) (lf 3375425))) (node (node (node (lf 873787397950718084) (lf 3506553) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 3154436131) (lf 16576462899) (lf 3154436131) (lf 3154436131)) (node (lf 14027399365) (lf 8707583855704349605900) (lf 14027399365) (lf 14027399365)) (lf 1007733)) (node (node (lf 114910844690577) (lf 109964250431534) (lf 114910844690577) (lf 114910844690577)) (node (lf 1450159) (lf 806241100657721370) (lf 1450159) (lf 1450159)) (node (lf 1810645) (lf 8707745992987516633114) (lf 1810645) (lf 1810645)) (lf 68726792364093)) (node (node (lf 1269787) (lf 1008892088102420508) (lf 1269787) (lf 1269787)) (node (lf 2023591) (lf 936852084572684348) (lf 2023591) (lf 2023591)) (node (lf 139103053652125) (lf 990882084149575716) (lf 139103053652125) (lf 139103053652125)) (lf 3293455)) (node (node (lf 122606218076311) (lf 9371702679952213475356) (lf 122606218076311) (lf 122606218076311)) (node (lf 4362592303) (lf 8191047997842755108872) (lf 4362592303) (lf 4362592303)) (node (lf 1876069) (lf 8707863122861712195676) (lf 1876069) (lf 1876069)) (lf 3195211))) (node (node (node (lf 188423) (lf 107212853870620) (lf 188423) (lf 188423)) (node (lf 31338833158153) (lf 806241099449761800) (lf 31338833158153) (lf 31338833158153)) (node (lf 1794243) (lf 7231970430594467725324) (lf 1794243) (lf 1794243)) (lf 1859795)) (node (node (lf 12147957907) (lf 1008913531397734458) (lf 12147957907) (lf 12147957907)) (node (lf 11879702673) (lf 135800424022048) (lf 11879702673) (lf 11879702673)) (node (lf 14430150857) (lf 8117306070738196004896) (lf 14430150857) (lf 14430150857)) (lf 139104664527069)) (node (node (lf 18143888236557) (lf 95667176210478) (lf 18143888236557) (lf 18143888236557)) (node (lf 12953526441) (lf 999906881429028932) (lf 12953526441) (lf 12953526441)) (node (lf 12913153249393756520478) (lf 7674728336952530599984) (lf 12913153249393756520478) (lf 12913153249393756520478)) (lf 3211553)) (node (node (lf 53330676293657) (lf 8265096193911231774748) (lf 53330676293657) (lf 53330676293657)) (node (lf 17114325151) (lf 8117306057544056471560) (lf 17114325151) (lf 17114325151)) (lf 15906676901) (lf 3539287))) (node (node (node (lf 110511187435657) (lf 139651064135806) (lf 110511187435657) (lf 110511187435657)) (node (lf 101716705222793) (lf 1112477078286237708) (lf 101716705222793) (lf 101716705222793)) (node (lf 1712209) (lf 8191291194421656813580) (lf 1712209) (lf 1712209)) (lf 16980549861)) (node (node (lf 5838725143) (lf 13423370352) (lf 5838725143) (lf 5838725143)) (node (lf 1466531) (lf 936838887815667748) (lf 1466531) (lf 1466531)) (node (lf 6376104027) (lf 882793492593016864) (lf 6376104027) (lf 6376104027)) (lf 17114833089)) (node (node (lf 10537361549) (lf 13422952568) (lf 10537361549) (lf 10537361549)) (node (lf 9224227824150620029082) (lf 129750358917190) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 53332690051105) (lf 8117450201319434911804) (lf 53332690051105) (lf 53332690051105)) (lf 3309873)) (node (node (lf 8265006124671624773784) (lf 7084360459103108497438) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 106115557105825) (lf 7674728314962298044424) (lf 106115557105825) (lf 106115557105825)) (lf 15436906696) (lf 3391845)))) (node (node (node (node (lf 548883) (lf 3359091) (lf 548883) (lf 548883)) (node (lf 11342749859) (lf 98964100481076) (lf 11342749859) (lf 11342749859)) (node (lf 125908377215173) (lf 7674539165976971395084) (lf 125908377215173) (lf 125908377215173)) (lf 138554371768524)) (node (node (lf 18119770118) (lf 878304192522305566) (lf 18119770118) (lf 18119770118)) (node (lf 11879620749) (lf 936847138179645452) (lf 11879620749) (lf 11879620749)) (node (lf 51132995625029) (lf 792718201510559770) (lf 51132995625029) (lf 51132995625029)) (lf 8389615675)) (node (node (lf 10805780631) (lf 13087211632) (lf 10805780631) (lf 10805780631)) (node (lf 93696104730989123072213014) (lf 1112510066051481648) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 68725718605909) (lf 8707655926492527198244) (lf 68725718605909) (lf 68725718605909)) (lf 3227913)) (node (node (lf 6375612447) (lf 7084261378811794538524) (lf 6375612447) (lf 6375612447)) (node (lf 12953559221) (lf 7674476113383164837896) (lf 12953559221) (lf 12953559221)) (node (lf 1843409) (lf 8191345268403510935620) (lf 1843409) (lf 1843409)) (lf 3547567))) (node (node (node (lf 13221568645) (lf 3375485) (lf 13221568645) (lf 13221568645)) (node (lf 15503532199) (lf 630578722608611336) (lf 15503532199) (lf 15503532199)) (node (lf 13490495625) (lf 738667309400621068) (lf 13490495625) (lf 13490495625)) (lf 811091)) (node (node (lf 936845490254913676) (lf 878304193998700596) (lf 936845490254913676) (lf 936845490254913676)) (node (lf 1564847) (lf 936833390257528858) (lf 1564847) (lf 1564847)) (node (lf 134705007206597) (lf 1062934181703106586) (lf 134705007206597) (lf 134705007206597)) (lf 114852565098911132447113276)) (node (node (lf 10404368998033204142098) (lf 810734804009386014) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 4362543157) (lf 1062952873400696883) (lf 4362543157) (lf 4362543157)) (node (lf 9298167940976811278492) (lf 8191291207615796346916) (lf 9298167940976811278492) (lf 9298167940976811278492)) (lf 3408153)) (node (node (lf 999903581619609754) (lf 6862999529118679597084) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 8523341883) (lf 6936696422425988169736) (lf 8523341883) (lf 8523341883)) (lf 64328745918501) (lf 3244369))) (node (node (node (lf 10134560903) (lf 107214464483380) (lf 10134560903) (lf 10134560903)) (node (lf 10920724715757726105608) (lf 135798813409288) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 15906513101) (lf 8191201122429109239820) (lf 15906513101) (lf 15906513101)) (lf 2007157)) (node (node (lf 14295670937) (lf 1144021520219095098) (lf 14295670937) (lf 14295670937)) (node (lf 12953460905) (lf 990890335050367008) (lf 12953460905) (lf 12953460905)) (node (lf 14430052505) (lf 7231916398394055458848) (lf 14430052505) (lf 14430052505)) (lf 2089087)) (node (node (lf 51129237069837) (lf 98965711093812) (lf 51129237069837) (lf 51129237069837)) (node (lf 1531963) (lf 114354578571315) (lf 1531963) (lf 1531963)) (node (lf 140202833862815) (lf 936845484885590064) (lf 140202833862815) (lf 140202833862815)) (lf 3195173)) (node (node (lf 106113677910173) (lf 9371900838335818137628) (lf 106113677910173) (lf 106113677910173)) (node (lf 35738221944865) (lf 7231916385199915925512) (lf 35738221944865) (lf 35738221944865)) (lf 130307497435301) (lf 3293533))) (node (node (node (lf 7379454313395251101828) (lf 1026927927625547800) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 6789194545579406164104) (lf 1112479277309526028) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 184725470445649) (lf 8707863078881247084556) (lf 184725470445649) (lf 184725470445649)) (lf 16443547829)) (node (node (lf 14429642899) (lf 1008922877850550356) (lf 14429642899) (lf 14429642899)) (node (lf 93091568025198314593337380) (lf 1062947929356861476) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 6376087635) (lf 8707745996286051516448) (lf 6376087635) (lf 6376087635)) (lf 17047716032)) (node (node (lf 121506572230797) (lf 123154966970464) (lf 121506572230797) (lf 121506572230797)) (node (lf 68723839311931) (lf 999913478498795600) (lf 68723839311931) (lf 68723839311931)) (node (lf 1585320401457348640) (lf 990895278289109052) (lf 1585320401457348640) (lf 1585320401457348640)) (lf 3522869)) (node (node (lf 1335331) (lf 1134993975838441502) (lf 1335331) (lf 1335331)) (node (lf 12953526449) (lf 936823494653034504) (lf 12953526449) (lf 12953526449)) (lf 15436677288) (lf 3424615)))) (node (node (node (node (lf 1335429) (lf 3539315) (lf 1335429) (lf 1335429)) (node (lf 15369314469) (lf 1008908578629353530) (lf 15369314469) (lf 15369314469)) (node (lf 8412634141899923931268) (lf 6051252709085342334988) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 17047535790)) (node (node (lf 97316510998665) (lf 107212987826206) (lf 97316510998665) (lf 97316510998665)) (node (lf 12684927117) (lf 1112510063635562508) (lf 12684927117) (lf 12684927117)) (node (lf 1531287651155091524) (lf 7674692296060883664922) (lf 1531287651155091524) (lf 1531287651155091524)) (lf 17114833147)) (node (node (lf 1319065) (lf 1026904287588679704) (lf 1319065) (lf 1319065)) (node (lf 2023609) (lf 882808885621522483) (lf 2023609) (lf 2023609)) (node (lf 68725718556701) (lf 8191201135623248773156) (lf 68725718556701) (lf 68725718556701)) (lf 3244301)) (node (node (lf 6375596055) (lf 711654510547943452) (lf 6375596055) (lf 6375596055)) (node (lf 16980123837) (lf 5903651732698609958920) (lf 16980123837) (lf 16980123837)) (node (lf 1859683) (lf 999913472794427462) (lf 1859683) (lf 1859683)) (lf 3260741))) (node (node (node (lf 1351813) (lf 3539325) (lf 1351813) (lf 1351813)) (node (lf 15503581351) (lf 1112473779482869768) (lf 15503581351) (lf 15503581351)) (node (lf 1646729) (lf 8707601870102859120652) (lf 1646729) (lf 1646729)) (lf 2007267)) (node (node (lf 1812127763) (lf 1026927929504596020) (lf 1812127763) (lf 1812127763)) (node (lf 62126769446959) (lf 1112479278651703328) (lf 62126769446959) (lf 62126769446959)) (node (lf 52232641470535) (lf 8191345245313766752282) (lf 52232641470535) (lf 52232641470535)) (lf 16980598973)) (node (node (lf 102815008792731) (lf 86871083188254) (lf 102815008792731) (lf 102815008792731)) (node (lf 4362543129) (lf 107764152582212) (lf 4362543129) (lf 4362543129)) (node (lf 53332690034775) (lf 8707863092075386617892) (lf 53332690034775) (lf 53332690034775)) (lf 3195163)) (node (node (lf 18144022470681) (lf 9297969746852769595420) (lf 18144022470681) (lf 18144022470681)) (node (lf 12953575611) (lf 8117288043145546956808) (lf 12953575611) (lf 12953575611)) (lf 13134604257418382426148) (lf 3391829))) (node (node (node (lf 22541666164743) (lf 116561319952468) (lf 22541666164743) (lf 22541666164743)) (node (lf 97318121824393) (lf 1112503466297262088) (lf 97318121824393) (lf 97318121824393)) (node (lf 13758931085) (lf 8117450174931155845132) (lf 13758931085) (lf 13758931085)) (lf 8121131061)) (node (node (lf 954848893111255172) (lf 105560633008192) (lf 954848893111255172) (lf 954848893111255172)) (node (lf 864788446912512144) (lf 1062937480976498720) (lf 864788446912512144) (lf 864788446912512144)) (node (lf 15101141145) (lf 8191147090228696973344) (lf 15101141145) (lf 15101141145)) (lf 2089211)) (node (node (lf 51131384602653) (lf 1008911879311720512) (lf 51131384602653) (lf 51131384602653)) (node (lf 11585104750433446281242) (lf 120958292295750) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 9371954918371161194702) (lf 8117504237917893689392) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 3424553)) (node (node (lf 106113677893777) (lf 9371954881531346681884) (lf 106113677893777) (lf 106113677893777)) (node (lf 11806208975238511067168) (lf 8191147077034557440008) (lf 11806208975238511067168) (lf 11806208975238511067168)) (lf 1612353544697692198) (lf 3277151))) (node (node (node (lf 1155085) (lf 878297595318222876) (lf 1155085) (lf 1155085)) (node (lf 12483674274) (lf 1112485874379390988) (lf 12483674274) (lf 12483674274)) (node (lf 1008921229322191048) (lf 7231844337501482516506) (lf 1008921229322191048) (lf 1008921229322191048)) (lf 1040503)) (node (node (lf 7895918115861830975622) (lf 1035945575126450262) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 12685090997) (lf 846773494955343920) (lf 12685090997) (lf 12685090997)) (node (lf 8255135771) (lf 1062937480237989920) (lf 8255135771) (lf 8255135771)) (lf 16913268928)) (node (node (lf 14832378013) (lf 125353990226020) (lf 14832378013) (lf 14832378013)) (node (lf 35738221977629) (lf 1062963869255565392) (lf 35738221977629) (lf 35738221977629)) (node (lf 15101321437) (lf 8191291220809935880252) (lf 15101321437) (lf 15101321437)) (lf 3473719)) (node (node (lf 11208532131) (lf 9297969753449839362088) (lf 11208532131) (lf 11208532131)) (node (lf 1597507) (lf 8117504215927661133832) (lf 1597507) (lf 1597507)) (lf 1630370142566047842) (lf 3441003)))) (node (node (node (node (lf 1597575) (lf 3408249) (lf 1597575) (lf 1597575)) (node (lf 15369281669) (lf 9298167925027583557696) (lf 15369281669) (lf 15369281669)) (node (lf 1468220762288046086) (lf 720652910891106316) (lf 1468220762288046086) (lf 1468220762288046086)) (lf 62129722499121)) (node (node (lf 114910844559501) (lf 1026927928699289640) (lf 114910844559501) (lf 114910844559501)) (node (lf 1433647) (lf 1112518859728715788) (lf 1433647) (lf 1433647)) (node (lf 121510330785989) (lf 882790194058133530) (lf 121510330785989) (lf 121510330785989)) (lf 16846119099)) (node (node (lf 101715631349897) (lf 810733704497758236) (lf 101715631349897) (lf 101715631349897)) (node (lf 1564839) (lf 103358791122995) (lf 1564839) (lf 1564839)) (node (lf 12839492372788973043740) (lf 8117450188125295378468) (lf 12839492372788973043740) (lf 12839492372788973043740)) (lf 3162383)) (node (node (lf 105014166282395) (lf 7822176177757792567324) (lf 105014166282395) (lf 105014166282395)) (node (lf 16980091037) (lf 7231817306008113594376) (lf 16980091037) (lf 16980091037)) (node (lf 7181492323) (lf 1062971565098647622) (lf 7181492323) (lf 7181492323)) (lf 3211591))) (node (node (node (lf 73735) (lf 3473791) (lf 73735) (lf 73735)) (node (lf 22542605918217) (lf 1112477078017802248) (lf 22542605918217) (lf 22542605918217)) (node (lf 1679555) (lf 7674638245168773726220) (lf 1679555) (lf 1679555)) (lf 2023651)) (node (node (lf 1269907) (lf 1135014320561684532) (lf 1269907) (lf 1269907)) (node (lf 1369155863667154990) (lf 882803943993278496) (lf 1369155863667154990) (lf 1369155863667154990)) (node (lf 14967038163) (lf 6936714450018637217824) (lf 14967038163) (lf 14967038163)) (lf 16980549821)) (node (node (lf 981886983952629915) (lf 864783497096069160) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 8120639513) (lf 990899676335603763) (lf 8120639513) (lf 8120639513)) (node (lf 69825498701855) (lf 8117414165925346115632) (lf 69825498701855) (lf 69825498701855)) (lf 3490077)) (node (node (lf 53330676293663) (lf 837755300651417628) (lf 53330676293663) (lf 53330676293663)) (node (lf 12819325087) (lf 6936714436824497684488) (lf 12819325087) (lf 12819325087)) (lf 15369789605) (lf 3408215))) (node (node (node (lf 145138219417609) (lf 126456924602470) (lf 145138219417609) (lf 145138219417609)) (node (lf 11879653541) (lf 1112518859460280328) (lf 11879653541) (lf 11879653541)) (node (lf 8707854109071898083468) (lf 990868890010042380) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 7852564565)) (node (node (lf 954862087519273092) (lf 117661167542358) (lf 954862087519273092) (lf 954862087519273092)) (node (lf 417827) (lf 882795694904606756) (lf 417827) (lf 417827)) (node (lf 117661972889752) (lf 7674692299359418548256) (lf 117661972889752) (lf 117661972889752)) (lf 17114587327)) (node (node (lf 10805813403) (lf 1135012668878323776) (lf 10805813403) (lf 10805813403)) (node (lf 16845873339) (lf 122057803939910) (lf 16845873339) (lf 16845873339)) (node (lf 9371954918370892693662) (lf 8707854091473201627184) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 3522863)) (node (node (lf 123708011454617) (lf 1144000075715706908) (lf 123708011454617) (lf 123708011454617)) (node (lf 12953575601) (lf 7674692286165279014920) (lf 12953575601) (lf 12953575601)) (lf 15504023753) (lf 3408225))) (node (node (node (lf 17985404941) (lf 109964250284060) (lf 17985404941) (lf 17985404941)) (node (lf 1941681) (lf 882803942651101196) (lf 1941681) (lf 1941681)) (node (lf 1008921229322158224) (lf 8707583863400931000346) (lf 1008921229322158224) (lf 1008921229322158224)) (lf 2023655)) (node (node (lf 1261025489527685128) (lf 123158389456992) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 16443220149) (lf 98418102419504) (lf 16443220149) (lf 16443220149)) (node (lf 14832853147) (lf 8707854082677108604960) (lf 14832853147) (lf 14832853147)) (lf 3252619)) (node (node (lf 14832345229) (lf 139647641436280) (lf 14832345229) (lf 14832345229)) (node (lf 11658630518499585720348) (lf 1112518865231642718) (lf 11658630518499585720348) (lf 11658630518499585720348)) (node (lf 15101321377) (lf 8707863105269526151228) (lf 15101321377) (lf 15101321377)) (lf 3506491)) (node (node (lf 1859747) (lf 1134999473396514856) (lf 1859747) (lf 1859747)) (node (lf 811075) (lf 8707854069482969071624) (lf 811075) (lf 811075)) (lf 68726792478821) (lf 3309933))))) (node (node (node (node (node (lf 286727) (lf 3457393) (lf 286727) (lf 286727)) (node (lf 1315106069458231330) (lf 8412580087702768582708) (lf 1315106069458231330) (lf 1315106069458231330)) (node (lf 1459221260487139394) (lf 6936669403027247153164) (lf 1459221260487139394) (lf 1459221260487139394)) (lf 1639378441600868452)) (node (node (lf 918820095555379332) (lf 107212853608476) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 1941693) (lf 76973800472588) (lf 1941693) (lf 1941693)) (node (lf 14430150867) (lf 8707601877799440515098) (lf 14430150867) (lf 14430150867)) (lf 2056315)) (node (node (lf 10268893321) (lf 126456924340326) (lf 10268893321) (lf 10268893321)) (node (lf 466967) (lf 936845487502917680) (lf 466967) (lf 466967)) (node (lf 16846119067) (lf 7674638258362913259556) (lf 16846119067) (lf 16846119067)) (lf 3383707)) (node (node (lf 52229017165851) (lf 1134990677303558168) (lf 52229017165851) (lf 52229017165851)) (node (lf 106115557187741) (lf 6936606350433440595976) (lf 106115557187741) (lf 106115557187741)) (node (lf 15101304993) (lf 8117504248913009967172) (lf 15101304993) (lf 15101304993)) (lf 3408193))) (node (node (node (lf 9463472261) (lf 3539321) (lf 9463472261) (lf 9463472261)) (node (lf 6912598055) (lf 12013461574) (lf 6912598055) (lf 6912598055)) (node (lf 114912455598217) (lf 6493992581253686394892) (lf 114912455598217) (lf 114912455598217)) (lf 958547)) (node (node (lf 792721505079361672) (lf 1026927929101942830) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 11879702695) (lf 882803943590625306) (lf 11879702695) (lf 11879702695)) (node (lf 16443416773) (lf 936833390257684506) (lf 16443416773) (lf 16443416773)) (lf 14020088513050675347548)) (node (node (lf 17044376608787) (lf 85771571560476) (lf 17044376608787) (lf 17044376608787)) (node (lf 2023575) (lf 1112503469786923068) (lf 2023575) (lf 2023575)) (node (lf 9298167940976811344076) (lf 999889283538534436) (lf 9298167940976811344076) (lf 9298167940976811344076)) (lf 3326223)) (node (node (lf 122608365592731) (lf 7822203199355556839452) (lf 122608365592731) (lf 122608365592731)) (node (lf 4362592287) (lf 8707556831907562078216) (lf 4362592287) (lf 4362592287)) (lf 59930162520133) (lf 3342667))) (node (node (node (lf 319495) (lf 107212988088350) (lf 319495) (lf 319495)) (node (lf 31339370061833) (lf 74771488727048) (lf 31339370061833) (lf 31339370061833)) (node (lf 119860593524930) (lf 846753700457709580) (lf 119860593524930) (lf 119860593524930)) (lf 1859763)) (node (node (lf 12147990681) (lf 1026927929907249210) (lf 12147990681) (lf 12147990681)) (node (lf 106114751783081) (lf 936836688792412192) (lf 106114751783081) (lf 106114751783081)) (node (lf 14430150809) (lf 8191093047033168429088) (lf 14430150809) (lf 14430150809)) (lf 139104664395965)) (node (node (lf 33537319477275) (lf 864790094165835828) (lf 33537319477275) (lf 33537319477275)) (node (lf 12953526425) (lf 1112511166905303108) (lf 12953526425) (lf 12953526425)) (node (lf 12913288357932669026334) (lf 8117450194722365145136) (lf 12913288357932669026334) (lf 12913288357932669026334)) (lf 3277089)) (node (node (lf 10625756950164884652056) (lf 8412670146501176623132) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 1581121) (lf 8191093033839028895752) (lf 1581121) (lf 1581121)) (lf 16443547845) (lf 3178845))) (node (node (node (lf 110512261177481) (lf 878287699444989976) (lf 110512261177481) (lf 110512261177481)) (node (lf 12416589993) (lf 738667308125552652) (lf 12416589993) (lf 12416589993)) (node (lf 184725470445649) (lf 8707800028486463782924) (lf 184725470445649) (lf 184725470445649)) (lf 16980549845)) (node (node (lf 10671562903) (lf 13423370360) (lf 10671562903) (lf 10671562903)) (node (lf 1466515) (lf 936847139790258212) (lf 1466515) (lf 1466515)) (node (lf 6241869907) (lf 7674728328156437577760) (lf 6241869907) (lf 6241869907)) (lf 17114603713)) (node (node (lf 12684861595) (lf 117657408766038) (lf 12684861595) (lf 12684861595)) (node (lf 1548349) (lf 135805524607046) (lf 1548349) (lf 1548349)) (node (lf 53332689952801) (lf 8191237177614407335996) (lf 53332689952801) (lf 53332689952801)) (lf 3326257)) (node (node (lf 8265006124671624773776) (lf 810734802398773278) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 12953559217) (lf 8117450172732132589576) (lf 12953559217) (lf 12953559217)) (lf 15436906664) (lf 3457381)))) (node (node (node (node (lf 1161964990027153414) (lf 3391859) (lf 1161964990027153414) (lf 1161964990027153414)) (node (lf 12148056227) (lf 1135006070466281524) (lf 12148056227) (lf 12148056227)) (node (lf 125908377247941) (lf 8117261023746805940236) (lf 125908377247941) (lf 125908377247941)) (lf 17114652879)) (node (node (lf 18119770142) (lf 109964250300446) (lf 18119770142) (lf 18119770142)) (node (lf 12685025421) (lf 936825696293617676) (lf 12685025421) (lf 12685025421)) (node (lf 64327672045637) (lf 7674638252865355120666) (lf 64327672045637) (lf 64327672045637)) (lf 8523833451)) (node (node (lf 10268893321) (lf 138551552344176) (lf 10268893321) (lf 10268893321)) (node (lf 1515699) (lf 999895880608145456) (lf 1515699) (lf 1515699)) (node (lf 68725987057749) (lf 7231970443788607258660) (lf 68725987057749) (lf 68725987057749)) (lf 3326217)) (node (node (lf 2080595991) (lf 7822131141761518780444) (lf 2080595991) (lf 2080595991)) (node (lf 106115557138589) (lf 8117197971152999383048) (lf 106115557138589) (lf 106115557138589)) (node (lf 15101206689) (lf 8707854102468317904964) (lf 15101206689) (lf 15101206689)) (lf 3178821))) (node (node (node (lf 1155205) (lf 3391869) (lf 1155205) (lf 1155205)) (node (lf 11745419427) (lf 1112466082901360648) (lf 11745419427) (lf 11745419427)) (node (lf 1712329) (lf 7674584201973245181964) (lf 1712329) (lf 1712329)) (lf 111830139851395718072385586)) (node (node (lf 936845490254913672) (lf 878307492533633076) (lf 936845490254913672) (lf 936845490254913672)) (node (lf 1450033) (lf 738678303241830432) (lf 1450033) (lf 1450033)) (node (lf 14832804037) (lf 8117504225823265783834) (lf 14832804037) (lf 14832804037)) (lf 14020088509751603462204)) (node (node (lf 10404369013426501156891) (lf 837756401773658142) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 3825639449) (lf 1062952878165819452) (lf 3825639449) (lf 3825639449)) (node (lf 9298154428528259072156) (lf 8707800041680603316260) (lf 9298154428528259072156) (lf 9298154428528259072156)) (lf 3490073)) (node (node (lf 999903581619609750) (lf 8264952078723155656732) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 4228243487) (lf 7231844327605877866504) (lf 4228243487) (lf 4228243487)) (lf 59930162274341) (lf 3260753))) (node (node (node (lf 11208302727) (lf 107214867136570) (lf 11208302727) (lf 11208302727)) (node (lf 10920724719606218145800) (lf 936823494652878856) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 14027432077) (lf 8707709956493916209164) (lf 14027432077) (lf 14027432077)) (lf 8389599349)) (node (node (lf 14295670941) (lf 109964250579008) (lf 14295670941) (lf 14295670941)) (node (lf 11879653521) (lf 1112511164489383968) (lf 11879653521) (lf 11879653521)) (node (lf 15101239497) (lf 792721500045443104) (lf 15101239497) (lf 15101239497)) (lf 1720444884832141374)) (node (node (lf 51131384569883) (lf 864793392700719162) (lf 51131384569883) (lf 51131384569883)) (node (lf 34638710399003) (lf 114361222430790) (lf 34638710399003) (lf 34638710399003)) (node (lf 140202699612375) (lf 990888681219342384) (lf 140202699612375) (lf 140202699612375)) (lf 3227941)) (node (node (lf 106113677910161) (lf 8265105201110486532124) (lf 106113677910161) (lf 106113677910161)) (node (lf 11806208975238779568176) (lf 792708305905909768) (lf 11806208975238779568176) (lf 11806208975238779568176)) (lf 134705543946405) (lf 3342685))) (node (node (node (lf 7379454317793297612932) (lf 107212585173016) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 1433763) (lf 792710503654096908) (lf 1433763) (lf 1433763)) (node (lf 123709085573265) (lf 6051252716781923729434) (lf 123709085573265) (lf 123709085573265)) (lf 16443416757)) (node (node (lf 10671546503) (lf 1035944475614822484) (lf 10671546503) (lf 10671546503)) (node (lf 11363716799950966136882) (lf 1112518861339328548) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 8255168603) (lf 936836688792567840) (lf 8255168603) (lf 8255168603)) (lf 139654889996480)) (node (node (lf 121508719730843) (lf 1135030261064368224) (lf 121508719730843) (lf 121508719730843)) (node (lf 33539064504349) (lf 1112511167710609488) (lf 33539064504349) (lf 33539064504349)) (node (lf 1585320401457250336) (lf 999902477678067772) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3359031)) (node (node (lf 2617548835) (lf 6862999535715749363752) (lf 2617548835) (lf 2617548835)) (node (lf 12953526433) (lf 990866690986786824) (lf 12953526433) (lf 12953526433)) (lf 15302459560) (lf 3457383)))) (node (node (node (node (lf 1597573) (lf 3195253) (lf 1597573) (lf 1597573)) (node (lf 125906229469349) (lf 9298167921729048674362) (lf 125906229469349) (lf 125906229469349)) (node (lf 8412670170696942895236) (lf 6493974566855176880140) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 15436726446)) (node (node (lf 114908697043081) (lf 109964250382376) (lf 114908697043081) (lf 114908697043081)) (node (lf 15906152589) (lf 999897532962947084) (lf 15906152589) (lf 15906152589)) (node (lf 14832804051) (lf 8117414153830718210074) (lf 14832804051) (lf 14832804051)) (lf 16980599003)) (node (node (lf 12416393353) (lf 711654512695427100) (lf 12416393353) (lf 12416393353)) (node (lf 1564851) (lf 882808893070671932) (lf 1564851) (lf 1564851)) (node (lf 12839492374438441861204) (lf 8707709969688055742500) (lf 12839492374438441861204) (lf 12839492374438441861204)) (lf 3260685)) (node (node (lf 6375858207) (lf 711654511084814364) (lf 6375858207) (lf 6375858207)) (node (lf 139101174472861) (lf 6051225685288554807304) (lf 139101174472861) (lf 139101174472861)) (node (lf 6913040483) (lf 1062963868517138502) (lf 6913040483) (lf 6913040483)) (lf 3293509))) (node (node (node (lf 1613957) (lf 3359103) (lf 1613957) (lf 1613957)) (node (lf 15503515783) (lf 720650710592782344) (lf 15503515783) (lf 15503515783)) (node (lf 876635) (lf 6936768482219049484300) (lf 876635) (lf 876635)) (lf 2007251)) (node (node (lf 5570256915) (lf 1035935128759353396) (lf 5570256915) (lf 5570256915)) (node (lf 62126769446953) (lf 806241101060374560) (lf 62126769446953) (lf 62126769446953)) (node (lf 52232641372183) (lf 8707854079378573721626) (lf 52232641372183) (lf 52232641372183)) (lf 139105067049149)) (node (node (lf 120409073885339) (lf 86871083253790) (lf 120409073885339) (lf 120409073885339)) (node (lf 8120705081) (lf 107760126050372) (lf 8120705081) (lf 8120705081)) (node (lf 53332690034719) (lf 7231970450385677025328) (lf 53332690034719) (lf 53332690034719)) (lf 3244315)) (node (node (lf 53328528793629) (lf 8264979100320919928860) (lf 53328528793629) (lf 53328528793629)) (node (lf 12953575599) (lf 8191075019440519381000) (lf 12953575599) (lf 12953575599)) (lf 13134604253569890156580) (lf 3473749))) (node (node (node (lf 1188972293469052934) (lf 117660831580246) (lf 1188972293469052934) (lf 1188972293469052934)) (node (lf 11879653543) (lf 1112510063367127048) (lf 11879653543) (lf 11879653543)) (node (lf 15906611405) (lf 8191237151226128269324) (lf 15906611405) (lf 15906611405)) (lf 8389566565)) (node (node (lf 954862087519273106) (lf 107215269527616) (lf 954862087519273106) (lf 954862087519273106)) (node (lf 1466419) (lf 1112518861070893088) (lf 1466419) (lf 1466419)) (node (lf 123159665344712) (lf 8707655924293503942688) (lf 123159665344712) (lf 123159665344712)) (lf 17114816735)) (node (node (lf 51131384569869) (lf 1026926277821235264) (lf 51131384569869) (lf 51131384569869)) (node (lf 12819341499) (lf 120954265763910) (lf 12819341499) (lf 12819341499)) (node (lf 8265145767599913156766) (lf 8191291214212866113584) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 3457321)) (node (node (lf 123705863938193) (lf 1026906485001322524) (lf 123705863938193) (lf 123705863938193)) (node (lf 11806208974138999439392) (lf 8707655911099364409352) (lf 11806208974138999439392) (lf 11806208974138999439392)) (lf 1892579) (lf 3318163))) (node (node (node (lf 17985404941) (lf 878300893853155356) (lf 17985404941) (lf 17985404941)) (node (lf 1450149) (lf 846775145632071692) (lf 1450149) (lf 1450149)) (node (lf 8265082710607389065360) (lf 720660607472500762) (lf 8265082710607389065360) (lf 8265082710607389065360)) (lf 974951)) (node (node (lf 1253401) (lf 117660831318102) (lf 1253401) (lf 1253401)) (node (lf 12416622757) (lf 882803945067020336) (lf 12416622757) (lf 12416622757)) (node (lf 14967087323) (lf 8117504229121800667168) (lf 14967087323) (lf 14967087323)) (lf 3162371)) (node (node (lf 121506840682637) (lf 1135032460087623780) (lf 121506840682637) (lf 121506840682637)) (node (lf 68723839311925) (lf 1112518864292118608) (lf 68723839311925) (lf 68723839311925)) (node (lf 123710025212065) (lf 8707800054874742849596) (lf 123710025212065) (lf 123710025212065)) (lf 3522871)) (node (node (lf 1351843) (lf 837761897184313384) (lf 1351843) (lf 1351843)) (node (lf 565315) (lf 8191291192222633558024) (lf 565315) (lf 565315)) (lf 1941613) (lf 3178861)))) (node (node (node (node (lf 1335443) (lf 3424633) (lf 1335443) (lf 1335443)) (node (lf 8412526037914533249156) (lf 1135033558257041510) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1468229558381068294) (lf 7674566187574735667212) (lf 1468229558381068294) (lf 1468229558381068294)) (lf 202317723697232)) (node (node (lf 97317584773257) (lf 107213658914856) (lf 97317584773257) (lf 97317584773257)) (node (lf 3288719399) (lf 720660606197432346) (lf 3288719399) (lf 3288719399)) (node (lf 14832804051) (lf 7674728324857902694426) (lf 14832804051) (lf 14832804051)) (lf 1144052860663316666)) (node (node (lf 10805780617) (lf 837755302262030364) (lf 10805780617) (lf 10805780617)) (node (lf 1564823) (lf 103366106071100) (lf 1564823) (lf 1564823)) (node (lf 139103053766869) (lf 8191237164420267802660) (lf 139103053766869) (lf 139103053766869)) (lf 3211535)) (node (node (lf 122606352326811) (lf 8264898035527627112476) (lf 122606352326811) (lf 122606352326811)) (node (lf 9298023808194401697948) (lf 693629114103578632) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 15504023779) (lf 8191345275000580702288) (lf 15504023779) (lf 15504023779)) (lf 3227975))) (node (node (node (lf 1543577607) (lf 3506559) (lf 1543577607) (lf 1543577607)) (node (lf 26940786663433) (lf 738665109102297096) (lf 26940786663433) (lf 26940786663433)) (node (lf 1794253) (lf 8117360102938608271372) (lf 1794253) (lf 1794253)) (lf 2056419)) (node (node (lf 1728659) (lf 878307492936286266) (lf 1728659) (lf 1728659)) (node (lf 1369155863667154984) (lf 1112496870838009888) (lf 1369155863667154984) (lf 1369155863667154984)) (node (lf 14967038103) (lf 7231862355198526914592) (lf 14967038103) (lf 14967038103)) (lf 16980484317)) (node (node (lf 981886983818403986) (lf 109962438246440) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 12953526453) (lf 990899682174271556) (lf 12953526453) (lf 12953526453)) (node (lf 52232909938719) (lf 8191201142220318539824) (lf 52232909938719) (lf 52232909938719)) (lf 3440927)) (node (node (lf 35736342732825) (lf 9371783744745506291740) (lf 35736342732825) (lf 35736342732825)) (node (lf 17114325179) (lf 7231862342004387381256) (lf 17114325179) (lf 17114325179)) (lf 125909316706469) (lf 3424599))) (node (node (node (lf 84122371432583) (lf 13087408240) (lf 84122371432583) (lf 84122371432583)) (node (lf 101716168319113) (lf 806229005090111500) (lf 101716168319113) (lf 101716168319113)) (node (lf 14966989007) (lf 999876089399001100) (lf 14966989007) (lf 14966989007)) (lf 7852564533)) (node (node (lf 1677910035) (lf 123158725681248) (lf 1677910035) (lf 1677910035)) (node (lf 417811) (lf 90164651515940) (lf 417811) (lf 417811)) (node (lf 123159665246360) (lf 8117414157129253093408) (lf 123159665246360) (lf 123159665246360)) (lf 17114816735)) (node (node (lf 88521223397517) (lf 116561655496788) (lf 88521223397517) (lf 88521223397517)) (node (lf 138001394393243) (lf 135804584968262) (lf 138001394393243) (lf 138001394393243)) (node (lf 9371950412022486253726) (lf 8707863098672456384560) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 3178801)) (node (node (lf 123708011454609) (lf 1134992876326813724) (lf 123708011454609) (lf 123708011454609)) (node (lf 12953575585) (lf 8191201120230085984264) (lf 12953575585) (lf 12953575585)) (lf 15504023721) (lf 3440993))) (node (node (node (lf 9731940485) (lf 954870333855924252) (lf 9731940485) (lf 9731940485)) (node (lf 1548453) (lf 882782500765073420) (lf 1548453) (lf 1548453)) (node (lf 1008921229187940496) (lf 7231862351899992031258) (lf 1008921229187940496) (lf 1008921229187940496)) (lf 2023639)) (node (node (lf 1261038684137005078) (lf 1135030264486920288) (lf 1261038684137005078) (lf 1261038684137005078)) (node (lf 16443154597) (lf 96765009772592) (lf 16443154597) (lf 16443154597)) (node (lf 14967070931) (lf 8707863089876363362336) (lf 14967070931) (lf 14967070931)) (lf 3326211)) (node (node (lf 14832607389) (lf 702645112269930520) (lf 14832607389) (lf 14832607389)) (node (lf 11658900736126696767516) (lf 5682227753418909384712) (lf 11658900736126696767516) (lf 11658900736126696767516)) (node (lf 15101321425) (lf 936856480001867844) (lf 15101321425) (lf 15101321425)) (lf 3522875)) (node (node (lf 1351717) (lf 1134999473396580392) (lf 1351717) (lf 1351717)) (node (lf 1614019) (lf 8707863076682223829000) (lf 1614019) (lf 1614019)) (lf 68727060930661) (lf 3342701))))) (node (node (node (node (node (lf 548871) (lf 3482023) (lf 548871) (lf 548871)) (node (lf 1315106070263537698) (lf 9298167918430513791028) (lf 1315106070263537698) (lf 1315106070263537698)) (node (lf 178126521409602) (lf 7231817308207136849932) (lf 178126521409602) (lf 178126521409602)) (lf 139104127590605)) (node (node (lf 148437157003270) (lf 107212853674012) (lf 148437157003270) (lf 148437157003270)) (node (lf 1941645) (lf 135799081844748) (lf 1941645) (lf 1941645)) (node (lf 8043744303020015894674) (lf 6936768489915630878746) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 8523849851)) (node (node (lf 1253527) (lf 126456924405862) (lf 1253527) (lf 1253527)) (node (lf 516135) (lf 1112503468981616688) (lf 516135) (lf 516135)) (node (lf 1810525) (lf 8117360116132747804708) (lf 1810525) (lf 1810525)) (lf 3178761)) (node (node (lf 2214846487) (lf 6198817663272125448220) (lf 2214846487) (lf 2214846487)) (node (lf 12685107381) (lf 7231754255613330292744) (lf 12685107381) (lf 12685107381)) (node (lf 15101305041) (lf 8191291225207982391364) (lf 15101305041) (lf 15101305041)) (lf 3440961))) (node (node (node (lf 1122437) (lf 3187075) (lf 1122437) (lf 1122437)) (node (lf 11342766243) (lf 630578718045208584) (lf 11342766243) (lf 11342766243)) (node (lf 1646789) (lf 6936714439023520940044) (lf 1646789) (lf 1646789)) (lf 1007715)) (node (node (lf 936836693155217544) (lf 107214061568046) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 12819243183) (lf 84667093377050) (lf 12819243183) (lf 12819243183)) (node (lf 1745093) (lf 990876586591436826) (lf 1745093) (lf 1745093)) (lf 14020088513050675347516)) (node (node (lf 32437673631771) (lf 85771571626012) (lf 32437673631771) (lf 32437673631771)) (node (lf 9076653869361316282518) (lf 999902477677985843) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 8265136760400524181660) (lf 1062939679261245476) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 3391763)) (node (node (lf 855771900802187414) (lf 783712105122873372) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 8523358271) (lf 6051252706886319079432) (lf 8523358271) (lf 8523358271)) (lf 55531981545509) (lf 3178833))) (node (node (node (lf 581639) (lf 107213659177000) (lf 581639) (lf 581639)) (node (lf 10920724719606218145828) (lf 98415418064904) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 14027432133) (lf 7674692288364302270476) (lf 14027432133) (lf 14027432133)) (lf 1728691)) (node (node (lf 14295474329) (lf 1035935129162006586) (lf 14295474329) (lf 14295474329)) (node (lf 97318524493969) (lf 936847139521822752) (lf 97318524493969) (lf 97318524493969)) (node (lf 15101255881) (lf 8707601881097975398432) (lf 15101255881) (lf 15101255881)) (lf 139104127525053)) (node (node (lf 51129505521691) (lf 1008905282241953844) (lf 51129505521691) (lf 51129505521691)) (node (lf 12416524441) (lf 1062957276212330564) (lf 12416524441) (lf 12416524441)) (node (lf 140202833862871) (lf 8191237171017337569328) (lf 140202833862871) (lf 140202833862871)) (lf 3326241)) (node (node (lf 10625756967207516225564) (lf 954848890426392604) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 35738222010417) (lf 8707601867903835865096) (lf 35738222010417) (lf 35738222010417)) (lf 16443547813) (lf 3195229))) (node (node (node (lf 6198790635083801870468) (lf 878300893584719896) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 11879653513) (lf 806234502648332300) (lf 11879653513) (lf 11879653513)) (node (lf 22549364817) (lf 8191345237617185357836) (lf 22549364817) (lf 22549364817)) (lf 16980549813)) (node (node (lf 14429659287) (lf 138551888470140) (lf 14429659287) (lf 14429659287)) (node (lf 1482805) (lf 936838890433151012) (lf 1482805) (lf 1482805)) (node (lf 8255152219) (lf 8117450185926272122912) (lf 8255152219) (lf 8255152219)) (lf 16980385985)) (node (node (lf 14832345243) (lf 1026943870007279712) (lf 14832345243) (lf 14832345243)) (node (lf 35738222026805) (lf 990906279244038224) (lf 35738222026805) (lf 35738222026805)) (node (lf 53332555735073) (lf 8707746011679214305340) (lf 53332555735073) (lf 53332555735073)) (lf 3391797)) (node (node (lf 8265006124671624741008) (lf 109961766895646) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 12953559201) (lf 8191237149027105013768) (lf 12953559201) (lf 12953559201)) (lf 126459139653800) (lf 3359079)))) (node (node (node (node (lf 1106053) (lf 3424627) (lf 1106053) (lf 1106053)) (node (lf 12148088997) (lf 8265006138411358617658) (lf 12148088997) (lf 12148088997)) (node (lf 8412670172896167502018) (lf 8191048000041778364428) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 17114652847)) (node (node (lf 148437157003270) (lf 1026927928028200990) (lf 148437157003270) (lf 148437157003270)) (node (lf 15906349233) (lf 1112503466565697548) (lf 15906349233) (lf 15906349233)) (node (lf 1531287651155091538) (lf 7231970438291049119770) (lf 1531287651155091538) (lf 1531287651155091538)) (lf 8523833403)) (node (node (lf 10805780617) (lf 139651063988336) (lf 10805780617) (lf 10805780617)) (node (lf 1564857) (lf 999897535378866224) (lf 1564857) (lf 1564857)) (node (lf 53332555767837) (lf 7674692301558441803812) (lf 53332555767837) (lf 53332555767837)) (lf 3178765)) (node (node (lf 4228112411) (lf 7895918118056491204636) (lf 4228112411) (lf 4228112411)) (node (lf 139101174472885) (lf 8190984947447971807240) (lf 139101174472885) (lf 139101174472885)) (node (lf 1843361) (lf 8707863109667572662340) (lf 1843361) (lf 1843361)) (lf 3195205))) (node (node (node (lf 11074117765) (lf 3416479) (lf 11074117765) (lf 11074117765)) (node (lf 15503515811) (lf 693629112828510216) (lf 15503515811) (lf 15503515811)) (node (lf 14027399305) (lf 8117306059743079727116) (lf 14027399305) (lf 14027399305)) (lf 2023669)) (node (node (lf 7674638256168252833928) (lf 109964250480692) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 35737416622121) (lf 806234503990509600) (lf 35737416622121) (lf 35737416622121)) (node (lf 16443416773) (lf 8191291202118238208026) (lf 16443416773) (lf 16443416773)) (lf 16980599021)) (node (node (lf 10404369013426366930962) (lf 954849992085504030) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 8120639541) (lf 1062952874139287612) (lf 8120639541) (lf 8120639541)) (node (lf 9298167940976408625308) (lf 8191345250811324891172) (lf 9298167940976408625308) (lf 9298167940976408625308)) (lf 3522841)) (node (node (lf 999903581552459926) (lf 810733702350274588) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 8523341871) (lf 720650711867850760) (lf 8523341871) (lf 8523341871)) (lf 64328208785445) (lf 3293521))) (node (node (node (lf 91269532549255) (lf 107215269789760) (lf 91269532549255) (lf 91269532549255)) (node (lf 92919941079177) (lf 936847137911209992) (lf 92919941079177) (lf 92919941079177)) (node (lf 14832738501) (lf 882782497476739084) (lf 14832738501) (lf 14832738501)) (lf 8121131109)) (node (node (lf 14295670917) (lf 1026927930309902400) (lf 14295670917) (lf 14295670917)) (node (lf 12953460881) (lf 1062937480237834272) (lf 12953460881) (lf 12953460881)) (node (lf 15101239449) (lf 7674638256163890004000) (lf 15101239449) (lf 15101239449)) (lf 1720444884563509310)) (node (node (lf 33537319477261) (lf 1008908580776837178) (lf 33537319477261) (lf 33537319477261)) (node (lf 11585104751533025091634) (lf 135803645329478) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 140202699612319) (lf 999895880608301104) (lf 140202699612319) (lf 140202699612319)) (lf 3309861)) (node (node (lf 123705863954577) (lf 9371909845535072895004) (lf 123705863954577) (lf 123705863954577)) (node (lf 11806208975238779568160) (lf 7674638242969750470664) (lf 11806208975238779568160) (lf 11806208975238779568160)) (lf 9003074083391570215076) (lf 3162463))) (node (node (node (lf 7379454317793767399558) (lf 1135014318682636312) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 1532079) (lf 806241099718197260) (lf 1532079) (lf 1532079)) (node (lf 123709085556881) (lf 6493974574551758274586) (lf 123709085556881) (lf 123709085556881)) (lf 1135041811574325428)) (node (node (lf 14429708439) (lf 116561319690324) (lf 14429708439) (lf 14429708439)) (node (lf 11363716797751741530148) (lf 846773490995847216) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 6376087579) (lf 990879885126320160) (lf 6376087579) (lf 6376087579)) (lf 139654889996480)) (node (node (lf 10805813389) (lf 1144037460319125600) (lf 10805813389) (lf 10805813389)) (node (lf 68723570860085) (lf 1062963868517138483) (lf 68723570860085) (lf 68723570860085)) (node (lf 1585320401323032608) (lf 1062952873400778812) (lf 1585320401323032608) (lf 1585320401323032608)) (lf 3408183)) (node (node (lf 6644080675) (lf 810740299420041256) (lf 6644080675) (lf 6644080675)) (node (lf 12953460897) (lf 999873890375745544) (lf 12953460897) (lf 12953460897)) (lf 7315742819) (lf 3506535)))) (node (node (node (node (lf 1204359) (lf 3252619) (lf 1204359) (lf 1204359)) (node (lf 12148056197) (lf 1135009369001230394) (lf 12148056197) (lf 12148056197)) (node (lf 8412670172895966150788) (lf 6936696424625011425292) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 17047339182)) (node (node (lf 97317584773261) (lf 954870334661230632) (lf 97317584773261) (lf 97317584773261)) (node (lf 15906349197) (lf 1112511163147206668) (lf 15906349197) (lf 15906349197)) (node (lf 14295916741) (lf 8191201130125690634266) (lf 14295916741) (lf 14295916741)) (lf 16980598971)) (node (node (lf 1253513) (lf 756690508969213980) (lf 1253513) (lf 1253513)) (node (lf 1466535) (lf 882808889044140092) (lf 1466535) (lf 1466535)) (node (lf 12839366271999406669852) (lf 882795691616272420) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 3293453)) (node (node (lf 86441664369572614550798358) (lf 9371657643955939688476) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 12685058205) (lf 6493947543058389352456) (lf 12685058205) (lf 12685058205)) (node (lf 7181475939) (lf 999920069864292422) (lf 7181475939) (lf 7181475939)) (lf 3342661))) (node (node (node (lf 13221798021) (lf 3383707) (lf 13221798021) (lf 13221798021)) (node (lf 8486285992611741450374) (lf 806232303356608520) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 181426532859970) (lf 7231916387398939181068) (lf 181426532859970) (lf 181426532859970)) (lf 2007219)) (node (node (lf 10109185075051814371347) (lf 107214464221236) (lf 10109185075051814371347) (lf 10109185075051814371347)) (node (lf 1369129474381430824) (lf 1112485875721568288) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 12618104422856248672278) (lf 8707863086577828479002) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 16980549869)) (node (node (lf 837756402579759250) (lf 1134993977180651550) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 3825541145) (lf 936856486645727300) (lf 3825541145) (lf 3825541145)) (node (lf 69825498701911) (lf 846773491667009584) (lf 69825498701911) (lf 69825498701911)) (lf 3277083)) (node (node (lf 35736342749209) (lf 8412553052910864777244) (lf 35736342749209) (lf 35736342749209)) (node (lf 12953575583) (lf 8707583853505326350344) (lf 12953575583) (lf 12953575583)) (lf 15906676963) (lf 3490133))) (node (node (node (lf 145137145552902) (lf 123158389719136) (lf 145137145552902) (lf 145137145552902)) (node (lf 11342766217) (lf 999873890375589896) (lf 11342766217) (lf 11342766217)) (node (lf 14832738445) (lf 8707745985290935238668) (lf 14832738445) (lf 14832738445)) (lf 8389566549)) (node (node (lf 954862087250788484) (lf 1135014321366990912) (lf 954862087250788484) (lf 954862087250788484)) (node (lf 434227) (lf 806241101328810020) (lf 434227) (lf 434227)) (node (lf 1008923978503880856) (lf 7231970441589584003104) (lf 1008923978503880856) (lf 1008923978503880856)) (lf 2089183)) (node (node (lf 10478020867438799962124) (lf 105562780860480) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 105016045559963) (lf 135804450734150) (lf 105016045559963) (lf 105016045559963)) (node (lf 9371954918371161194654) (lf 8707800048277673082928) (lf 9371954918371161194654) (lf 9371954918371161194654)) (lf 3506473)) (node (node (lf 123708011454621) (lf 1035913683719208988) (lf 123708011454621) (lf 123708011454621)) (node (lf 12953575613) (lf 7231970428395444469768) (lf 12953575613) (lf 12953575613)) (lf 1892519) (lf 3342687))) (node (node (node (lf 2195469) (lf 878304192388087836) (lf 2195469) (lf 2195469)) (node (lf 1548465) (lf 1112492471449255948) (lf 1548465) (lf 1548465)) (node (lf 941365585509941392) (lf 7674566195271317061658) (lf 941365585509941392) (lf 941365585509941392)) (lf 974935)) (node (node (lf 18143619768329) (lf 1135024766928781398) (lf 18143619768329) (lf 18143619768329)) (node (lf 16443187381) (lf 1112496871911751728) (lf 16443187381) (lf 16443187381)) (node (lf 14832853203) (lf 8191291205416773091360) (lf 14832853203) (lf 14832853203)) (lf 3195139)) (node (node (lf 121508719763613) (lf 9664659568) (lf 121508719763613) (lf 121508719763613)) (node (lf 68723839311901) (lf 1112511168515915868) (lf 68723839311901) (lf 68723839311901)) (node (lf 15101321425) (lf 8191345264005464424508) (lf 15101321425) (lf 15101321425)) (lf 3359035)) (node (node (lf 15235063971) (lf 837761897721184296) (lf 15235063971) (lf 15235063971)) (node (lf 581699) (lf 8707800026287440527368) (lf 581699) (lf 581699)) (lf 62129722712165) (lf 3195245)))) (node (node (node (node (lf 1597587) (lf 3449251) (lf 1597587) (lf 1597587)) (node (lf 3154452519) (lf 138546787582064) (lf 3154452519) (lf 3154452519)) (node (lf 12027736550504384708614) (lf 8117288045344570212364) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 202317723697200)) (node (node (lf 114909770817673) (lf 1135014319756378152) (lf 114909770817673) (lf 114909770817673)) (node (lf 4228259887) (lf 806232304564568090) (lf 4228259887) (lf 4228259887)) (node (lf 14832804037) (lf 8117450182627737239578) (lf 14832804037) (lf 14832804037)) (lf 2072701)) (node (node (lf 12416458905) (lf 864776900026302492) (lf 12416458905) (lf 12416458905)) (node (lf 2023615) (lf 936852081955274803) (lf 2023615) (lf 2023615)) (node (lf 139103053766813) (lf 8707745998485074772004) (lf 139103053766813) (lf 139103053766813)) (lf 3244303)) (node (node (lf 122606352326807) (lf 756690506821730332) (lf 122606352326807) (lf 122606352326807)) (node (lf 1564735) (lf 7674539163777948139528) (lf 1564735) (lf 1564735)) (node (lf 15369789603) (lf 8707854109065387671632) (lf 15369789603) (lf 15369789603)) (lf 3342663))) (node (node (node (lf 2617319431) (lf 3539327) (lf 2617319431) (lf 2617319431)) (node (lf 31339370061861) (lf 738665113665699848) (lf 31339370061861) (lf 31339370061861)) (node (lf 1695939) (lf 8191147079233580695564) (lf 1695939) (lf 1695939)) (lf 2056403)) (node (node (lf 10403111059) (lf 109964250529850) (lf 10403111059) (lf 10403111059)) (node (lf 11879702697) (lf 87965628260384) (lf 11879702697) (lf 11879702697)) (node (lf 1108007568553951382) (lf 738678304516898848) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 16980484285)) (node (node (lf 981886983952621714) (lf 92368641327144) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 12416622761) (lf 990899678147739716) (lf 12416622761) (lf 12416622761)) (node (lf 69825364418591) (lf 8707709976285125509168) (lf 69825364418591) (lf 69825364418591)) (lf 3490079)) (node (node (lf 53328528777241) (lf 8265006121918684200988) (lf 53328528777241) (lf 53328528777241)) (node (lf 12819226783) (lf 738665110377365512) (lf 12819226783) (lf 12819226783)) (lf 16443613413) (lf 3473751))) (node (node (node (lf 110510650499207) (lf 13087408248) (lf 110510650499207) (lf 110510650499207)) (node (lf 12416524453) (lf 1112473779751305228) (lf 12416524453) (lf 12416524453)) (node (lf 1712335) (lf 1062926485121712140) (lf 1712335) (lf 1712335)) (lf 7852433461)) (node (node (lf 2080579607) (lf 125357748936804) (lf 2080579607) (lf 2080579607)) (node (lf 1482931) (lf 98417297113124) (lf 1482931) (lf 1482931)) (node (lf 123159531028632) (lf 8191201133424225517600) (lf 123159531028632) (lf 123159531028632)) (lf 17114587327)) (node (node (lf 103914654638235) (lf 123158725263456) (lf 103914654638235) (lf 103914654638235)) (node (lf 12819325083) (lf 129749620408371) (lf 12819325083) (lf 12819325083)) (node (lf 1843297) (lf 882808885755805756) (lf 1843297) (lf 1843297)) (lf 3211569)) (node (node (lf 7084274890716363292816) (lf 1144000075715772444) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 106115557171361) (lf 8707709954294892953608) (lf 106115557171361) (lf 106115557171361)) (lf 15503794345) (lf 3490145))) (node (node (node (lf 10537279629) (lf 963877533110681628) (lf 10537279629) (lf 10537279629)) (node (lf 1351821) (lf 1112496869495832588) (lf 1351821) (lf 1351821)) (node (lf 5839167571) (lf 738675005982015514) (lf 5839167571) (lf 5839167571)) (lf 206716307161204)) (node (node (lf 1261038683667218440) (lf 125357412712548) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 9002857885867424759972) (lf 135801497763888) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 16846151899) (lf 6936768495413189017636) (lf 16846151899) (lf 16846151899)) (lf 3416479)) (node (node (lf 8117414157133615939724) (lf 711652312061558808) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 11658900734477227950108) (lf 5903588682303826657288) (lf 11658900734477227950108) (lf 11658900734477227950108)) (node (lf 15101321377) (lf 990899676335620164) (lf 15101321377) (lf 15101321377)) (lf 3309885)) (node (node (lf 55528088969251) (lf 8264979113515059462196) (lf 55528088969251) (lf 55528088969251)) (node (lf 1728707) (lf 5903651734897633214476) (lf 1728707) (lf 1728707)) (lf 1639371844329750628) (lf 3285391))))) (node (node (node (node (node (lf 286739) (lf 3506545) (lf 286739) (lf 286739)) (node (lf 1315106070263562277) (lf 1035926878395613236) (lf 1315106070263562277) (lf 1315106070263562277)) (node (lf 178127595151426) (lf 693631313126834188) (lf 178127595151426) (lf 178127595151426)) (lf 16980484325)) (node (node (lf 18119639046) (lf 1135014318951071772) (lf 18119639046) (lf 18119639046)) (node (lf 12685025445) (lf 936825693676134412) (lf 12685025445) (lf 12685025445)) (node (lf 1744981) (lf 7231916395095520575514) (lf 1744981) (lf 1744981)) (lf 8389615723)) (node (node (lf 88520954929289) (lf 1135033563021803622) (lf 88520954929289) (lf 88520954929289)) (node (lf 516119) (lf 990890336124108848) (lf 516119) (lf 516119)) (node (lf 53332555817045) (lf 8191147092427720228900) (lf 53332555817045) (lf 53332555817045)) (lf 3211529)) (node (node (lf 4228128799) (lf 6862900449926877265948) (lf 4228128799) (lf 4228128799)) (node (lf 139100906021021) (lf 630578719320277000) (lf 139100906021021) (lf 139100906021021)) (node (lf 15101304993) (lf 8707800059272789360708) (lf 15101304993) (lf 15101304993)) (lf 3522881))) (node (node (node (lf 11074084997) (lf 3219847) (lf 11074084997) (lf 11074084997)) (node (lf 11745435815) (lf 806221308240166920) (lf 11745435815) (lf 11745435815)) (node (lf 13490495625) (lf 7231862344203410636812) (lf 13490495625) (lf 13490495625)) (lf 1007699)) (node (node (lf 936845489248239752) (lf 1135014320159031342) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 1433767) (lf 98416626024474) (lf 1433767) (lf 1433767)) (node (lf 2007253) (lf 999883785980395546) (lf 2007253) (lf 2007253)) (lf 14020088513050675216444)) (node (node (lf 50029859659795) (lf 1144000076923781148) (lf 50029859659795) (lf 50029859659795)) (node (lf 1515577) (lf 999902479355985980) (lf 1515577) (lf 1515577)) (node (lf 9298167940976811344028) (lf 8117504231320823922724) (lf 9298167940976811344028) (lf 9298167940976811344028)) (lf 3375385)) (node (node (lf 999887088878043286) (lf 9371729701549977747484) (lf 999887088878043286) (lf 999887088878043286)) (node (lf 4228341791) (lf 6493974564656153624584) (lf 4228341791) (lf 4228341791)) (lf 64328745918533) (lf 3211601))) (node (node (node (lf 4765048839) (lf 107214061830190) (lf 4765048839) (lf 4765048839)) (node (lf 10920688686960707141640) (lf 74774777217032) (lf 10920688686960707141640) (lf 10920688686960707141640)) (node (lf 14832771277) (lf 8117414146134136815628) (lf 14832771277) (lf 14832771277)) (lf 9224480056518695862450)) (node (node (lf 12147957893) (lf 107214866874426) (lf 12147957893) (lf 12147957893)) (node (lf 106114751783057) (lf 1112503467907874848) (lf 106114751783057) (lf 106114751783057)) (node (lf 15101255833) (lf 6936768493214165762080) (lf 15101255833) (lf 15101255833)) (lf 9335178535360133824700)) (node (node (lf 33537051025421) (lf 1026919680751468596) (lf 33537051025421) (lf 33537051025421)) (node (lf 864792845361676440) (lf 1112518863486812228) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 123710025162911) (lf 8707746005082144538672) (lf 123710025162911) (lf 123710025162911)) (lf 3391779)) (node (node (lf 10625756967207516209176) (lf 954848890963263516) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 35738222010401) (lf 6936768480020026228744) (lf 35738222010401) (lf 35738222010401)) (lf 15369543845) (lf 3277149))) (node (node (node (lf 7379382255801213173892) (lf 109964250251288) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 12416524425) (lf 738667312688955404) (lf 12416524425) (lf 12416524425)) (node (lf 22549495889) (lf 8707854071681992327180) (lf 22549495889) (lf 22549495889)) (lf 16443547861)) (node (node (lf 10671546515) (lf 139651400097918) (lf 10671546515) (lf 10671546515)) (node (lf 64325255864357) (lf 1112503468176310308) (lf 64325255864357) (lf 64325255864357)) (node (lf 6241869851) (lf 8191237162221244547104) (lf 6241869851) (lf 6241869851)) (lf 17047716064)) (node (node (lf 103914386186381) (lf 123154966904928) (lf 103914386186381) (lf 103914386186381)) (node (lf 35738222026781) (lf 1112510068198965328) (lf 35738222026781) (lf 35738222026781)) (node (lf 1585320401457348688) (lf 936852081955356732) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3506485)) (node (node (lf 8265006124671490523280) (lf 1008893185466564638) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 106115288670369) (lf 8707745983091911983112) (lf 106115288670369) (lf 106115288670369)) (lf 126459139653800) (lf 3408231)))) (node (node (node (node (lf 1204357) (lf 3506547) (lf 1204357) (lf 1204357)) (node (lf 11342749829) (lf 8412580091001303466042) (lf 11342749829) (lf 11342749829)) (node (lf 7822338331541218279556) (lf 8707556834106585333772) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 17047535822)) (node (node (lf 88520417976457) (lf 86868935335966) (lf 88520417976457) (lf 88520417976457)) (node (lf 15906250893) (lf 990890333708189708) (lf 15906250893) (lf 15906250893)) (node (lf 1531287650685304900) (lf 846761397039104026) (lf 1531287650685304900) (lf 1531287650685304900)) (lf 8255266875)) (node (node (lf 12416458905) (lf 138551552344184) (lf 12416458905) (lf 12416458905)) (node (lf 1515671) (lf 1062947930162167856) (lf 1515671) (lf 1515671)) (node (lf 68725987057693) (lf 8117414159328276348964) (lf 68725987057693) (lf 68725987057693)) (lf 3195149)) (node (node (lf 6375596059) (lf 8264852999531353325596) (lf 6375596059) (lf 6375596059)) (node (lf 12953559197) (lf 8707493781512778776584) (lf 12953559197) (lf 12953559197)) (node (lf 15101206689) (lf 990906273405468742) (lf 15101206689) (lf 15101206689)) (lf 3227973))) (node (node (node (lf 13221601413) (lf 3441021) (lf 13221601413) (lf 13221601413)) (node (lf 11745419399) (lf 806229004821676040) (lf 11745419399) (lf 11745419399)) (node (lf 14027399305) (lf 8191093036038052151308) (lf 14027399305) (lf 14027399305)) (lf 2056437)) (node (node (lf 1204243) (lf 1008913530995081268) (lf 1204243) (lf 1204243)) (node (lf 62125695688745) (lf 738678307805233184) (lf 62125695688745) (lf 62125695688745)) (node (lf 1761367) (lf 8707800036183045177370) (lf 1761367) (lf 1761367)) (lf 16980599005)) (node (node (lf 10404369013426501148690) (lf 1008893187614048286) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 4362543145) (lf 107756837699635) (lf 4362543145) (lf 4362543145)) (node (lf 1826911) (lf 8707854084876131860516) (lf 1826911) (lf 1826911)) (lf 3162395)) (node (node (lf 1318945) (lf 810733702887145500) (lf 1318945) (lf 1318945)) (node (lf 8523341855) (lf 7674566185375712411656) (lf 8523341855) (lf 8523341855)) (lf 13134604257418382426180) (lf 3342673))) (node (node (node (lf 1122313) (lf 13423370384) (lf 1122313) (lf 1122313)) (node (lf 11342766245) (lf 936823497270362120) (lf 11342766245) (lf 11342766245)) (node (lf 15906480325) (lf 7674728317161321299980) (lf 15906480325) (lf 15906480325)) (lf 8121131093)) (node (node (lf 810733705035399300) (lf 1035935129564659776) (lf 810733705035399300) (lf 810733705035399300)) (node (lf 106114751733905) (lf 1062947929088426016) (lf 106114751733905) (lf 106114751733905)) (node (lf 14295834777) (lf 8117360113933724549152) (lf 14295834777) (lf 14295834777)) (lf 14093884496544902398014)) (node (node (lf 51129505521677) (lf 102264245977146) (lf 51129505521677) (lf 51129505521677)) (node (lf 94905178124558541550665754) (lf 120952453644339) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 140202699579551) (lf 1062946276331012144) (lf 140202699579551) (lf 140202699579551)) (lf 3375401)) (node (node (lf 106113677893785) (lf 1008892086491807772) (lf 106113677893785) (lf 106113677893785)) (node (lf 11806208975238779502624) (lf 8117360100739585015816) (lf 11806208975238779502624) (lf 11806208975238779502624)) (lf 1892455) (lf 3211615))) (node (node (node (lf 7379454317793767399556) (lf 878294296783290396) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 1532067) (lf 792710508217499660) (lf 1532067) (lf 1532067)) (node (lf 123709085524113) (lf 6936696432321592819738) (lf 123709085524113) (lf 123709085524113)) (lf 991351)) (node (node (lf 14429642887) (lf 1135023667417153620) (lf 14429642887) (lf 14429642887)) (node (lf 103916265447589) (lf 846775148047990832) (lf 103916265447589) (lf 103916265447589)) (node (lf 6107586587) (lf 999887084515278880) (lf 6107586587) (lf 6107586587)) (lf 17047486656)) (node (node (lf 12684894365) (lf 125353990160484) (lf 12684894365) (lf 12684894365)) (node (lf 68723570860061) (lf 1062963873282097232) (lf 68723570860061) (lf 68723570860061)) (node (lf 15101321437) (lf 8117504244514963456060) (lf 15101321437) (lf 15101321437)) (lf 3424567)) (node (node (lf 10699552943005363372067) (lf 810740299956912168) (lf 10699552943005363372067) (lf 10699552943005363372067)) (node (lf 7121298999747529801888) (lf 1062924286098456584) (lf 7121298999747529801888) (lf 7121298999747529801888)) (lf 8255283307) (lf 3539303)))) (node (node (node (node (lf 1335431) (lf 3375481) (lf 1335431) (lf 1335431)) (node (lf 15369412773) (lf 1008916280579457088) (lf 15369412773) (lf 15369412773)) (node (lf 1468229559387742274) (lf 7231844329804901122060) (lf 1468229559387742274) (lf 1468229559387742274)) (lf 139653413453998)) (node (node (lf 114909770817677) (lf 1008913530189774888) (lf 114909770817677) (lf 114909770817677)) (node (lf 1062952877964951692) (lf 1062947927746248716) (lf 1062952877964951692) (lf 1062952877964951692)) (node (lf 1745107) (lf 8707709964190497603610) (lf 1745107) (lf 1745107)) (lf 17114816699)) (node (node (lf 1515673) (lf 783712106733486108) (lf 1515673) (lf 1515673)) (node (lf 1466519) (lf 1112496872717058108) (lf 1466519) (lf 1466519)) (node (lf 12839492374438441861148) (lf 7674728330355460833316) (lf 12839492374438441861148) (lf 12839492374438441861148)) (lf 3326221)) (node (node (lf 88521357615255) (lf 6862945485923151052828) (lf 88521357615255) (lf 88521357615255)) (node (lf 16980091061) (lf 6936669400828223897608) (lf 16980091061) (lf 16980091061)) (node (lf 6778806307) (lf 1062970465587003462) (lf 6778806307) (lf 6778806307)) (lf 3162439))) (node (node (node (lf 1105927) (lf 3441023) (lf 1105927) (lf 1105927)) (node (lf 1384489) (lf 720650715156185096) (lf 1384489) (lf 1384489)) (node (lf 1695949) (lf 792710504929165324) (lf 1695949) (lf 1695949)) (lf 2056439)) (node (node (lf 1237139) (lf 107214464286772) (lf 1237139) (lf 1237139)) (node (lf 1369155862660497448) (lf 846775146974248992) (lf 1369155862660497448) (lf 1369155862660497448)) (node (lf 12618104419007622332438) (lf 6493992592248802672672) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 16980549853)) (node (node (lf 981871590655615122) (lf 783718703803252776) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 8120639529) (lf 1112503470323793988) (lf 8120639529) (lf 8120639529)) (node (lf 53332690001951) (lf 7674692308155511570480) (lf 53332690001951) (lf 53332690001951)) (lf 3440925)) (node (node (lf 53328528793625) (lf 837755300114546716) (lf 53328528793625) (lf 53328528793625)) (node (lf 17114341567) (lf 6493992579054663139336) (lf 17114341567) (lf 17114341567)) (lf 15369789637) (lf 3359063))) (node (node (node (lf 145138219294726) (lf 125357412974692) (lf 145138219294726) (lf 145138219294726)) (node (lf 97318121808009) (lf 1062947927477813256) (lf 97318121808009) (lf 97318121808009)) (node (lf 15906480269) (lf 936825693676290060) (lf 15906480269) (lf 15906480269)) (lf 8389566517)) (node (node (lf 954862087519223940) (lf 116561655914580) (lf 954862087519223940) (lf 954862087519223940)) (node (lf 483379) (lf 882795691481915428) (lf 483379) (lf 483379)) (node (lf 123159665344664) (lf 846764695573987360) (lf 123159665344664) (lf 123159665344664)) (lf 2089151)) (node (node (lf 10478164998020239958042) (lf 105562780926016) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 12685107355) (lf 122052099489843) (lf 12685107355) (lf 12685107355)) (node (lf 9371954918371161129118) (lf 8191345257408394657840) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 3440943)) (node (node (lf 106113677861009) (lf 85769960947740) (lf 106113677861009) (lf 106113677861009)) (node (lf 106115691323553) (lf 846751501434454024) (lf 106115691323553) (lf 106115691323553)) (lf 15504007335) (lf 3375457))) (node (node (node (lf 17985404941) (lf 878307490923020316) (lf 17985404941) (lf 17985404941)) (node (lf 1450125) (lf 882782497342382092) (lf 1450125) (lf 1450125)) (node (lf 1008921229322190992) (lf 8117288053041151606810) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 2089207)) (node (node (lf 31338296188937) (lf 1026943873429831776) (lf 31338296188937) (lf 31338296188937)) (node (lf 12685058213) (lf 96761721282608) (lf 12685058213) (lf 12685058213)) (node (lf 16846135515) (lf 8707800039481580060704) (lf 16846135515) (lf 16846135515)) (lf 3227907)) (node (node (lf 12684861581) (lf 138548129792112) (lf 12684861581) (lf 12684861581)) (node (lf 68723570810909) (lf 1062970466325332060) (lf 68723570810909) (lf 68723570810909)) (node (lf 1843423) (lf 8707854098070271393852) (lf 1843423) (lf 1843423)) (lf 3391803)) (node (node (lf 1368227) (lf 864783494948585512) (lf 1368227) (lf 1368227)) (node (lf 680003) (lf 8191345235418162102280) (lf 680003) (lf 680003)) (lf 68727060930667) (lf 3244397)))) (node (node (node (node (lf 1597603) (lf 3473785) (lf 1597603) (lf 1597603)) (node (lf 6912548903) (lf 98417029079072) (lf 6912548903) (lf 6912548903)) (node (lf 14027399365) (lf 8191075021639542636556) (lf 14027399365) (lf 14027399365)) (lf 202317723467824)) (node (node (lf 114910844559497) (lf 878307492130979886) (lf 114910844559497) (lf 114910844559497)) (node (lf 1360121175547961382) (lf 720660610760835098) (lf 1360121175547961382) (lf 1360121175547961382)) (node (lf 16443482325) (lf 8191237158922709663770) (lf 16443482325) (lf 16443482325)) (lf 68727732019293)) (node (node (lf 12416393353) (lf 954848892573876252) (lf 12416393353) (lf 12416393353)) (node (lf 1368215) (lf 936852088599216188) (lf 1368215) (lf 1368215)) (node (lf 139103053717661) (lf 936838887815823396) (lf 139103053717661) (lf 139103053717661)) (lf 3260687)) (node (node (lf 122608365609119) (lf 756690507358601244) (lf 122608365609119) (lf 122608365609119)) (node (lf 4362592315) (lf 8117261021547782684680) (lf 4362592315) (lf 4362592315)) (node (lf 1035953273856082082) (lf 8707863116264642429008) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 3162443))) (node (node (node (lf 4764803079) (lf 107212585435160) (lf 4764803079) (lf 4764803079)) (node (lf 26940786647049) (lf 1112479277041090568) (lf 26940786647049) (lf 26940786647049)) (node (lf 1794255) (lf 8707655913298387664908) (lf 1794255) (lf 1794255)) (lf 2056371)) (node (node (lf 14161240211) (lf 963877535123947578) (lf 14161240211) (lf 14161240211)) (node (lf 12953460911) (lf 87968916750368) (lf 12953460911) (lf 12953460911)) (node (lf 15101255893) (lf 7674584212968361459744) (lf 15101255893) (lf 15101255893)) (lf 16980353213)) (node (node (lf 1286173) (lf 864786795630952494) (lf 1286173) (lf 1286173)) (node (lf 12416622745) (lf 1112510067393658948) (lf 12416622745) (lf 12416622745)) (node (lf 12913288357932669026390) (lf 882802288686039088) (lf 12913288357932669026390) (lf 12913288357932669026390)) (lf 3178785)) (node (node (lf 53330676293661) (lf 8412580074508629049372) (lf 53330676293661) (lf 53330676293661)) (node (lf 17114325167) (lf 7674584199774221926408) (lf 17114325167) (lf 17114325167)) (lf 15906676933) (lf 3490135))) (node (node (node (lf 92919001391241) (lf 138551552508028) (lf 92919001391241) (lf 92919001391241)) (node (lf 11342749833) (lf 806232303625043980) (lf 11342749833) (lf 11342749833)) (node (lf 1827023) (lf 8117504218126684389388) (lf 1827023) (lf 1827023)) (lf 112434676557187076642734132)) (node (node (lf 5838675991) (lf 126457260564582) (lf 5838675991) (lf 5838675991)) (node (lf 1532083) (lf 90167940005924) (lf 1532083) (lf 1532083)) (node (lf 1794139) (lf 8707709967489032486944) (lf 1794139) (lf 1794139)) (lf 17114833121)) (node (node (lf 121506840682651) (lf 13422952560) (lf 121506840682651) (lf 121506840682651)) (node (lf 16845856923) (lf 129754385449030) (lf 16845856923) (lf 16845856923)) (node (lf 53332690051153) (lf 7674728343549600366652) (lf 53332690051153) (lf 53332690051153)) (lf 3244337)) (node (node (lf 8264866511433774596240) (lf 756691606333358110) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 12953559225) (lf 882780298453483528) (lf 12953559225) (lf 12953559225)) (lf 15369576617) (lf 3514795))) (node (node (node (lf 13758505101) (lf 1008913529384468508) (lf 13758505101) (lf 13758505101)) (node (lf 1941669) (lf 76970511982604) (lf 1941669) (lf 1941669)) (node (lf 6107603027) (lf 7674584209669826576410) (lf 6107603027) (lf 6107603027)) (lf 1693419988264583224)) (node (node (lf 1261038684137005064) (lf 125357412778084) (lf 1261038684137005064) (lf 1261038684137005064)) (node (lf 516153) (lf 936845484885434416) (lf 516153) (lf 516153)) (node (lf 14967070875) (lf 7231916400593078714404) (lf 14967070875) (lf 14967070875)) (lf 3514795)) (node (node (lf 1302559) (lf 810731503863889944) (lf 1302559) (lf 1302559)) (node (lf 11658900736126696718364) (lf 6051162634893771505672) (lf 11658900736126696718364) (lf 11658900736126696718364)) (node (lf 15101305041) (lf 999906875724578884) (lf 15101305041) (lf 15101305041)) (lf 3350935)) (node (node (lf 55528894308389) (lf 837768494790950964) (lf 55528894308389) (lf 55528894308389)) (node (lf 1859779) (lf 6051225687487578062860) (lf 1859779) (lf 1859779)) (lf 1639378441600868458) (lf 3408241))))))
set_option maxRecDepth 524288 in
private def p31084 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3c863d38f1f8e1e01ca78ec18f1ae101be08d826500db01b4006806e9e371a8428b4f198856136a12ec25d06493c5e33086c69e2b0fbc1a1c33b0686033a789c33d019d3c4627a86469e1f10c40334f0d84ce0c923b9c3090f121dca398c8270e613c2e785814b02a231d2785ccf3028632aa70fc02d0435379e1a083ee8f8b387c3e24cdb89ba17ac6f385e099270fec222840e98df31bc60a8c03028a311a637cc6f0282053c6494c6f99b605246374f098e0e1c3e413870e8b0b16142384f078aea11c2782c48709b936d616f8db49e0739dc780c1cb0ddd1f1e3e387fd0f213bfe77f8c650296303277fc14702a632c277ec6a10bfd3bee2c78ed89def37a415c4c77876a3bdc0d5436185be0ee41b04c0b98ee05340a18151181531de63b815302962ff263bcc1d028e31da77cc2df06c13bde18783ee9deb028c23b4ef385ca0352778c3c905713bbe08681de9ddb05b476247e9903a1fa23b1c77f0ec53bae2be8eae9dd3120c323480b901618aa773c02b02c202e406b4ee58b9e178a39ec7df0e793b8e13e8d289dc30fec2148e4e9dbf3ac4307819d046239c23fac7f5104e1e9a76ec6ed1d4b3a9430a4ed5889a3b5276dc0f303c93b6621584789da711147694ed786360fba76ac3fb08853b4e20f84709da312ac1fd803308291f6e40d87da8f7720743dd4ecf83e6086a766c1f900411bae36a86ea9d971a74764c6d50aee1b9a749c6d51d251d163bf87449d8f0f240e24ec58222077a761c33b07dd38661fd8029084e10423d8ce190f613b0627e84429d7f112c04b8df29d7b03cc0684ebb83f209c273bc57d1ced3ae636e85568c6318c431d86c69d6f163c75ac42f08f13ace14c8eb18daa1852757c6d50ddd3ab61ff86469d570d0c1f74ea99ce20792753c58f08ed3a9614c83c305713a5622a816909f23a52751c4870a313a8627f813c8e2f1dfc38b4e9f890e034407980549d3b13cc22a8e9b82f215c474a4e998da218523a1c7fd0e8539ee73d82709d2f209c3e24e9589421492749c5770aad3a1e27986d51d0d3a461fd8451005e171c2084e8f81723802746c34904e101de0a680769d1702e4744c4ff026d3a1e2b785569d0b19ec33b855a9d0710ec21b8e818cf619dc2a84e7f86ae04e21c5c0d10716035239ac7fd0e6939f6250817b0a4d39ee0f982969cf307cc1384e778daa155a358c6b10d72191a1acc3590d3539d625280d09ce7044425280b9006603423e4c7f90f9139c61ed83eb064939be21c8e6d85c60b8401047618fa61d82735c6d50aa139a6133811300d5393e019844d1c9d368e10f8da28ff31f4c3fc4559806a104a2aac559087e1552733c029084e104a732c6850d9719c4365471980aa1c6441287049cc70c3c18681ac8f471e8c21a4e618f1a1e9a72fc07508ca397638b877f0f5d396e03a87111067015c384c8150e111dde3bb88329cb3209c3fa47838f060baa1a7c2d7024a0d3a72bc2d7069d3956187830d034920d641a88329ca713b40c781289ca3392403a478d904e1e32727c49d081d3936397870c9c9701cc2028e498e2e1dfc3ca4e478f36205438e4e458ce6368a3c3c7870f1220c2721c11500cd1dd641a87749c8305245c84e3f8b6a191a711ce2305d538f621584709c77046c0334e398236078271bc4930c8d0ba6337832d05d138d608880ce9c670efc3094dc9819214923dbc66f0c9e36dc33f87770f6d1da612283091b921d3a380c7010ed10bae16a82ea9c6320b43d84e2f9c5203f23bbc835102d1bf637e87770699389e19b866f1c4d38b6712824a8ea720143a94e2b8f0a206e40e881a9c531bfc4104e27849619fc712c753100a207a174c67f05d2388e3b288188353128406b41a7834e0c6c0d44e2183861c3c70fc8270e81387638087869c371ef43f5c8050fd53866416872890131c9c07d47038e06202431547838f061d9641687648ed71c0c3b583088ea320743a847e5906a1f9270bc0fb061237243934dcb9b9636da401c8051005385631f83249c27184c395c5d506491bfe37f872a9c230b7c33b86970c8d0bf616e82fc9c1f04540354e0d8d120d3616b834c9c171f9441a87269c131f9441a874e9c0f20d43db4e058b0604440b881e69c0707c411a4e0189f204da6ffc6630d8d37f61e88781861237243c04dfb895614926fcc19b1bef02e409b4df5805e020a6f9c16d1be300ac0414def87d20f6419247f78fee1e3e40a878e9bdb11540158179010536ce0178db29bd70c243ab881d0edd37a638788270eb9379e1a282289bcb0a8430946f980ea1c4437c878f080d378e3fe87c69bc30fcc2d584069bbf04340674ddd8f261d363e9874c9bb713ec3234dd986aa066409a4dd789fe110a23dc47b00e9375611f8dd3807e015a6e8c0170022373e13280689b9b12d46e5c62b0f7220b44054797904a1e5a6e4c8350ed5371e27085429b8b01140444dc384be01a26e0c4491b7f117423a4dbd8e1a36ee41287189b73041c192472f904a1cba3a5c731104e1c6a23dc2030e2220543a5447988f210dc23d47dd8fbe1f726dbc47d096908a633c8229064936d61dd869706c136ce22884109b630e8c0dc83d09b5f088c14f4dad897a039426e4dab8b2616c26d4c2cb1b4f01f414b426384c6094c1924da586520d941e54da38b261742104c209041e008233ec66f0cf9) (ReplayFast.packedGroup 6 0x3d927bdc4af1eeb163426d4da58bee10cc28b8519090e36947ba8bd89ef30a8430a4f758aba046c21884dc9b4b013c01c8dad1b4a0a647ba8f649eef12bc2694f75887e117c6b8818f1ee232427b9c7cd0fcd3d8e6b3810f1ade1c341fa8f629ee305646fb4f6f813609941684f6d8c2e15547b5c5cf1ed312bc20e4f639ec61d1a7b3c4e10f451bae2be86ea87ef0fdc753807483e307c40104ecd89ce04aa3ecc4cb03cd0fde1fb807487f31dec41e43f7821e35bc38a870d0ec236ec1fb83f9027e052464880b91bee04d421f84410d3214041ae858d1a6e06bc58f8b1d16422c8c7b382991d9a01c458f8b23014e077c08085d50c2517fe2ff85cb8866145a1fcc58d07ee34dc6b987131bc61c343978dbb0e2a1d843fc810f1ade01c40d78b1d16420fe430185ff086617b42f785170a32121c32c8f67053239ec1a485cb004a04343ec8c911dbb056440a47d9835e2c74590812d0256063c05987cd0fb215aa2e5c071014e25dc491869502b23be46da83b10ddd0fe61fb8d371ae61c443c7870d0e5e36ec38a87610e2e043c6b78071035e2c7c58e8b2116461a747b38f63053239ec2e585f91dba056405c8df706be0d74220850107f23b36012810d03c2034406783eb0cd63cbc76686469dbb0d246488db50256063c6b8845f1db9172e7af87a28b7716ec2e586469ecf022c04482b70572010c02083a3065e1e041e6488f83221dca1fcc10f1ade01c414b8071014e25bc4b385c70a16100c6af43f78e2a1fe40878d6f1ae60a841398d0d07ee04fc0a48c91017237dc09a843f0876140444786030b1a0fe2447c5a10b56357c01984150c2a184c25685d31c210fde1fb858d07da04440f043f79ade0fdc15082731a1a10cc3898de30e1a1cbc38a874d02b23244447855d03a6075428b85f90afa0b446b882371ca6001c101488f87ee0a841398d0d08661c4c6f187150ff23d9c012888f0c0614642d085ab090e357c21484129ecf1c343cb8dbb17b2369401c818f1ae2117c7b2c61311a3173c20d8d668dd71a741f686ea911f026c58f8b230d3a0fb437681e505a21b5c083c10704a11a7e2e785e087f31a741f686f087ef0aac38a87f90e2e06bc58e8b210bfa17fc329869f07da3d8c3d183f907ee223c468862b074638741e74f6389be13843f18d709ea700c47a94f618e4a20da7afc3f51acd3d76214806c9eb7009c12b80649eb318ac3bd834c9e7337dc6484eef87ae3ce2768c15919213ae636a860e9d631134768410f80ea043c753c70d1b7605fc743c0871cef01146b34da597b204be01c8086821f04bc03a41018202043c192412f8b0636943bf8d7102e21c34038812f1e9516e62dc8e698ba6167a097c2ab0e5e36ec097818f011638f614c8e7a9b4b05c46d28f4a9b6f200c1844da59a6e1c346d2809b1ddd36963cb8dbb17b200e4043818f1ae2117c6d28d669b5b00e40444da589e6154c6d1c4af08311e1e3c386a6902b02e4068412f869220542768087000204ba416c5d51ce120ae19282358baa08d2413c25f00d520960c78e53103b0004043481582fe04840c78db51ae209862b984f308be155a128c25104c20c92409c07317b200e4408c70d1b760222407c67b1b590ba632882e88df30fcc37c480d88ba3a9a405c5891c7920160128e688fe3117c75847e388be39da3f0c45f1d711f7e3398da28ba319cc2e8440587e61012201c3f30805101e1f98406896b19d425a46cd8cea36da340c66f0d0119fe337867e896f19d425b46718ce21b32367c6710d9d0d4616b8350882f0fd420b441d87ea107220dc3f508350bb616a82ec88330fd420c4789873e36923bfc45f1d0d1dee3c4877a8eb31e243ac472d8f121cb23b6c81d0ed91c9640e87248df71dfc37d47238efe1c8a32fc8270cbd10d641384348017209c0054749904e1d223dfc7df0f7d1ed63ef87b48e731f7c39c47d3900a1f8a3e6c82d101507be41681ee816b20b405a47a1905a20aa3cfc82d0fc11df63e9877c8def205437b479b902a1e6a3a3c8250e8d1bce41286f28ee320943e6465f9026197a315c8110c551dbe407862a8edb203431545f18fe217c221ac7a108691d1e3cf843486131dc418447258ede0c2237ac76d061107be3a381ee816b1c9405a400b8dea002a37dc6fb00151bde37b800a8de71bcc0054f5780521042733c3fb1ccd393e1d68e648ab30fec2ac448587fa1212207c3fb081d167e1ff859e881b0fec206441587f61052209c3fb082510461fd8410897b19ec25e4db387f6393a3fec3fb1b651f463fe87d09eab006c137813a9ea70c9408782f3019d3d463c687069e9f13e47a6c5831bf53c4627b8f109e973a3c6484f4986be191a6fdc44d1bf53d1e2ce80209e8b10dc21f85249e8703cc26b4f418b6e170c3234f3f889a3cf61fd849d08293cee1fd84251c9d3ce61f38f2e80df026c218806e8ed301141fa87070e361e6402a8057010e022420c80df075608743b446f98b561be279bc7070e36015404380f302fe077a797c0491e5d3cd61eb82a505a13cce2d082371e63173c2f24f27811e3c9a797c04b06491da602b8055066a1da2796c69d0b42180a795c3090ede20743ab829e9e53117c27985730aa5382670482449e4f11540b9802301053c962438f248e171dfc3854f219e42119a792c4af01e61352791c15f1c01)) (q (ReplayFast.packedGroup 6 0x29405c813d1e92357c7f884871c953d2605c8d7109fe2c7c5918033094a104c2db85c31f923d227f9c117020a0c927f8c419083601547f8895a902731140038cd9025a35bc0a7804507ea001c66c8b1d164210946af8e4b00e61c3438884311b761e5c3848bd91026021c7f08419083601540c281871fe31b341118fef81ee1dcc3e04fed82fe021a7f5cfe103863fa63a1871e881b16fc2064815822a2052096c12d1acd383e0128e0e9fcf059440a4fe5804e019c035825701513f8e08183249fc306240434fdf81723f760128fdb894204540684fc989721212096cc451f5604b402283ba9f7301140c081411eaf3e4c0434f399e621072096c045188a001c66c813f00e61c346dd812d010d34de01c80548d833f2403943bb800e33647dc808702fe060479c412d830205946484007800e0a1469b811b188a34dc7ab825f00ea1c343978267077600943608d6f1f8e006c05780b91922139c0a4812d0692359c6dd8dc51fb30a6413846c19a6e31147ab825f00ea1c346dd87150e9a099c11b84a1000e114c68683bb01a60b9417e82010d82000c7dc852a9faf07e42cf4fd38b061aec2944f579a6e3f4c62280071eae357c1dd80750e221e3c012806b002a034424384030b4217aa7eacfab1b893f4e2188d369fa3033c33580d09f9f1a541b04fcd8942034a7e5c0751f9339242034fc7819e03447e2c66b05f93f0e20d8fc185323efe2e786129f7b16842034fbb8a060d7c09d4e75806639d27dcc4f309f235c47688c909f6f3eb46e94fb5883603667238dc481a7036400780d29f6704740f34fb18a02191a7ccc7e70f3e16c279fc4bd09ad34de6b38bd9188a3cfc7cc8d371f5f37547d6cf0900e93eae38d8fa98e1e01d27ccc279000d3cfe003827f1a193b460c780868b9300d42e48f3e8777001c1428d671f32311409f807902361c343cb8dbb008a371414c84310776074c7688d7108be184c2e7841d095e136a768c13f188a01e43868dbb008a3b440434fa7895e13521ddc13f188a01e43868dbb1b8a0a647cc80450862021c08d806d04ce0eec78ec02500cd0eee58f8b23002e3cbc13883bb06ba1854648845f1e393d5e22785bf1ead3e966de8dc49f4709440324fa18d6a191a7cfce5319213e7622986bb0c113e660b68f989f3716343784f9997b2311400382791a6e09fc6868d67027e01e438887091ba93e5e38680789f2b00d42e484149f2736f403c4e3f8b7a38fa184c7eb06113e4678884429ea33d442024f8f892a128c3234f8d89ce04b2768c18f1da136e62708514823304646dc4f898e2e01ca7c3c4051f071e5c3c54f7d805212947c14f639e3e1e627afc02b01ad3d3e2c684dc8b731a641b0410f81ce03ac0104007800e05fc0878c450b72023c5ec80951a6e3d8c09745b99ae6043c62285b91bea357c13e8d0d0b56101c73b800702fe1e2c7a5cdbb010d3a366fa8d5f1ae609f4686812f11a316ac39bc71b0e6b1e3420347338e6a1c7c0434007800e043c62285b900fe04442ebc58d03bd12b600a8066800f043c622800717b205560478df2800f043c622802b000e35cc0878c450b72020c13e80951a1a34dc2d5823f02aa1c1c3a4878d040e100c1728487022203620aacdd51acd001e6af80071ebe043c622813f1bea025469b808f17b21144017803904fa343411f83fb035e2c7c58e8b2116461ccc64887811ae205547b880b90e6e1404281813500ae09bc1ae87070e0a1d246dd8089010e0a7414d81910e4a0c9c25688d11f1512b620a84ad05fa191c067859f0bae0402468c5a10812081c1728ee68e6700e409080570e0a36ec3cb8089010e0a640c78d7108be1ccc0918db51f1207a4138473391a2185a003cf5f021e31147a58d5f07f611446b985b91bea00bc04a8d37011e2f6401c873304fa343411f8007192202e47468f7d0e0e1d2474b8f4f040e0b9471a4f7d80a603cc73a4e8d886a3df26ebc411081e20ce24a86670b6e191a3c0c45f1bad1cce26f84e10886117c6b84007821e31142dc8df5012a34dc0478bd908a235cc7a5802f007209f4686823f035e2c7459084e71f0e1ccc419829901121c6c390871d1d1a1d84384800703d60ad40298129025a0e7c19883cd01ba1e02419c0391a1a139c3998833000e3a347bec70700ad3a363a48e971ef920ce7c48e8d02591cce41987329f1712942074f898de61c1402b4f8789ce00e421a871b0112021c14c818f0fe235c27c2c29901113e0e213840e9f0310a40334f7d84063d3e2d085f91d46105276dc3c31db53a360f48e8c9e97043c6228d731ade3c9c0b98bd90efe35c401c8f7d012a34dc7a78d5f04fa34342d5823f1f02021c0c78f4a9f031c6c38e87490f1a1c24103840300a60b9424380f3005603627a7c10f188a35bc7938bd900721dfc6b881731f02021c0c78f4e9f03043c6228f7d012a34dc7938bd91ec700e47b1871d0e123dfe11f80569efb043c6f68c449ecb3d442034f4f9e9e32427b1c27d1a193a9e79780649beb11446fa4da587da07922dcc10f02da3112087c0751d4e043c03a43f783ea16e2087cd73021e35bc1fb8b1f16461c343898dbb0f2e378c7b184330bee369409f8149192237dc05c843f08821404281813506ba3d945ec8025021a034406784870cd6144c323855d03f2078401083eb1e5d3d9601c8dad0532) (ReplayFast.packedGroup 6 0xf2a814c5711cd5409e27f902582c237da811c0af01a9408680e901f9cba359a80ec14f00e5406e6af8464a03313e409d4e6b88be39aa80bcf4b0e0937e60ac8df8a02b171c75850138b7e3ac2808c6f70e21403e2b2900583023e7e6b984649e1f1c8c3d74ebd88be15dc36a817f0aad3a6e3a387a49ae71e946dd812e9adf06040434d678aca11926afc70b0f5d343600580b50de9336635d852299231e6c3d446fd9cba01d21ddc4e7086904b66dd875a800f001c6b340fd802a01aa058c4ff0355001e058800719b23a6c68683bb1ade051464880fd1abe04b437e82850e3635cc3c68de09d3f11447be43bb9d363434022812d016204fc14283bb1ae61c6c3c68e9f1bc2357a74fc12d08aa403a74dc27d02593a363c684049d0f1e2c2714e778e461e8a39bc737025d37ee33490109bbb13446fd420984b609341048dcd816e0c92101c4070f261e543a6870b0406372e00180569ae304547874bd98d2a3be2591c5bf084a1ff2590cddd04052c7e38580568a1315dc26b41f19baa16ac7b240fd825a03de01584511f1502ce3b98822816304b4015800719b202c422a8d6f01fa142438d87311d2e03dc0598d711b72121c08a80d1015e02e47cf40b381ee142438d878d01fa04b405884571ae611446af843b087202cc64880b91bee04ec1dc81a1022a04b40158b1f164603440678487163a34341798f2f03e20c9258ec5ab080502ce07b85090e363a5c3c6873101fa02cc09680b108a2357c1f984571ae611546b7802b09ce04a4057811501a2121c28c84030bf210d23dcc045010d142673b80b3010d139605c84e39d3e101225bc4e509c6106402a80df096d03f65ec80b3016203dc096845700fe3a3409640f7825a020405840b3800e33640c080fd192102c6096802b000e33648078d5f01ee02c46488161017202cc6b780fd0dfa1c6c38f8e970e8614246b885611b72070c2438ebc8a1302c464886fd0e363a5c096802b02c2020c04880b9000e336427f8df7034614242198781022a218c06880cf090e14540e08ec310ed14263c68e5907e604b421a827d050a34346b985ab0c02142420146fd9d0e03f60968161000e33640bf81891bee13fc6b840b381ee04b4015900f1abe02c464881610172001c27c8e0102760ee474d81ab061e038c13e8fc68163013c1f9800719b206040598d7109da1ee46b785610dfa1c6c38f8731086a1d0c729812b03860714058868f073e0cc407e87270eea0d323dcc0b31ae204b401581790dfa1c6c3988e53015e3f6a37ec00719b202cc6b88e771fc102ce6b380451d3635bc273852f000e33640c083f3163a2c840438fe50e361c7405880b30e621e3421a879b02561a3c25b462b80fa034225bc405080e106420d848b0b26373207bc12d0056001c802900f1abe2f640038cd90072372c6b881891fc21c6c38e87090f361c7c3a184ed0e6204ac72980af016202cc07b87d107e610d4347862b1ade15842a081c5096e0e7c37e87b88c57001c0968ffd1bd903de0038cd90836015402b821f01e603dc3c683f3025a00ac0038cd9163a2c8421a8405080e1a3c2cc84870cb2034431581790ee635bc1cf85610389372e096802b000e372c802cc9102c240126e5d00f1abe2f646e58d669d373a6c0964dcb800e33640c0852f00720fcc0968b1d164204bc38d871d0e621e34384879b00aa106420d80f51d3635bc2738fe5086a101409580b30d1e16642458dca9d3713cc74d5011842e0bf2807c12d00563e2e2128f8aa01b3d54010500b88aa05a40415009865a19fa803c3b9027540167fe8082a0071e843524feb831215847f550019b723f847ffc7230f953ff613b80aa9ff706040974ff18b8e086a7f1c02f08a21274212840e9e1b09547864f49823e3f8a704c4871b7315846dc4da382ca02e409d4c459e3e1c1a3dac70310521a923d9c5cf0bd113c61ae813c89df13bc278876f891a1ed43b745b188fa164c24685b10fa61eca409c21f1c121f7a17ac47d096a123471887b88443113c7be412d9ace31140968d6f10263d24218800719b2053c039870d1b762c7c59180451f7237140438fe1192205fc0c281871ae213fc012811501723fec09e8d5f1b4608842d08ff104ce17aa110cc45025a35bc0038cd9029e01cc388878f0806121c7a48813000e09fc6868c45025a35bc66c814f00e61c543a68b1f163a2c845918025017203546d1835d1e5e0bd41104da380ce368c0354f499e92359a7fdc44f1f153fd63b987c1096a1b3427185149027204c6b34fe589ce060439981289b470994054424b82263cba110c04f01aa0b9417e8205040e0c9c13382210ed601b43a780a90556092a409cd7310260114622800719b204b46b7814f1f7201cc648870d0e2236ec3cb878f1b8a021c7f0817f030a061c6b884ff1e9202e46fb8025022a04f46d18d5f1fea121c06584030b4216ac6868fe504be3fe600b821a9feb045401280b9009e31140968d6f000e33640a780730e2a1d3458f8b1d16422c8c06a82e51fea34342d58205040e088411b806b00da0d740548f2f05560c9c7fbc76b0e9e092a7fac007163e2c8c7f282f31fe30d747974da3822a12946d184d89e93001c66c8c45025a35bc7dc8c91008a053c039870d1b763f846b884ff010e061c0c2817f1b8a1c44384879710260fd458e8b2117b2))) (q (q (ReplayFast.packedGroup 6 0x6244c24fc3808a36ec3cb8fc3011111ce2ba8472a05f139c0a28128a03705442b084e11e353dce2c985ef1ee6391280bc7971b7601148388087095e41ea2c2c4470b09402601f841a8f8f10143e385129ff315d476c4f898b1211e27afc58909b93d360a78f438a2e3c1e7c487ca817f02fc2424ecf88923c1a6dbce4d00e533662798c0388a6336232ac2b10389124619580fa8607038436640ff8a16195424840f981fe0c0c07c4a1d803602f450dc6a903552856228840e942305a48174a0b89e63d32504c4af1e85281e01c870d0e2236ec3848089010e015c02a80dd075608744ffc3351c2d27ee0a387fe882b00bc20a49f5807227c680d805493df10b44f5c11509b927a640784d2807b00f43b549e7848a389433f49e39d9e0a5a176c2ed0eca206482b49df8f56119238cc0390e3204ba4edc14100e527560ff837e801b00347fc447388b611ca4dbc03101aa006c10d49b1831e04ba4d7c64f0cfd26b62dd80350829261601c901700ad06a616e82e30351260e35b86f0930336d430a497f9eca01523acc7590fdd0176088805c92fb0b741718f5e92f70a9c154832490531afc29348258b6e174c7eb47ff8e5e36ec41245b98e1e1e9c233451b8b6a3c42137c67b09ad09ae074802084330b840fc8f1080bb05c402e40eb8942149a066c43f0cf219dc30b405d80ba13e42798441019a03ac1dc826f021e06b2075c0cd00ba086427c84f30882146c0d6832301d6039c846826b0041033606683e50d7e1bc2066c0cd0ffe017427984f900221aa40d68323062e16e4138860d1fae203678882198d6e127c29340cd80ba13cc27c80110d5206b41918317087e08644068f110b3616d430982a104da03340158296819b0f9435f839b019a149a406c6b70cce149a3ffc05d09e613e400886a9035a0c8c18b843f0c1e1b9c35b90828d5700e404246a9877a0ee4138461b893e3c4228dc31d077a42321a8c0250056029a02ec51b0a4e127c02e40b3831e361202ec51b03c213e427b83e51df20fb41f581df087606bc02e828504fe425484682a7213e2034134843b0c12149c840840908c20bf42f9848709f2141484280b30d520d4430d88010ffe206c3d086ab0e0227ac4f8868906de192c35247018ca24022355c9fb13de27d432b83770d121a92354c8290d56260c4be898112fe0ddc09286a88d571aac19a8a09140e278c4ff861b0ce6087c1d380dd05ae36da355c33505aa1aac50e8a1b13d2285430d8673043e0e9c06e8db68d57195c1bb82eb0d561c044184829866e1a0440f882110061f7430d897b105215b4508497b8ada279a059c5f3135a02cc4c8898512f6264a4d6c9b7132e26e44bdc61b12f6201e40d8800816717cc059861b10021ffc403881b0f421f744d6897b0ada266a4d6c9af13b60db434486570d4925ee19b867f0c9619444d840b3874e0b5c2f9835113ae25ec4d689d50cde0cdc06e9057043e02ca414c1250d520dbc1b58a0a8d53323484d8c0286a327e44ef899d13da27cc344865706de049435483510eea20a284fc0a7212a10ec30484f509e616d47888317097a427621884daa13739442025095887e423e33c86770c1d422602280391795083e01c805680f7051c03c405d83c2423c28d83db07d6077c21f86e70c2619dc1539095211201ec02e859f1e2217842f18063041e426a84cc031019d0176373867700f6077c10c805d07ee3c4202ec4db088239b402e909a80f71b9c33b81e107ca0fb41ed83eb03be0a5c793807b2132426e2208317009a39b284cc325212f02dc7e350958dce19dc1f283ed09ea13cc22084bd062e03bc0748f1103f2167c010821900f60a5a849c71d21231e6c20e508f8cf207841f284f909ee3be428d908521191d2e3a58e52a11b09c475d82e11e21421630686e68a37078421f851b0d6e1b84307908509ad422e6e28b5ea113110400d8017002203c41154dcd8062034c06882dd1b99421e797806aa10b19e427a84f3097a0c5c841c5d31e21203604e880ca1031174238507f8c3211a283ec0391e973d2c386507b82fe154a83cc81d025141de011808f00cd41d62708434a0e71c44387878f0f4e101423284870aba149a296c0450835149e293843b0a5941c60228418a0df1f1c28c4fa38b1a0f940f343e78bea101a1f0c4050f8e14521ebc10d004a0f5c1f083e71f8e3cbc05b8fa2a0db115c6f8506b9cba11a2834c11305e2033a7d1c09b1f45419e01f8418a0cb39842025063829201ca830c0b920bf0d5c09d505d8c9a19f2115c0211cda08ac19246938d26110a82dc3ad0d95416622a81730a49415e328867e9df30ec477c50558caa144435350538caa0cc4828c37305d5413e32780fb1c5219fa1b0c13106c10f36199867f1c560f32826c58d09ad412e3d48466a0931864233504788ce3c3c0445045889211c273bc18f09da39dc04348138e221c3c3c78de11026101a821cfab1b594106279903f88be110a81ec7a508cd40ee648846699b3160466c50398c3a20043ddc7e90f7640de2e886290969204e01f87070f32015402b841b066a204a81ac70909c512de01f84e1096d401e8038df6a06700fc1f987070f321e9c02a841908ca03d42b181bd00e6392c38882f50f1e1964203502d8b0640b2818c15f205f13e4292502d87da1aec3784fed9fda0782815c67f1c56) (ReplayFast.packedGroup 6 0xb8410d516d85c60b7406a516b8daa15dc3775169804a040c05b80d0a2cf12bc2189165822a13628b1c4af09b1093612d824d064945860b1813aa2bf0bcc84c5119886244628aec25f22b710c47075159820602dc078515583064552825cde10f1e412a8abc487080545560a18ec68a57139c2955153816e454605d84bc8a57051428a4235894214aa0fbc1f70469453e12a85d50bd10976127825ca29b02f409e514b890e03cc26c4e038baa380a8a4c7f90c0115060c184ed0a81451e05c816101a1451605c81632131450e0b4813989f204e230dc5810c3543c627f90f0a2831604508513f876a0fba89ec16121d91f160a8856120361f14763461b8a52186c293513b829a07126d1c4f91b4544e60a6815319e544de37e84668a9315242a784d6a26b053c6dc513394aa43d2898c4ed0e8d44be079823700b144b627384e1195944ae17182df0275449e1e191258b1a078288dc58908e1436e27c9060a1a3140c7d850bb890e300a854c56308d1427e00d8134a0d341ac039504f8cd20bf2815c67b01da0c927f2c6790bc53f7e88087a49cc3398488741078136041a6ebc4251bad3f260a28fe49f170acc8154db7829236da50eca1d034d3b3e19c904e9d73117c75c4e87828a42a2726c64d0cfd373e012906880bb161c02e41ef85b207ba05ac2db01690ba616a82e887530ea48684d7188b63b3a5abc0331f152c6627d8fc8871b0e3486d4a15805e285220ac45108292a9652a8466840b3934552827f00ea1c543a68adb040a2aa62d08f9c954b06641f982db05b201d438686f3008a2d3a52ace61080d288621885ea935305947ef481581c606aa1bcc25f00d90d56270854085af121c8944251804a35c20ccc81514aa3934217819908ba0fcc128901100e600dc38a87130efa378c5528aa9004a201455e89a905ae2c641bc8af7013e373a16bca2102c60d5416b49a984aa383a1aac0b9004a040c4d480d101e2121c0d0835485af058c16982d7064a174c71949a98172039407680d11bee121c27f83559b722d5a16bc0b9004a0b4c16b82d520d20c941aa813b1352140c28082f90c8d094609f8153029e0b4c5108aa516322af45548025017209448348f2e9c9b0fcc16d82d9008a427a561c7051d0d2aa604e8e3a945b05fc85d41998292418c7269126820f009471d810d02b2041c7778198902b28b452a814f02a6052409f83f305b60b645548ac3080a121c28684650f4e002c0228aa5004a2052561c2db05b21e2c3c786f30f5201148878aa501722c6455e911b16ad2aa65168a55029e05245618aa9221a44a252ac3f305b60b6452a909e96931c3403a4a55808a00e45214a2d87e62d24808807300721c343878a4b0e5e1e9c8878d67224e29545198df914592d26892912b203a1c3c3d38d67169144ae1f98e4b00e6121c386872f224e2a9455e9129804a043476e512785b60b5c7c6512587e60114808c2db05b240440394e339c66183a891c5730a49081616c82d504093e562528f94a2430fcc725511f87e60b6c16c803908ce1bec3d74e8f82ca3a3a88ec519086618021bec2d705aa054c350837c86f30b5c16a814d07920de26ecc03f00a909460ae8dd8820f0944033810700d10946025804902320944036511b833613fc0ae81369c77009471d44f189fe13c288ccf4900d53f6e08a8fdaa22f42d472e901ca22b17d43a351139e120162888c0391e6d03060608020a21f157c232510d890e426a885c0391fc1442627085169d5b0ff4756452b88aa05e401580b909f23b9c068852b220f199419f827d05f91dbe2a1859508fa1a2c3b74e91884a3a42882c23f2155440e7e18704a2030fd427087469bf313fc6fc50ff8b9e402287ec421208943ee270851893bf14546f189de9f2b113c7ca4d739ae6359a87cc78b0f2a1e3c6dd870b21ef1ea40448057055e119a508c45514212c865908406a1eb158c23250f3805e127450a47d58312158427087d4a1e302e409e4b1f963e1e52877c58b08f111ce049842f08e50fe61d4868d069a0fe436550ed817204d2637c4bb0aa5196e32d82ea9817302c63750eb8a6e0c0a874c2231c89439e19b867ea1cb0ce44d750e3866e1a02866c3a9219906b607681aca1c3037c07d4e0d8eea3832815c32f0ca240aa86fc64b0cfd437632b82eaa1b70cec86cc66505f9435e34286cea1ab41f403950d38cfe1a9c3d088189c9301d47248b1c879b192c1e6509fa02201d26dbc4e71b6e427a868c68d0d9d433e01c8c45988a015a866c68d0a721b3a865c29905a143263a88244a18f1c2402950c590aa0082721c0251c8537a615d8de900f11f563ea85409fb7009407e8fdaa187022c09682b8a18305dc06850bf88622f9a82fc4f920bd42f625084dc8d871b0c3234e7f89f205ac73f50bb86ae04d2830c16320c100f601d803ca17305846f842b7825a0ada85bc64707fe410285ac56508d142ce35786469d370c7c1344473889611ca4ffcdad043a00e4043805501ba0eac4ff44639d36118a020c041030a021a858c11500d942be0bf83c303891f563ea8723010d42b601c84671abe015a855c4671abe374a854c4e7030204aa853c16f03cd06660cc81dca14b02f40cb8136a147054476350a189fe3a4e22f8e92a13f0524094508d8abe11a2842c0290825420e16b83a70ee541ee1d78670a0af)) (q (ReplayFast.packedGroup 6 0x137c84d848700ea1c346dd91d502fe1ee45f7412389be0fcc03a8039024640443868797035e281c339852d16c1036e24080db091a1ec407d412380ea3c2484d81af09be048c13a87110f1e101c2d08709041e08dc38687970bc6173c2968d9702a606645968a068247121c079813f01a61c443c784070e12083c38787a70e1a36ec01c84df07e6048c2329073010e15741c691ea824736ec69581fd0de6021c0bf81231d1e32ba877c03121dd4846847921088ff121c2d087110e1211fa911c42b094215fc7a28584a4430504659521f82b2033a90eccf9029231e27edc4311fb5486e27f9060a4331c6c6dd878d0f4a10142868464a41b00dc8ad51f7a41a11920d9d1f708ca06cc0de87189c8339045d852179b7636b27a8c057090e3d4290ac1890f71484e012824b80d2092c036518f8b9e463a875c52d20e21ee46e282231c8a386c8755211864a0a8c168920f876e1852858c4312161137e7e585a109bd482e6e28adc89bf482c26f505f88be3f0a151c2a320bd48362ae843113d5482e1328a20a413058c6fb52079d1e05fc3dc5205885a42c28fec6790bd1436e04f842f04ca42c282fc2a506491e8e0b5905e89bf09cc3d191fd09be436c03c870d0e221e3c6f0845d1f862ef286dd1fd0142053437c90db17711e8e8fe87a2a1b72e940a0814f1726436c5e0520384c617aa900c42b1f1147fe06f82f4a3930b748e451fda3f2137a8fdc2a104e147e603a87110e12426c2438fcb0b4211fe215847ea05710ac2f54fbd8aee39aa51bc6d51ef128ce03a870f0f4e1c346dd8f09025e204e0db84648f47028437c8ba489bf137c3d186f904e62efa3d1c4df04e601d437c82ab10251d563c68fbc8ad33ee463f44df854201c405080a507e615a437c8fcb213601d489b8e5f0b421c3438b85f50aba1e5c3d184df0a0e1d5412c82d1008e158c1f483d90bc6173c2968a4517d62fb42ea8e6b20561dfa023ce5f21360fcc7e591370bea01d438b87a30a0e1c346dd8a33146e2eb45d887b9008e05fc3bf8bb28eab15745d285631786117c80b8bbc8ad30aac1f986f90072410c7e58f0900ea426c89b8e5f1cb60cd438687170bea08741228dbb0f461d5404385070fba14cc0db8568a3ef1e9c3d287a90e1e36ec3848073025e06c469b4f6f87da3dba8fac153028e32aa4f3c33713cd1fde2d587f68bcf17342f34f5b802e00440334eef9dde3d6a8f9c6770c21204e4098d1ea3e3157423251ef8866144a8cdc11102e212848cd80eaa2e716ac8b98de0a3c312ec0ce8554a1df02e48d64f0980ea3c2469b4a3d890e3b72305c6770ddd028603782730c1628f48f791e1014243ba8f7c6f908562efa51ec2730c160fb437c91ef1782161c51e51ef8df216347578bc323db157c72f4a3da26e1be451d8a3d177a011c7578bc2a22b434409e5065a0ca119a7f6c59b0cc217aa305c60b1db20fb413986f900720fcc03a8fcb21361c34388870f0f2e1c243d3805501e63fb4243904d095e41c468f4fed9b7611947f680870aba14cc2838eaf1a593fb688a84669fcb121c746459b8bd617a42cd85cc8c1701d438887090e1a1e5c6dd858707da260c37c8fcb0b4200e402a805701e608dc7f282730bc61bc437785cf0ba61abc305852d15ba3ab478884430a423fb28f5c17f03c147a61628612a19708dc8654ed98b1e028476c51e7853205fc0424477887a10e423b4117822e451625384dc9c6f127c71b42f785ee45128f2c3d523c71b64377447f8b1211fa8f0c6f9177d444e11f911300e944262b09108a3bf05ec29351dd828e050466f482982f620a2277c4e709dd476e2188dc2a3b31634377413982be04e28ebc3e502ba0782075c58301d54756088858302e2149c0f0838d01a546b608884a12359474e25e84d8a3a315dc25d909ca39f2b8c5738f0ca39b19842e651cb8eee1b2a897c483097942f608a90bc88ff137489785ea808f0fcc7e580752136397c2d385a30bea1c343a3879708fe13ac29887cd0832105c3f380470ba145fe03a909b0e1a1c44243917ea3930cec19251c7871e0a5a8e2c5cf0c1d39f62798e7ca387097c2f551c185be0b841384dc3804e370a742d0951d0946fe2438b1ca37b057c0f051bb82da033a17dc4a705f603523e4c7c90c0546e63c58de0a36f382c2e84ea98b1a3aa28dac16d03cd46ce0b680d085e70bcc06951b18d42180a8d7cf0d023201b28d6c17101a146ae3ef8e0b9c1603ea3e0c7c10e5a03ea8c1c03f230546a62e78eb8a34f12ec7385183a306015a8bfc7090f2e45fa8d2c4af230d460e833841b1bb2037c8c151a39baa1c1c382878d0f2e10148338487234312bc826519f89f242928cec255086240ac26d519ba1b2034a3fbc4070fee18028ccc17f1d1d465e1f98797096e1d1a8cac5d30c1d372e6f085ab047e1e54590870b1b95464e3df84b4a32309ec0034b19892e2c6212ec25d0bc5463e14c8610a31b015c8c5c5a11dc9462611b85e2a30f160426b4b1981762c628c2d0091dcb08dc77251838d9a386c3ef51819b9608028bfd067141237628bec237043545ee25c8e6aa2f308ec7cc50b78d5e1adc85b45ff8d4205442ff4f998b263e642e8504b8c32412a8bbc7cd0fce1f7a8bac703102d457e089915e904f009c2188826a2e71e4c3fc8602a2e30ed41c783ee817b02f4010516f85ba) (ReplayFast.packedGroup 6 0x4fc8394521889e16fc304412d8c860b8416f8271053204b453980750e1a36ec6e28b1a825b1484321831506260c2c18b82df025a05340a1815114ba368c547412d82ee14841e482ab06260c2c1f7864308c204b4054894a825b20bc0bb852107920b8416f8271053209fc155831306160fbc34e86070c8605dc155846105ba02a44a18953135601e453281ff1b8a04b415a49ab8e2a1c343b0877d1b760ad44ea920a905f05dc29083c905c20b7c138829904fe0aac189830b07de190c23082dd15022b740a680790e2a1d8415a82370152252c4d5860712a51c868bc90088a430a0c2909243157114863218a5f156e1c8403c87110e121e3c4178a01146a426c24385209403190c52f817705c20b742028407090e16848b680f3222601648be8aac905f190c52f8a1f05a6009470b8a348e430b7c0a981471592368c54e4643850a03dc0bb864315722d145988619105e0114140808716261c843b08ef1137b0b8416f8fd88c87190c31a80f702ee280450281fb0b9a0aac189830b05c20b7c14083ef137a412c59583c904e20a646e287210e3a1d843cd82b51dca14b24dec2df05ba2d7c58d85ab0792280c50789bd12a52816502827d15b92816022827d05c20b7c57486191fb2411a500c177159e09f48258aac93fb181c2e649bf88c202aa4acc6192155252e16f82dd1286252c1b68958937b0dac03e89be935724e40ff894282ef25140bb496b87f600bc7364965894a28524abce970aca051427390b5086a17dc28b4951830204bc6dd87a50e363a5c01c8565028a139c7e490b50a2e00242fb8434928b0b8416f91fa9257158c3bf8a92923305fc16f82e314b6062409e84ff152502c6189831705be0b8c09a80b1225520be16f82e302fe06040c48aa31d422d023c3c2e105ba3fc23c1c5c708251a9e06e8f2a852312948b6417785222c3455982dd05c605dc52080250a3a2c1c8878521022a1e9c24380cf1d2e04fc6dc451d894214820bbc1770a3a2acc16f90211ae629b40bf8181227a2a820b5c16b14011486012811522d914762c08b06852315dc0bbcab306260c2c4d5817705220fbc28e85650ac61484583451d86260c2c1f78a6d15660e3c490814f02822c1c5008aa085232acc0bb8a6d13560a44577851d0d4e2c1c2b2814f12421e0c1cc896a8f070b744a2832905be25343c486570f051a9e55989ab0522147457782df05ba1414353894d128a20bc34486570f0e1e22417c6bf12d51a9e57785630a432c3435f8e7c8a3b2bbc16f82dd1296250c4a88565160e1afc4ac86890cae1a9c417881b0e02255a148cab302ee29b44d582df05ba053414889191296250c4a8884d06da15942b18959160e2c34290851d207d246655989ab1232159458381b906260c5c16f816512ca06944954965956626ac48c81b906260c5c16e8365034a24a248cc2df05ba25341b2894482ef26ac559863f0c6a0c4c185817707de2bbc6f68b070aca26f414286c685230b7c16e891b12320d9448e4177935637b44d58ab30c8618d4583856502ee41b41488df5161e2b542e68af30b5625924d5c461135627f405582dd05c6008c0bb8115019d280627c912a93fb118405449ab956626ac2b28b070ac62c342308e9d015126f616f82dd137a27f45098365140927f616f82dd06d20dcc4fe49bd85be0b745008a0d06da28624d5caef06260c2c1f7846105be0b744d58a01141a0dac8b089bc93570b7c16e89ab13fa0dc48b089b293570b741b283671356458603e80a886b702e41ad9160a48f0f8c37452458cd2191a921c44f16ad49062d08412a47f09e45c746c39f3a1b0c28dc5bd0a3548f605c817c882700cc2528425082548ee40c867ca45748ac38852398b8e48de21285eaa31b00fc3d387a50f521e343cb8709080e463480445e5884a179291ac487081b113c212840ca46702e48b05231807e134c26e84af01e6107402985cf046e17a27b0c33704890f1e1e38f60a45f109c721522d9e92019a52eca5d14b60c92915c78f080548862b2855f183d38560a792208d87128460146b38d661b0a2f3c6790c5a18e42f346378c6e3852835d06b00e9126e24d80bb01a13906720814f02822e7a362c16f0d8a03aa914c35d04e1489e913814702a632ca913cc97029235da8eed1dd192e053463c5225816204ea902c39501a947e62e78de4903b060440e902ea3ef47dc0a6815319f147de66f814f1aed08be0af90a4845708ac1178324a24705243ff50e9a1d2386c1814199866a00e46d68087043a0662808c4f302e2448a6b8c42b1ae13bbe16585ea824709e4808812287af043477783d6a023099480891f69e63168479851f784ca137c03a909b0e1a1c4438784870f2e1e3c3d384070b4247dc2188d931e6214b28f5c0750e221e3c203870f0f4e1c343cb8dbb213643ac23250ff9b761e5c8755011813e4812091c2730245385e03a8a33140d048e09191f909be01d43868dbb1db22ed470b8bfb1fc201145f74e178856116c2ba84710876405c5f7419981ba0eac70b412389be048c0cc8bf5176a01d472f90210e1a1c4484d85631b761e5c3c78041080e196417a907117dd066626f80750e1a1c443cb87090f1e083c20382370b4206645198d9321fe178a0cccacd15a2281a091c4df02462fd403a870f0f4e06645fc910f17f61ec61f6916a8333)))) (q (q (q (ReplayFast.packedGroup 6 0x117c4098fe1031e337c8948c969ad7157469e88131ad6158c66f4d6b8862046c84e8f4f1ac712bc2438f8720e134f602286d508be34ee30a860f0532173c7da47559a7a001c6b68d3b0eaa40248d488128eab00e469d90090eaa1e9c3d287a90f1a36ec3848407080a02246ea865905363e623aacd3b2012173c83384650a6e04bc4c2871b046e1d542f14d3b80721e743cd870b0e4643da002cdbb0e8e00147f04d1180da12b47e3820d019d33761f58fb29893068c1ae90f096bf47dc6fc922695d337e4646481396be31244098d6b008a2ba46b184291efa129408a843700ea1c346dd87971b8a0a6426c8f6b0c2532562528f4e95d32d7c624881315d2001c0918d3b226e426c03a8fcb0c32121c38785a11af23e743d38d751ace250c66e4bdb88620de25afc27d16bd287e3d38a1f0f492d7e6888dc115d2001c1428d79102635ac6f0878b20961e5c69d852d04ca173c595c4310bd124ae2e085e29027204c6bc827915d224ac0538813050a35e2409cbdb1b7e358c4098b5f1a75204e5958c49192a2f6c6df8d6315d2001c5958c491256372c6f08d3b0f161e543c780951b761c2c3d488129bbf08fc1074dc181ee358a6dfcb2b01ee31226d2c4671abe34da595cbdb15d2001c03a870d0e221e5c3848b2b0c3234ec26f8d631ad640246e98da38b9e08dc5a8c4250bd12cae5749137000d24ae5ed892b16552c961f68f9a92572c946b18451189200e421b80750e1a36ec04482991ad624ac03a4b25964a35e421b8b5118922d7c69d8d6b1f861e2c6f08c95851234425afcb511892372c13e8d1096a32ba400384df1a762c9e30c9136964b00e4574800708762c94593845308ae113c6ba8c491ac64084503807320c604fc64a8df702fe4864043492b8e1a1e5c4954b2b96a22cac13c8d3a96a32cac69d8bdb1af22d4426f8c49051234446f0878b0f2a1e3c6dd870b0f522d7c01c80892196083a5afcae9000e0fb4409ccdd0072021c4098d3696a32d5c6b14b2b97b62ba40038b571ac62cac6bc8dcb0c32344489b827d18912cae5ed8b571ac635ac5958d1105263124595803d8be600f2595cae9000e375438387050e121e343cb87a9080a101c8338465090e1684257855d1f3a35d46b384d702223372590c23f12b12c6e049842f08e92c3e8818dd495df10ac6df4ae988ba202c2258c49086e01d43868fc31ad52b7622e880a959f10ac6e0442188423e2251ac03314692b262238ab98afe10ac840441f883e43ca511c57f088e12845114ab79bf244a42438e732136358a556c0291f0112b600784ac954f391c8384aa3990e063c6a24a9d801e00540344a5d802e00440344a5b808a313252bd22b00f128de04e8eb6856f0adc0444a35883e12946494a278e3a1e6c384871b0f1a41c42028f251a6d288e27c81650a491eae89a87cb0e2e40721adc50306b51dbe0c4855f09c214543e187cb1bc636ec3a287ab01160714158908c81d738140b883e1071a03aa2a0c5a10829060e32c87a50ee213b42a0913103061dba50fc7311b76207250cc3f309ce2862255c4ab202128663a3870d20c5284e2b884f31cd61b5425c90b70dcd283e22f8a368bff159430c90b50f4e3a5c72c85fe941b15ec8404a05813236fa501c1810f711d9e03c87150e261fe46f185cb8b96180239cc16d011e37d20abc2eb02ae1ce43b34a018ce6164c8bb49d587f6113482049398d1a0d3249bc93d12720ac449b4721a076402232dc0f30923109426e43e182e204447e6434b8e6204a20bbc02502ed0a46015816d05a505de16e82e3021a487a01dc29102ee00ec14291c114f201d43868dbb0532371459842d385ba0b8c71a4201804a377a01dc17704f200ea01ed09b00ea1c443c784070cb21c2438687970e42374a01dc17707c209fc4ea812d022226f4500803b14ca16348bf8adc807704b408889bd0076468c540403b847e04b408881af05ba01d47d791132136396c38a870d090e000c01d874d0e5e034c5908201092204fc0b8815906561c9c39487650cb600041698a2316a22a9c01e834b1f1928060968111137a0b745368af900ea426c38687110e1e121c3cb87090f1e1e9c069840702e2460c8878b0693ab291418b812d0c8a04444de8a2700ea426c38684870f2e413425784bd2352105a4dec2dd05c600ac8dd43e1804a0f824d5c11b1ee925f6229904092a712f47ba4791821a45b21f0c177050a04b4086916d090e0b8c16e80cf02b205c409f83f31c962a3c52d84e7080a0f843c8855f1bc62a4c76585189297121c4a1c11b08623d3a26ac11b086213520bbc12d05ba0b8c4a18a5702ee2a5c011816d1bbd05de4de81769287252c4a1870d137a485a4a5c12d12962c3c04a803912a61e2c3ca878f1b761c2c3d4808700aa11940bf80f30aba36924a9c12d05222d14202848702da25f24a5c291168a0b8416e8039137a022438d871d0f1a1c24203820f0b4208dc11f8e1f15d1250e03a8a96852300cc0968111052124ae7df841a923311446f946438e1a1c443cb87090832015421284af01e63dd22f2c4251e9d05ae2df85e4825b26f4096864302d62a5c0bbcfab211505ae0b586fd209205da0b5c1770c32190c189831714be2464861808b079236ec53987a5216a11a4547816b125524660c0891882d705ac0d2412d850604b2417c6c100ea) (ReplayFast.packedGroup 6 0x1f067dc87c093e3001c69a8f3b12af47ac69947c193523212347c4251a6a04a46994595890e40142024199833201d4619450982fe3dc20ccc7110e121c346dd81af15e22bb469b8199041d141e01c87d4896f112c405447fa03a36f47f044799f563f820c1c1831866112c55c41839a6a013c0948183159234e20c1c04f0252053c80e86c108fe4482094c183000e2f1c25b846708ca157409484791866001c01f83f51d3a204c8028405080e121c2d08a111f3a321405a85f51ced12de5e38183025200fc3d387a50f521e343cb8709080a419c02a8583090e282223ccfad0252128423c44b39b76066223cc03f00aa11e4388807488f303cc3cd91a120cd04a60038d39025230cc8f688131bf2321483181491d9504a60038d39035e00fc1fa8479102612cc09487070f32015483380f3095e14242438f8682532bc457687310f1a1014203848709161224283850d02da37e4088802b01a232140578f8d025210d41d385950d1e3d62259c03f08ca27c43d387a50f521e343cb8709080a419c02b848901be0cd43e084b488f306bc01f910f0abe1e9c3d287a913e21e343cb8709080e402483380570b2612cc10f8335236d060e0038bc7007e2bc45768cc7030634e48108d670aca30cc3d387a50f5227c40158e970f1a1e5c38480f3080a101c80484b700ae121c2458489228e32140a291970a2e06ce3438a0083072f1c6638007030630cc23c870f036601ca0c1c505000e0fd45788aed1d3a08d44098c850ac644cc87a87a703063a322dcc0451a7500260c08fc9010e002438d8dbb0f4a255a1f3c14900e61c3c3d387110f1e16e4218842520222f5423383e7143140463868dbb0abe3acc40945b989ce05242dc87131bc61c44384870d0f2e15942ae90110a32121c26e92310222335a2dcc70d1b76157c40985650b7240ac819806f19ae40ee6e2903585321fc2819c7b1175116e630c85b8a0571c4c6f185650292139c5e38cc702363d3c75190118d3a157c7648812a00f45ac7ba914f234d3ace22f8eb31b5940163c5878f1b761e5c3d490038f7241c429b84649fe336ec384819900ad3f4e1068ddc8ce30eb433f87770ce13f3612f90b093d712944f54fc18b56295a7dfc25f20553ed616c82db0df53ece2e985e09f0f10143c787a9221e204c202878b1f0b36ec22f86d51f0a18527c0c00f002a0ec4786806a9ee71b641de85568ebf1944380900310311d763ae875f0e921c248c04f6d9f0637822e5ce971cb2172a31dc62f0c761732403c8070cfd20e6365861f100620e279bc319061a09a2792c18f13093bc650f8d669d974484360870d0e221e5c38491829bfb4484360870f1bfa3b2a772c7b91e1e1192765c7a708c93b0625090109d6f3d8c2964e8b8f1a40d24edc1410ffe1c344ed4e858942450273ec0451aed388e017845108be165a70fc03f13e1380e22d84709bfb43fc386459787f6165a280c5030a023d02403c8070c3d377619e90d887a719cc197821f1bf90f3e16e833d06490bfe1e982ff079d37060ed83ee9b7f0d7c13849d9934e0abc4ec4d798ca2388c3804d77a1ea3c3c7f04d6d9fc23c3c85444ab889a12aa66ec58d19b92c6e2258b1a9ad7114c7e94d6588563d7a17dc03105f5344e25091d483ef0a9c0fb424f849e380a66fc1c922e115ce2b98d12940b112c5024c978172401a3c3c0350f0d1e4601287909897117c7424bdd809245625b7c33721bd2b160968ac496bf00ec5b74b2d88be3db2513c5a71ee511e68109032816b02d4003842b1ada02d40038cdf0b162cb4223844b189611146b2843b086e2d7c4098a2717ba027423c4a27816a001c2c58a270f7226c40bf8f71192d2d7e05a80070b16405c5af8f9699bf2cb405a8007088e337c2258c4b23ee01cc3868d6b102602d400385750f2e36ec21d84371b7e05fc2a98d6d095e01146e28fc1083935ae6dd8dc0965b02d40038b298b124202497c589125d1d5622d880a8def28d40034643847e01d423d87110006431a2cbcec11bad1206368860e816b02d46b2848101ee312a240c0b51aca120466f90211e7635da240c4811ada02d46b2859717ba01c4022806f00f21c346dd80890532190c73d46f59f1e3d3a321c4a51efa44a421b89808b2f02d46b2803f0c8601ca240c48119be02d46b285971e76489a2cbc0330222129476e4481827e02d46b281af1c3e47748fb8e751b6613e46ee40b588c235ac5ee8755016a048c62540b5816a325c6b58bdd07e62cb4594848119be35e423287a70f4a1ea43c68dbb0e1210142038d37041e121c01c8f9f011203cc19a821d031a062c37b86f50016165c0fe81ee9af3120466f855d08c235ac5ee8755012a0fb408891b49a2713cc82c46f7815e00ac8d944819ad62f7405a8c970dee401205ac0b519be120437bc5630aca35e2240c16108ca02d466f87a51b7635ac5ee80391f3e3f840bf8e8b102502d609084611ad62f743aa83f3165a2ca414480391a2639f42ae84651f3e27d43d387a50f5203743c68dbb0e121014203808900ae0eac11c824103fa1bd437b8481016939f66b58bdd0072056c2308755012a3cdc3c68405090e04440158edc9c9713fc0bf81369c3f02e48ee4dc1831236fa6b5cd6b1ad936fe3dc8d6c9af335dc6bace9d102535ae0228d6b08ca1e9c3d2878d1b76101404384871f86)) (q (ReplayFast.packedGroup 6 0x2204010406190f2008202dc0c300c228241da839d063a27fc48c89cd04a6032419f82dd178e43640fd86e500b6188431e8e710ace1b3c1f387dd13a6084c12347dd8192159c31086cf0c7a193c4c589c91386433410988371332206c87145679382193c4e743e7923e193c492405b939a2f1c372805b0186018450483b5063a246412982dd0ace39c41f3811501451a3e55b8e0287cf24841f3891a8acf018406189cf00c228241da80c31232094c4ff8bc7073a27344dc899313ba14e4346833f21b207ec7e9856703ae091a31ec64d0cb2271a2b3c92507cf1ddc49340c1906a0ea202dc0c30c7a018402d80c914120e7448c82530b02149c4d989d11fa61a34347405b8c7a1154282806114120ed41ce89ff1232273412980c9067e15742938525139637b486c84f503ae37ec7e9820b03f603041f3805b0ace265c4cc8915133d159e48b85670fba26e44ee868d048d1f7619b89ae8acf20843ee89bf0acd245e4d189c9138e270c19b864d0ce118f60308a09076a0e744ff891904a6032419f8bc70cca030c86c81fb05261b1c37286831fa61a3c367863d1316268c4e489c7138a2664866821d066e0abc86488368d1f27444e089cf1336193c8e590e68c7b2f1c33280c3067e436414986c70d0618f437282dd14120c7473881fb00c20ed41ce89ff12322734129868f0d9e3f4c1f38915048f264c4ee89a513ae267c866821d055e20dc41c875108c2091c02780aa922b193c48a43e78a5e12f41f349158cfa205c40f88350ea60ea44d389a113b208747b046cf930e26ec4dc85390d9e20dc40d905d21c626d410989968d1f030c7e989250c9e245c49389210d1e24525e3c115067e27345e3820d04d12f1e48c8c85178e1b9a642c33f1bf530ce00d827095e315842af8ccc924324844898539124d283667285631b051dde33e846b8eee0ea2030ca09076a094c09f90ed00c1076622b860880c30cfc12989cd123227fc50681d915e237ec30a813f086e37c423580ab00be01842f54bc789a217aa578cc0b1cf637ec7ce4a0d827e28241da89ff04a6032419f811121da2bc46058a0d0a4d050e0a180b502a2052c63c4143816a33e40a18cb295db2f1c5768ce5028632725e3cd61191a051466a4af1a20e24643734aed82a2052c6384ab7886e10ec2ab4a199dfe204a506ce7921b128264e6833f0f8127fe4e6833f07661f024e6c273067e0bf431682dd1bde0f64827825304c6178c474822d04e1272e21c84410a49265610e89e6931b14f418149658cee1b9a3dbc0e10a7a1eda48cc677076e4722474c3b30cf208c48e44135a44a04d2129c3b1067e094c3e0c11107dd12ae288850f11d1094e1d8833f09560bf431691c9209e094c2ea85e28def3d843258e250cf91a3e19b867089570cfc1d8811104e60fba20fc6a10ecd0f9e1f3841f139614f44e8441f8a7214dc4e643e7931e263429a899483331a5477c40c7866e1eda060c0c7018104a620f8129198e0f9c699891903310f9e1f388130dee34e434780070abe1f045e38129198e12ac6198965080a121c088802b228e32140c78f9e92cb0f9c40986f71a721a3c730800692af433c4ab80728def12ac50c8c32895701c40ccc7c1178e04a40cc8cc687cf04a466383e7000e3afc3e08199178d0f9e3e089650dee1f045e38129198e37e464284ab1a72107c48c8c3320c61c3c3d387110e121c343cb8d352012374c2e7823708ca05ac1f380b492af1c44384870d1b7627fa3e0c7c10252331c20f89571412097c110829692af04a46638957146e001a4abc7c11866255c69a4a0982363d723e0c129198e008c20f811b02da10c4211c06d095a3c4c688418388621652094c4231a7234d40c18007025230cc0228d771ae904a65068d33030634d409484230f8234e20c1c4231a72060c5e38ab7141230ca55bc4231a72286620f8dec830728340c18d32941b10942118db31a71060e21181831a71108e21180070d1f107c90045959e1a092a211c41f2042359c6198ef10846321421c90b88847107c3d387a50e1e1cc46dd901d103a30cc642802b02c202e485c843b204a05fc04380372019107e69a868f084630cc0498007011e331c20f8d391ace011477887a51aee32146dd881302c202e472587b8884734d42118d33083e34e434780450b2a001c04e8cc7203a053c38687111b761e3c7f0842d1026116c2ba9045016a28342018fc10b423efc67e4a0d8aea1a3c24389ee8b2b108c69985950e1a1c4438787970f1e1e9c202840708ca36ec8754595884634cc20f8d3900e21184054868f20c601cc642813f156e165489444238846331c34784458236109c64a4423943230cc0d780a9083e34e434780290846324c24387ab102611145064a199d3e1a3a500c5f7221127c62bd8ed28d1f2f1c50c8bc70d1e34cc4f880071a6a00e404b8cc70896107c69c83f315da1d5440984e11fc215843ea905703121c6c38e871f09621cdc3c684350f361f4420290090a86122c3458a0093e31a3c4b2cd3308c22bc2347c96508561a3a20fc41f1a6627c47f18c329a7700bc22a8f3c883f27c46198e9d13e230cc69d808f198e107c00388131cfa34d269dc41f15e304a469a4ab9835e02aa20fc9f11866025c0498cc7178e107c0c18d3293e327c45e380711433066405149f193e202746638a099a6a) (ReplayFast.packedGroup 6 0x35ba105c20b042a00825c8c0df067238bc33f4b1b8e361e342014b0d808a06240438fe91d8d2c1e2c681d709ad2c061ff8f4695f30a943f84af3986604ea1a9c2a904e20d4c14b4af18052109c12543af90321e8471885fb075e1a8a56ec3331c9a2b567158a08959f0ecc1638a9e95670acc122830507a12a8619c8d78953f075c7554a9b87860acc49b4a6d8d2a1b1a05ec049017925661118f9885870b0c4ac4a5785660f2a520ce0d102d0ee63038f1684ab0ccc340413182620ee412a4a31872e3f4a211c025084528be0e78eaa943f0d0416483ee94130e841e54a0586760e241f749ff9d560d8c174472787660e4415f83ee8c470ccc1e88e2b1c9912d619c80df21c21c9c3968e07104612d4311867e8a7b0a0405343a78d1214f2092c125074d277e7868431210d277619590dc910321bc43981ff1101276633982230fb914f6287853c93af037484142318cf208c419249d39826186461049d19caa44fa4e7c60f046218524e6ca1f08d1271e1d0821d065e3fda4e0c6ad0c1107de0fb91188faf0f240a68de8818303043eb47c98cf6136a2c7c4e702961f2428b454f827e27045ce89c724462e7c0a98b9707ca163c21581111eea07842a786ee938327044e3c0931c8205345cb88298942160441449c1938e27045cf8153137e2e5a4e4c3e51f35271e4e38b95174602845cc85e5822212942f249c793822e7c0a98b9707ca2e8c30c80750e1e1e9c846916b174127065188a2f027e27045d189c7172a028479d8b98938f2c9c5d149c1938235aa2a7c54f078206b24e2c0751387397483f49c18a363e724dfc3e50d7a3e6a4ddc6190075190e079864293730c3c18681aa82af14340ab46058c0a110a4dad20501a126ce00f89a787620ecc13849a5887210f4405448187fe0ff421e85c50bb2120432349a38d5a1ad475649a19e6e379a3bcc21d055e3d821d3c3a71cae065439e8778933f0ed40d5499b810e3c3c6b3499984ca42c2231c55f09c2118a4cbc55f09c2277a4c9c45f1f861e2a4c6c26501363cd4034498b82ca13e47478c97035525ae01c90f884a71a2412949598682089c13449278396028a2acc5c7084a1562490c44b15b90d2e1a5871a923f1e2c3c790170f5247c248dc7c31d451d2609f87fe8bfb3d9410744499cb608dc91c4421807e3e6420d4093812631ac13e809318d6108448d8bfc884309fc63c409981464802049c09918ea11740498c790892202a04cc09318f210845fe809918da01d4388870918e637545c8822123d631c2210c093050a31e2049c91b17fa0264636809318e210845c8904b124e31d2210c0991b9631b2049c09918da31cc0498b91047e10844ac8c74884331cc0498b91007e0264636823f00ae1c146dd8797201237142e7829908ba184a049c91b17fa17f463a8093084117f648d8bfd08a238642d08c73013231b454d8a9f0c32119c3d387ad0f4a011472c87490ec236ec3cb90470bfa1ee4838852d053a0a6c2f680e10ba21fbc3b9823d040e0ca415d491b813231b448d8b2718e9246e639845d122f01d47e1870c922b117c36a8ea522d51a9e1d586a68f7f0cd4795409981321efa34cc4bb03490266215809918f228d463884df140a2ff204cc45d04e631ac5678099013e2ff45c8869921fa24546384699959e02645fe869908de16fc7774915824631b47d78c728f7f1efc13b8bfc8f7f31d448a87bf1721245613c8c7910762ff413282a109be31c47be915b086e005c7bc827104ea36d241dc265012242c23dfca9b153e385a34cc12318e1150607d8e290e0114f619c864b21a50f360dd83cc860f06ec1e683071d9d04ce34c81331df1123623e848e875f1884313848c870f14f41d7898d21ae1efc41d426b85ba016c1c4831f0646040475540ef81de09aa12ac38717b10466243854080d301a40258049235d01a6033806904aa04623c8c18912251e1e2438d6488eb13842af8f4285c7251404e414182820604489429189961bc204ec09d16022be41488ad505c600b401a8a6d23d62bca171c09d16022be41488ad505c62bcc8f5891e85c70c5418b82e3009a0fec73642e385222b5412f878715e6246c2d0809d160204b43c88201090e04fc0b68a5714d9027622e809d122e11d4490842d148102764908a41013a2acc57c8313062e0b7c171809314da3ee40228aa1122a04d438d813f1e3d245e4908a4105222b54013809d15662be4223844b1cde2c1c5368037029e3e4c48a409d8b162484520809d1d69245616f82e31fc2021c501891685230a4453682e105be01d43868dbb04e20a6448a4917954205fc7508b0c8523245c148812d1602249e22e8b1a922f0b8416f8a41124e2c0401d898b14da25ac5798de10f1600e448b496b92d60c5418b804c9317290417082df00e2262c138870d0532485a4c5c07514d9261e2248b28924f2904490cadd08964704536829920850d562b08354923f09f4536491b804e45ba100c2dd05c6080248cc32d1af11d761bb875c922f36ec7ec8088922b371457c47dd875603743b547db807225fa3e0ccd115e2333a367ce5108051a6e34d8eac8c7b13fc919456d96de0cdc716405b8712016a2b3cc6718a216ac61643e79c2a48721ced05d0fb615b21a7d23306b63ec218cc85b108e0abc4224253874e0d3a02dc9cd067e016c18c87c0848f))) (q (q (ReplayFast.packedGroup 6 0x1b840cc8861060b2124081884b08d60c12195c2d510a1073e3318d32839307240e781af05aa214441f884301960374424832b01f61cb441183058e02217216ac2d500ca007c0098019003a1b843728861218a217419b864f020619c43bb8305108d09ae21e908e8207040c13542d5908a10f416a8e4b0c1d0b56370806484230c4c1f741038a5e14d4520885280cb040c1ff83fd05aa0194108884510be216c426832f0dd22174340881f1046200c70e8a571096384433483d10c390c0610b830084b3091c443421185aa0e2410882d5067609644d983ee8423040c16a821106760c6403282590d460a5c422885f108e07ec10e86f710b91a8e21c8df284230b5419d8259076608441f74319887237ec304421180ca0b54081884510be1634373885d1c5e183437b85e303f6413a0eac5fb048e0dbc46140658206211442f82d50206084419d8259088210e4009801906320ecc50283891bf6182472a885704da02d4329884b06de1a24420887f0196337c51781d510a2210c032883f0a46142c19a8bf90d462ddc11d89d710610b5642e884912320b5408183191092217c1b6830584da212a16ac2590ef60c140fd885f10b6217442482d5107e38341b18c7918da0db451783b11095383642e891910910b56081884510be2dbc40b881f10060cdc424884f0bb2246442c884905aa217c1b18c7906da212c70685f30c3938361fd863b06c209b442189d9108d0c16081884510be21744248701102e20d418286f69b7b087c7b04d098ca20bb263cc85f10920ddc4204c75921622d41b988d28ef7040c00f8013043610e430482590ef60f4468448b1913a17ec44d477b820618b6422884903fe215a1e8ce5510bd09ae29c88428423211442d82b31099040e42f826b0422040a1d7c3af0bf623fc17488b0875f22d417489088423084472a410384d617cc42f83ff07f6040c31a85cd1ca9040e1d78e5105860ecc13585f307fe0fec009801907a217342ef862d00ce040c78643d190be395413543af87a2217c13585f31c5a0eba1e8c26d1ca1091e00f80130032007412385fb11050c061ff83fb1b7909ae21c83010c120f441358657867a37ea135ce5104da217c32b826b075d0f461418300877f0ffc1fe82dd24890c061df836304d60c0442f8e5104da2134425868907a21dec4188e2d0d490efe1df80b504d6217c728833d04da31d21dfce0d16be0efa63ace2918f10efe00c8e51044e0964180826904d636ac00986e9077e10c491643af875e2132135ce5104b20c041a082c30766217c21c8013003231d430485df10ba019c13588491c760d8c1c0875f0d12212a71dc3b3003238ec1f74c7586820b0c1d980191cae31d45ec83ee9caf0a5c1b183890702212442586890ebe2172180c211060136ae33b86e8860307ec42f88571c96194c42c8dab10ba3e643cf830110321a0272ac8570bf6216a346c68d23961c02728c43d0c26392e2ee884e9a6b007c69a42ed865a0bb2520c3fd01da12f2504c3ff07fa19ec32384c10cd922de19c867e8caf195c32588b68383007c0098019003a213486281c1107d1e166e1829687a31a241cf836906990ebe42e884b066619fc1cf836914810b2619983d10f0a206c33f864b0c9a240212cc3af05560ffc1fd885f04b22174325867d103e208c4018e1d1c9639442f985cd0cd20b2415e8849109a211c194837314113946155885f10ba192c33e881f1006187442d4e4b90b6215c2fd861c860b0c147178e6510c10ebe42f884510ba2dbc40b8835075e392c37488611c9e0afc4234e4b908a216c42e8b6f1046387440c876507fe0ff4371884d05a2295c306884b0bd2178c70884d1099619a441f885120a621221d7c85f108a216c42e8b6f0c960aac00f80130032007486286f10dce0f8c1f4884f1c5e279c0fd8e4b0bb2215c0ff884905fa19ac428850b075d392e37882bf1c8310f43094e2f843a087c423860d10b138b61ff83fb0c92194c32585cd11fd38ae47188bd115a0db448c4e2986e60da44544a57865e0e7c1b48a569c2b0e7c1b483ca9c1b162423b4e0398821a846284c15983a1a8460a43d784020f5a34dc3b70d35197632e82ea924f0b1c493430786ea0c1a4f5c42713d527c619c90e088b7116c4f8425386de094a6fec45d20890e0e015914682670e0c0994df184ce46721ebc09b07ad05de12f91ce820f05dc0834def88de02b26f4c18f012521fe43f81d503b6210243fc01f0026006400e887f03a2431234dc441063a0ec434d4de7850236d24cac2ad132936f633485cc9177007c0098661117535e61d9920e9aeb10e400982cd010535ae01d8b349a73226c1a088d29a6b0ec41384d338cee1a447564d118a1621fa67ec89b03fe22d2663c0750e1e1da2659c55d1cbd32560a48c8c99270c242e84b97808a11e245dc665043522ae21880ac90ef22ec43b8b9706d63f4c4554c858e363a2c38e4c7991560db445d4c758872004c1c78082939b15944e64c7390920d944254c719f861e92636c84d10be0dcc424488f8476090c4b58405080e011430c9049223e1c8482387a50f5219cc3ef829d1b761e5c38491830fde223c09747dd8fba1d3c1224c6b9bfa01ca210c65904761e5c2104bfd917a0d94456434782020d1a5ecc11b086241da5e3cf4b00e92e5e43b88bb06de235210ac0031b76) (ReplayFast.packedGroup 6 0x136c0eb810311260abc10e856d009e02ac0e0c2cd00c906ee041843d087211c43d9810309b506661b18a05154222b2081c065059e017c0eb80aa81c71b9c041c08311c6040c473815706660ce419688cb10ce22b437284cd00b6239446b80e501c623641c3888a82af238c473806502ae232c16781db0dca0d04472864b0cfe205c41a8e4f11420ecc1f78a05070238aa0abc8e311c2239c1e186e90d02205c41187751c3a055c0cc88bd087a09b430a419986ca28c44564157874a0f2c15888a104da24e445e41038106238c36f86e311ca232c32583330cfe20643b2815702060cf41a288ad10ce0dcc4ee415785960192081c08300ca040c02f88e311c21b8c46583330dbe239432583ff07fa19fc4118e1d02ae06642e085bd04d2384411388bd11420ac470a419991c61b7c47286e31196192c199867f10321d940ab830120a222b20abc8e30c960ccc33f881f1006055c470410391c6238404186e311960ccc36f88e50c96040c46b867f103e200c0ab88e30dbe239432586e311960ccc33f88190f420ffc1fe86671c2222f434483690d4a17cc1808e2a8207219c46588e511c6238424390e5103e2064401876520a622b4081815791ba17ec47085e10c1a2284158861c8207004c00e8213136a413a041c8e30bd6224c04188cb0dca1b8c47288e70c962dbc3428817103220d43d08e4f114216241d98065058e23940ed801f0026006400e81030d4a17cc054807d02ae0184333905511ad055e1fd827d0b35040e03281db002600641b18a9f00d602aa041c893066e23841ff83fd05660b8c04188e50cc21b7c47383a50d02208c70e83cb23fa268c32386af02060c04456410386c619841b288bd0c0e29b2061c01f0026006400e84cd10ce06ec0da80611116032c0988bfc81070f0c19b88e107fe0ff434e8b6f1b561ba440c88230eca387452b88bd0d2e38441df8667115a235c1b9865c80cb020c032843d0dbe4714061885c818b0b7433286468187216c42c86790186031415f808300ca1b7c1ff83fd10c2212442283a50e023e2c40f8c730ea60b7c34a826d0c8e211c330862d0ef1031606180c50cf2020c03286df07fe0ff421e861505c61ac415f826d057a31cc09440c5857e020c03286df05aa2184424839f0d19030e04180650dbe0afc33c866507fe0ff416e86470d2a072434180c3102e20d436588608187095415f40838332213404180650d76020c03281030a3e21441ff83fd0d6e1abc0618849065203141b2884b05be04c470886471086218433d88530f6e2172062c06501061abc35b86bf0189040e0418065088210e442085250cc61afc35786bb018621241b880c5860a02d4171847710b6186400340c380ca020c35786b707fe0ff416e86470186128413740c3888210e40618dc88107031400f801d00260064862819900ca11dc30581c10332213442d815700ca004c21c808307320b541b28103000d0316062801f003a004c00c90c503320aac03281570383212416e81bf8cca07020abc199109a217419980650e02208c70e8db10f12210c4258131108206fc1b882fe818b066442681990c1611dc0ab806507320314094800710b6040e30c80b50076268a062c157018a06bc08182d500ca0e64425869502620ee442188570746188c42e42d59096216c13682b1108d0b4e13688c682070664305806506ca0b5408189a305ba2122081c06502ae0e64363869110b601940ab8399052e07ec1b280c5035e007c0098019003a4314430810310920ea40618a31106e20f441f88450ea238741988ab283930e941cf88c8818b21740e4819900ca031416981c19a661bba062c1570332070406280c310aa213403283330372214442489af1086193c40c81310eca212c1b282ea8393072416ac0650cca21220e4c85d00ca1ad435c864905da07ec14b4157802600740ab8fd10332055c0e081e705a60194220843d1a66215442088610392040c7408aca83930ffc1fe86b10392191a169c47715890afe0cc884c82af055c0cc801f0026006400e884d108243140df82bf08ee0b4c56242bf803e00740098019218a0afc0cc884d108206fc032844107fe0ff421e86b11a663a04430810302222b2a15fc6b900c9055e0cc80650882007c0098019003a0afc090912b1f76213442090c5037e0b54424832906e20c14324866302ae2142182c01f003a004c00c90c500ca11041ff83fd087a34cc32388611d02040c40942d5803e00740098019218a019422083ff07fa10f4064866510a234cc323850d10c23a040818b74857f044460588408423004c00e834283330b54032801f0026006400e8851042206bc0cc80c90dc220fc430885d0dca431408184b510a61304427419983320844009801d1c69084603282d510a2198c0cc8841057e10e4009808307220ffc1fe81c9060a191c1858210860b0c4418e83ee857f10e4009819901060b5403283ff07fa10f415583ed07c60b8c42888410cc6072484786468393110400e86950d5e04ec605419983320194372885483330b540cc80c510a1066619582d503320afc428883f0206217442380cb067219c43288848833301941c981c903320f4419583ff07fa26cc1f78a0506220c2c4d182971176191c34a830487a30e4c1a08a1f0e4e34d2195c0650dc221820ccc065072610e485c832b0196)) (q (ReplayFast.packedGroup 6 0x494378806105aa06f4268855d087204c430480650026007412c80d1201204fc03e87991e3e318a12cd18d08c901460e481250dd204c42f1860d0b9e018437884c509a210e430483f111aa227448782b310da23d4453832f0cde393432680df0742087440b89e71c4e1dac2d5805116ba3ed43ce841a848f0ab445242118262072412c41db8d2e0d820ebc58d074504c609881bd839204941488060826307240928dab0dd204c40de41d5913636f448141bd8392018409286f109a2050e009801d01a904ee02287d4824b0184032812503a20b3403e813780ca10e421e880b115504960eb8061099e004c00e8125019e08441c48dfa824b11040ed81c9087214a40eb8061099e130416786e70c12049409b83e507c60e8a09bc3b700ca02d40a1887d110a218c32588b710421bfc09b8db510ea0b341b68873140a06bc4f84137876e019422083ff07fa007409d81371c22072c335826d143e0ca20a1c0b500ca11041ff83fd003a0ddc0a1813b026e38440e5866b115e143c43281bd19f1050e05a836f00ca110421e8db5028622fc46081cb0a1e154c44485371b4104960eb81db00c2133c26081c9059e1b9c0328441003a12ac123838b035e072c1f281371b6a07542fd88f911e6231c44880df0d120dbc29b812483ab091c47b88fd11fe230c0ea83a68717019416683a300c10c2e03281d100260b341c7807d143e278a167c1c9121e01840eb81c9099e21b419c8681094207240eb8061099e21b426088f503b623ec41086ff059e22e40658887037a27c2167c1c900c2075c26088f5099e21b406f833903b61b9c1db8677121623ec24380650ca20e2c443912103a20b3c44e82cd071e01f4253830b1a122e44756823f0da630ec9108806859f01940e481db11f6075c03084cf10da130447a80df0716221c0e882cf07450e2e19c81bd0a8107fe0ff8d08860b1b4c71f41d7838211ac1db81d700ca004c00e83050715075e0e0846b076e01940eb8a9f00260074502838f01ad12ae43585fb10d10e8e0328439087a202c1d1447788ee23bc443850d11f511de2558d1110f511ae23b81db80ca018423781db08d50e2e009801d01aa0e2c76144b5861e3b5a23bc1c90dcd0e2e009801d07150c160e880d08393072416ac42b00c1072616a81c90dde0c1403281d100c211ae0e083a287a32e8c5fc8ef117690f2e6cb856519e10c1616a81c900ca1bbc166830500c201941d1c43101550c2e18582e305560fba1c9c31709790c1600e8061060a132400984c101a10c1616a81c907260c141c383a28773223c85543a385aa072421e80650032007437781d7160e0fac1ed839101e237fc4e78636860b0a1418243939e0201921c3c013003a46b2182c2d503920d141824373a11e268a1a2c3ed0ddd0b5600e82d506e6018216ac34500ca074c03e838706220b54062438780ca0d1403e839703a6199417e827301510dce268801306e3132c068434580c21344009801d09960352182c061060a0192194c87311062214437888110e21c047128778860b10c405342ed87fe0fec8e641c980ca007c19481c900fa0bb405382c104e236d40ac80a483930ca433b8691018a0c1433181c88627019418980aa86870d0c439836711510d0e1b8836510e90cde1fe84d703c203b42a484bc860b1b7c18286770d22031403084410872004c00e86c70a4a0cae26780ce865319dc03083ff07fa1ac417182ab00ca10c429e431384ee0292182c2790cee0184032830500c6268c11b85f306160c5401d8b4b149a09a41498fb715110c1633b86070bc618348e089a285ff33f447e42ed88620182175c441087a1b4c2a842b392162354159889c85ab019400f869501520b0413842bf9e16001a15ec6e90dce0d046e0426f86261a6a12ac2af0566227a129c58d0155084e2ed860e8393004c00e80d683773c342f540c587fe0ff406241998c960ccc56a867e82631b441df40e58cc234ca071c88b14822362030c0e301061bbc03080e301061bc2030c0e501c6232c04188db11c2238c199860b087a10e423883ff003e004c1fe8019003a34cc4d186b10cc2199446e88ad0e02208c70e8199117a09b445082b115ba36c41b8888b026201820ccc701104638741b28789016a001c82582e881cb038c46588e111c60ffc1fd82dd05be18d417188ad117a0ac41b288a10c1a0ba40fd89fd0bc1038e07186e10382038c03288e30722039416e830b062622b454f83ef065a219c0d781cb111603742a041038ba2189482d40e581c6239c04188db087a10e423881c100ca0ffc00983fd003203940cc91fd0d622b3c081806b07d602aa0ccc34107fe0ff421e8103211e1ac2081c3b311c6019456783ef10ce072c19c86811116205c29c883520f5039621e861481c707040dd80e3010619dc1ff83fd01ca228430686d50da2203c25e83170c8e199c2f040e58376239407188e30c960edc03280e5153e219c45b88170eea066408183ee83330194220801f0026006400e81cb03a2222c030813704a636d445e410387fa0c3c36a84bc81cb038c47183b707ca03940cc886681cb06ec47280e311c6238421e8083087211c41db88db088203cc26180e50206235c291805b1126142c45682af043a352c4ff81ff0ada00fc4bf41bb91ca038c47188e1087a020c21c847100ca06ec46f860d1142) (ReplayFast.packedGroup 6 0x4c00e832b01ad006600c85f3012e242418088b501860bb448c890b116a01941b18c7506ee0b346d388828187173c2f98019012e242418080cb1136087c45a8701103e1d4c40b88350fca0cb42d081fb0b8a0ba40ea82490556013c072869d0c061fec3b180f111a6030c1b282d281e30f0c37082b902062432072c8b5010601941ff83fd121631d41b68377118e220c70881d100fa37bc37340cb8bbe020a04bc0190106177c00c85cf087a025c3078439087a06f40724097812e173c03282c11c81025e00c85f30b9e020c1ff83fb087a025c2e68667134a183c36a80cb0862094c03240cb934a020c0288065088210e41fd85230862032c6a18d411a8a11dc2af8e5f00fa30d2065c4410872148c02883fb0c322f8468b8d83047e227444b850b1129025e00c8083087a2694030908f090100662e780ff019604942f185f30106019403182cb00323cdc14b80f108de025c50f86f081e30194165808300c610f430982c302ad00660328083003210f400e820d036a0184847860f1c661b4412e8ead141219b414884cf143e072c07841b580ca0b2c2f980830026007423786e70de20edc1858a9f019d0496028890911fa19342c981250b661e7c91d41258b9e178c03280cb01fe17cc0fd81b505560a5c03e88831216020c028844108720fec11b80631e6e0af409286f111f214a41e1850f1ac22f8c3ae82ba824b242c484808309a21b8c09288d305220c1c47641b58196242c07f85f30b9e020c0288065088210e41fd81b50bc604a411b8da90d42220c6a183750a52234c69c80631e6e37020e9c05107f60e1c6a141c98862020a0dac5cf03920192065c0cb01fe173c02883fb087a06d4589860f0daa1b7c6998813134a23e435b80070abe35820dac0cb01fe17cc041805100ca242447e85930c9a19f440b881f0fca1f4c3ef8e450b66226c11181fb00c628c44528da9058609b40da41c98596178a065c0830b9e07242f189a500ca018c135843d0c1e184c71986df039e1b8411382c503a6032c080833700fa029a0e9cab900c9072621c843d037906d61a1887681ff10e41ff83fd087a03fc0da826b0d6206f64058060836b0d8c4848397123222d207fc5cf01fe07ec04183ff07fa06d40de83810de21ba470884cb0cd906f60da80650bc60b2c0418063003e06f41618270837b020c03286f1073611bc03e81d3015906d603285e30596020c03183890de211bc0abcf9b015503fe1b185cf0106019400f81570bc60b2c03180ff067a0e14134822704e1055e1b185cf0bc6083407fc3af121e0ba445c40e38b0242f2065c05108720fec1fe8ce31992186467489a30c1206f471f40c58dc61852061c255048e234a041c0c308720ff421e88d711c209ac06288e30c9e020c23880611d5a134c065880f1a661a5429788e70eee22f2065c0c504d623840e48061036a3ab2062c8e30c9219f440c8e31103e1f4c470864904d6030c46b805100260074247862908fa236406288e501fe236c26380d50cd223742fd85ae818b238c31786490c6a014403283ff00260ff400e866113461ac406288dd01ae22b42d981ff03f636a444940c3894e23840e4806104d63ab406184cd11c6219c071833907fe0ff434886e31c22239446588bd0c960e7c1b4867f079a206443c87650196437445640e38186133443388e30672163413588e103920184756868300ca004c00c88e702ae01ac44990e3102e20d482d88a10d9602ac1d282c71195030e13588e103920184756805107f6236c0eb81cf0d2a239c45e80c303b6361429a853901c5076e29782eb0752130c41b88e310ce206c10940c384d623840e480611d5a075c34a88bd039e239c4d188db018615942af83a9106e206c0ed82eb0986238c433821386721a020edc05107f6339c6c68619068a35120ebc8db04d623840e480611d5a030c028806507f62394287887903ae076c2b2855f19ce08460e88f9a83b709ac47081c900c23ab40eb83fb0186236c472850f10f2032c02880651b0a158467181d102b205bc46586ed1b6a38a400341d78da61b9a0e4c439087a446a061c1c904d601441fd863f03ae12fc2bb858d0b02162426688e311b236246728d8310ce030c472864b172200fc6bb40c380a20ffc1fd83fd0dca1ac446580c31ac1075e31f81c9087a06d40e785b8839309ac02883fb16623ab40e48d7d0b021abc0da41c984d601441fd8b311d5a121c0328441087210f40e4847111b635ec2b2855f19c235fc3698f02839301441fd85770b1a16246bf8ce11af6265c02883fb02a235740a2835b193106f621e86d1042506d636886e68333086c17f8d14824b12ac436406180a20fec59a89bb05c5014603081c9024a1bc402885dd00ca10f48f481d68263157c77240518262072409280610de21ba42f184d10c1a0144466890111fe21a444c88a307420ab43258199043a0b24713836306ea0da40da81bd0422230c0ed888c80a3072409286e90262178c30680510ca60acc45885ab0bf6234c452899512110ace09885e30b9e072409286f10aba06f415982d50653011416742d580c2072416a8439026218242188bf4859f1194648841a856701840e48439026218242188bee837b072409281310bc6173c03086f109a2157416a84390c120194009801d037a0acc6c98e5f01a201f462e42b38392))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1f020e5c1cb039e186467482590abe083669e8cfa839f42ac13e81ce83a746ac55241cf9976223c66241cb99f233946678137a09609f466040f1a486072c092812d08c203c40e78c13156a397c3e0845f0daa2c6409b41cf9f5e37540e98c1681e304942f981cb039e0494096820d221e11942ae8213157632ec67383f708be03c40a1917a842704b410d870d0425086e092803f025a1e5c80485cf04361c1c02b91890b4217047e58c1084371c3c109c07514c2304460f83f70205083601f87a70f4a1ea438787970e12402402b85cf046e01d44958c10839f00fc6728c1d199e01d47e58faf039d075e03a8fcb039f1c3472d84212135072e5918125039e115c01f81d7041a33240e587a70f4a1ea43c687970e12101c80490671bb2015c3ef80df0482382a0e5c013156a04b488781cb19a108360e781d703f6013c6ea87070e0a1c243c687970f52402488784650b9e08342d084071d72339a106c29503fe339c2f189a122d507fe20390ff0809076e22f81431cd5075e6728ccf03ab37540e9c7070e0a1c243c687a9080e101487f8464839f004c22b812d05262ac46608cbb04b2157c66181cb88be050c22141c9843e3e620dfcd5f221d06660a98f1a824b04940df8f3b19c104960928199038333b460c80750e1e1e9c8878a0f19dd06fe0928c1902460662092c12501ee3382092c1bf19e206641558125197a2afc55e85ab1bc21e2c6dd80390bfa1f6c04380890472090435341bf851e06620dec619211a45ac67741b580261144412844309ee13d47888f41095210520ccc125197a332c11f819919e218648564199824a32f4665823f050a30640abc0391cb5050e27d86d5026f46540784125824a1e0c670827d02463062092c27d183204946658b2719e104963c18ce104fa30647e585a11f3a09f460c80750e1e1e9c1fb8ac1025a33b48878cef02072c64078cec90d5a3e82072c4dd00c2136a065c45f1ef1030e16c82db0de5025e1cb90d8812b0e5c6fd4083875603741e940658d762aa44174063831e05247ab40618cce3ba2028c6a10b1d007e009822d0466008200ec2991fa900661ab815d213e09c2009c0830872004c00f80190bb2182200cc01f003a1bc400c8905003a233c1998051003e241c3258083098a23c433f88191c62123426588ea803b007400fc0130be603c200ec01308720074304801f002617cc00c808307fe0ff42de85d91c22241448388b3118a1a241b6875e803b020c00e84d10dcd0076009801d003f0cec065401d8106050c26586e68027269400c805100ca0fec00e81c9002636045f390090f321c3c03a809718a9004e1fd80830392018c00e801900a2007c0098061012a186448180c30bba17640488102812b0b8c038801900a20fec04a80e501222f242ae805100ca0fec16082cd0dde1bc469986b717c6157c3f88be4812b09ac028806507f610f469f807505820b3438787f11d321e9c6bf8ead221e397c6be855d130501861fd81c900c6007400c805100ca018462680c30c32025469f40c3810601441fd801f0026240c2ee85d90331018600c80c300c1040e10d82ff1775018603181c900ca10f423284670c320184081807d024a055c2dc855d00a2110421c83fb0dc21b5429481371a89055e2ae805107f61bc4377916b039e35144e581378abe350a092c065012b025418941038aba09ac028806507f610f461a82c1059a1fc474c86f118a63ab42af86b718a1018e00c805107f6040c62781c900c5040e00e8065012f01f404b406380a20fec0818be0803b018c02883fb1af600640418065002600740e48be10206313c03e90090f3a1c2c09b812509a20dc209bc06500fa01441fd8d7b007e35d46a08f7f04fa345a081c05107f635ec048c0750e1a1e5c80440638032020c028806507f6018c04882cd024a157421880e519663132072c05107f611943d287972012397c5c24091810610c403180a700c9018e0318019010601441fd80e5012234fc30c89030bba226c2188bdf047e09f468a409180a201941fd82cd012202540928bdf19c215dc01c8d771afd039600c80650392039408182cd024a1574194412585ba06fc378410387f601440328bc920121e6c3d480ab03a603fe69e910f1a89039600c861908ce030e3d287970a59018e1fd80511b020b7400c808300ca004c00e843117ce402401f87990f3a1c3c385807518aa01f402a80f304fa34740318665071a34cc1b886ee80c70fec0288d81010610c45f3803f00ca004c00e8f7f1a8e01d402a82cd18aa03cc148862a8033020c032843d0b9e006406183010bc6018c165833d041a09a411386128187030c00c80e506320cec21c860901fe0efc36886e881cb00640618083002600741c483950de2134407280d081ff0c446d580cb87120c62061c01905ba199469985cf087a183a00cc065012e006403e80ca8033030c00c80f1887a0dcc028843907f610f44058d6a8187019404b807d019610e43048083002600742de80c301aa134437881c1071e09bc51740c381860396265808281970064041805107f6315485f85cf00320fec0288097027e032c2f18d81168e2d1404183ff0026007401f80790e221c2402a80f301aa199c24085cc81970fec0288d810106019411b806317ce00fc62240c380ca01f404186f10382074409b40978106) (ReplayFast.packedGroup 6 0x19614b8065052e298409686c284370144048821a84df05f47e3421b843609bc60b8ce500ea397c2af870d1f86117c673426fa3d611840548025025a2984218811504a242c42118f5b0092099c0be859512f648a210dcbab23d62df209bc5cf0c2d01460288ded026d08363a58ed0826f0b3409b41f7a21e339c76484311fd904de09b8051133207da09bc281050a04dc16a8cca826f0a140fb802300a204b42308137156a333c6648cd3043632dc12f82e901260b6423287c109fe3a4c21881a3049504de14281f7026e0a441068093058a33a430c826f211a339c22f84ff0daa45ac7498615078605fc14c90c2858b0b2430c82ca841b0a440a5820d05890b3674f81f780a202445d68bb103ee09dc6fa813f050a2ed4166828117510b365d386a10c320b3412e87a70866396477e41f7975607dc1428bb483ef07dc13e8ba485a712a42e1841480a309dc02842cd947204b48878e23176507de6f082db200a2eca028c1f700a2118405582cd1dc23322166c1f719960a14669821b0599086630d880d0d5e38dc29241f780a211840558ee103ee0b4c0fb8ce1050a412c67841f78026014422a84610156008c096828504322aec674861920820bac0b484f91eaa02f450d8013004605a427c8f55017a450c700835d002a3c340fb42eb99ce01140498ed11b761e9421884690aba42f210cc27d0026014423080ab050a115482082eb209633ec8028405080e121c2d0914119f62b4c0228455025a024c0c78ed11dca1c742ae807d0f36149c292852d0d6e086478885cf0b3d0bae0228cc51986186423387a51b763b444d4809285d3075c66882cd05b7264c6f0405185020142109c3030536386c722405188c202ac74f805108c20a146698ccb19920b64109846485b31e9c3c68de1059b09f465b405180a2118405582851d3e04dc16682d599c233c482582d384fa32f2166c2cd0c3233a4164c2c91326401467d42cd85960a42137c6a10f4e1e9474b8e591b763bf43dc843302fe09bc2af90a119cd09be1378512859709f423387a51b761ee43cb907101c214b43398dc505360eac3d3878d1cb23a5c09082cb0d423bf430184330bda17bc72287e70fda38c439e81950abe12c428986590f9a123c6f08aaa859733a413790648523335405a904b05210b26202826f890e04541c1405188c202ac74f809300a2332c66781d71a7a3342028c285026e09bc6708cf10126335c350861904fa32f42d580510c06157c3fd8cef0ec62452137c09304de2bb4162cce90c32335467486a109ce0972161c17f05321b54596426f812608360eb827d04de412c106426f89ce33141378cb8852309f465c426f82961864350825d88ce1e9c3d28e971cb2146428b90ff0c0504de672813719f1075e0c78130839f1ccc76640f189c2157c28b4091839e075c0788125007e0974137809104de0a4479d8c1c85230b048878d3d183d0a2660b82891bc109be13784df00ea397c3868dbb0f2e08b43dc90670daa14dc673426f982e0a446f0845f04dd0a4660b8de10f161e5c14842bd807e13cc3bf8571057a39aa160c03f07ea1e9406187a504921e5c3399008857b05fc25780871c8e419a159c67923e509ae06e8808839f09ac12e80f1024a073c610812319d201d472f8f090e1a157407987970527419c212849d1f4d0a468fc90088513264c137d005183d09ae0eb80f1024a073c5688acd19f209248878a0f19f5097613b80f084a714dc8334249807e0fd43d387a50f5236ec3cb87091b8a1ee4804906700ae088c1d580e104821c943b9873b0fde17442cc843520ea139c0ca41d781e209cc0eb80f1055604945558aaf198e30420ebc0f703ad08b601f8dbb0f2e02248c79008843b1e946dd808904461ea4384805700aa36bc19a8dea83b31c8411190ab1b4a0cd43ee41d783ae076465d41d783ae076613980f083af075c07881231821075e078828903ae073c092803f198a32ec0ec8ab108aa0fd40968a130b02330c8028407080a17d42438e771422024a0ebc12501e209cc6608cbb231a443c69e8cc2839f09e4078c125007e075c0e78249182603c410e825281e3073c1248c1301e2049465b91eb202a33220e7c1d7024a00fc0e78619049230841168e5a84ab13cc814424981e2013c23081ff815637b20e7c125220a049489b80f103ae073c0ff9015182107fe09280f103ae3f8c0e7c24903fe073a124d13718420ee460b41d783ae0494078824920263322124c01312fa33447ce85a1200a101a0ecc7212156462c55241d781e2404c0eb81251baa1c1c3c68faf01e20a1460b8aa9080d075e07881d7196e07642e48cc883b307640328c1283b30a4c65b41d7824a03c40ec90130be6075c123c5c11f39075e01f8cbb03ae30420ecc0f116461aec1498cbb03b216844b5840683972a9483286591f3103c6092803f01e2072c12382491826334c37c82539992024672d8da3012109267d7823f13a642aa123c03f048e304c65b91eb08923322123c2470c3241243d387a50f521c3c3cb870900ea419c60887830e4200fc60b90ab00aa074e12180df03a5091e01f8c210467396c89b822d80ea0abc40841cb824a03c407b81cb03fe332410eccd304373784802899319a107fe6ea823f0e0e1c1438490ab0f1a1ea430c846503fe33a20e5c4610396332412c82139a7a)) (q (ReplayFast.packedGroup 6 0x3764202840701ea06dc2d682f58f720bd4553432d865a15946b387a70f4a1e346dd8797068a01146bb8ef113363714020852d20e205fc0c382230ce60c0c1b2cbc3204e2e4a181c3f51c3e10140618fef06050d166b387a50f2e36ec3d3878d06e2169420280451aee3714020852d20e20d0e36682230f7a1fac2e8433f81e60cfa196c2b9008a35dc0b5832d1b4241246ab432d88ca0b6c4c98bf91ab210142038dd521fe1c1215ccbc11a0a34bc147c619077105ae3d383450f1a37845fc405180a20d940b5828f001a08841968a5b04420a3c1968565025a10c415c8c5309c2062490a813b0e361c7c2578e970fa2150c1a1848722c90d0e36484e12002144c0a8869d248e310215cc43104420a3c53e826522b6012415082b88673184c2e7841d095e0ce207ec00f01f90ce62188bdd05710cb66b382650862483419c416b80a20d94147800d06e60cb401f8d670f4a1ea43cb87092012173c02b823702d635dc1a14373801a0d946b387a500a20a3c2b28259008a35dc7e1845f17190dc652a8d6686cb0144006828f05d10ce63d387a50f1a1e5c2038f3108350b3622f82cd06710d866dd87971b8a01042969071044640e21a2c7a70f4a1ea43c687970e12101420390671bb216b48ff43439f86117c629433f890e0e0a197c71f0e86428a028c051001a04b4230832f044210c41428a7d18a2159419f80a914b61af4764914f18a63f840c484e10e3e1f442a186c90dd20f7c1ea8f491e5e3c7219fc00d065e08841428c510aca30d40968461188205440548b0d18a6088453e843104a242c4024826712f60ae219ec7d506673fac19990008673117c8478ddb05890cce257914a865f0a1419b832f24862e141998c26866f31445c58c2d187610942df8dd50e0a1e5c34f90088667359c6af8dd4865f490c61a432da4862e12028c00d00a2118414282e91ace1e9c3c68407015210c42d0856504a200dc2f085cf059d0ba602282139aee34f463241db9ace1e9c3d2878d1b761e5c2038405008a35dc4cd8dc50a5a43a483841c9808a35dc69e8d2c80a30034142812d00a215940de8259170106f66b387a70f1a10140de840680a32e2c54880510e0a1c243cb87a920ce43d423284af18ca15740ed41c187063b9c19f90d8837b359c3d287971b7601146bb899b1b8a14b41099070812300fc80481c900ad014661d8c2d1baa2e2a006c00d01222eb40e082e9001a014460c81230379070600681bd00a2070215cc45f1632185436d86dd04df38fc0dd41bd801a118402880a901222eb40de8fcd057106f600681bd01222eb47708ce100a230646658ac1025a186413742b9801a32f40288c19037a02445d68ee119c201d4388878f0e2a1fe4835855d057233c42d58b1d0c06121c34e8527238e1bc215cc051001a30640de8091175a3b846708ac1025a0b42137c2d119e106f60068ced00a2306466580750e2a1c3c3b087a704de33c430c81bd211a0f0c6779035057109be0068051183201d43868dbb08c202a40488bad025a42c412f843115820094858811504a2099c7ad84ad006e3cbc044829904e20a0c1ae826e85d33b8467042d98862453c7a48ec90286474417481ba85a33e742d0851b21761b3a023c45f122d0036006804705a20ca416c432b8d4211d2194c42904ca04547078015006e39d4189813f1ec50c6623a91010bee4232189c4291efa129408a84371bca0bb67b584d885a3011c2128db30122003413c8bb505420b64168827517510b465d881530d4211d43f88bb2854b0a944d382d085b30144023809116fa00347708c1d008a0884610842904ca104c7be84a5022a456c13a85a1086e005460a8de51cea27ac26c85cf027e157425785cb0f321072006c00d01222e9c023846100a201960548306801b0194028804701220bb423080a9001a11840548f950626171c01a842505b210dc2084313801a2ed2180c17f05322cb2176c0471e760c04032846100a202a40238091060e0bb2185cebd0f710c1e014842516ae12942098115245e42c421b84ad0092012c2ed80d5211e38cc1e742ed8be60bb44e2430188c201440548047012204b49218b5708262ed45698437245e42c40248f0d0bb638ca17fc54d0ddd0b663c18a390be604b44e282ed089a3ac42e185b705b10bb65d8855f17660bae764916b07220a5a105c11505ed004e009820a817b004c05e42e98026181216cc0131f21043e009810e8457004c11540ef802603ba16ac0131cd90b3600986928597004c820420980260822164c0130f010b1600984428043004c01041f7938a03262ae89ea80cb011c028809108c22df403280a9058a003621485c704be07dc1bc908501920032162c4290be600a4530812d245e005c024821b86a616520fbc4291b8501960288c2100a202445be8221008f0244032821b03ee011a144c25f015242c20fbc28904e6137c02285f300ea397c386870f1b761e5c3d382650f7210640fb817f0a6e33943bf8ce6851347ac5938cc8808f011c5d5421b80a201940488b7d043609cc1448c10843711842f980a913a610c44af4065843601948f58ce880cb0a0c032421b80ca01441418c2080cb019410d827f19d1086e8f5806500a209fc610406580ca086c13c8ce88523004c4be421b80a20194091827918410196028821b052e04b40328abb0d85) (ReplayFast.packedGroup 6 0x3462109cfdf221d076635091ef1df9061e0b6808f021a0a042188422830b157488840c7807e119c8238aa520ca07643d290ff1dc9024639090ab047e0242040c081001a084c028827d1ace09cc23080a90f4a36ec02092150f2e097c2b29071086201b44ae893b099a2584063895a8103014413e800d042607ec3c1804508c202042f9800908b206145bd8d7705922e320c2c0450aca359c6b98d770f4e1e940c281870f1a36ec3cb8dc520ce40241118675060630141648c52810301140408ef11aee2dec5c683050591020602285651ace35dc3d2905f01010cbe22c82c88427014413e804504260032182c43718e2359a0edc4310495072e27f8fbc8363122c8bc40f598d208845c640818102314a048d0ab043e072a040c4650f521c243d287970f4e1e340408405080e122c04840658d921842028c00d00a2076c07a800d00a2076c03281b11e76314c52d8d7685eb16042cd8633093e27a20d8c00d00a2076c03282bd13aa13cc22f856f1d0217cc0968b8508623a4c735916b1d9212ec1da81b08547113418240e38862038a0d8cf0d1fd903d603282e9065d0196096806501ea158c0d8904b070106de1f484bb054506c65348c2f0daa3b2412a845f0d6e1abc25c91950c8d03d623287a70f4a1e343cb8de1008a35dc7729071185e05fc25784f308be15bc2a940658a0a04b41d181b10aba158c1d384f308be3a0448f9017080e101438285a10b5a03d4032843122d61dfc12a83b5097606ea032c065171d03d62b18d37036e03d417a43a7851631a20d8c12d03620e8e1458c3086e33cec613432f9e7631520edc0511d3a05e46f6802b08c23ff425081da860b13cc16242e9825a0a2e35d858112ca3e7437385b50a361b4471b8c0283b710c408a91690936474a0d8c0451aee3b9423282cf030a1e9c3d2878d1b761e5c2028407065e37120b5c4651c3e1e9c3d280f30f1a1e5c2029067090e4692040c03f08ca0b3c3d387a50f1a1e5c2028407083219642d840658ade1aec66c89650dce124c1828f9c80a300341748051010201941d183a7141e00341b88275075206c414581db001a0dc413a83a903620a2c132856510261a840a88a210b42172c3cc816a85172e34145839a875331041458c52874f0034028808100ca0ba41d181b106e201141d3800d008a0dc41d48461015206c41d78307077f2e045c686191ad90ebe006804506e20ea423080a9036213fc1838565170217fc83f8b830f4a0d5c6dd813c8753118422c8c35059218646b68c52874f1184054800d001230141838b7a87470e8c61182a104ea309414587f1185d0e8e022800917fe159430c85ff20fe35b461287a5185e0d5c6dd84ff02790e6e13a8b8285d30034028808105d1076e90a871d0f3605aa032c0510102003463381db18aa019461f800d1862319c0d88b8f08522a64022812d04ea02d40a8839b18d20cce199813a87370a84412842901961b6c1a1cf8f08be184c30a85d50dba3d2426c854509b90c4e08a80b902c639d20dec413163243c41af8f4080cb00346338c31036201945c7413d8f7237140bf8299186604f20b5c265241a0c4a032c461055601920b3c57713d502061a181bd001a05ac0b3808103b60e6c14083a3051605442b282771a8a13fc3f882991b8a1c7c749916b0e8642ba1d1c83b02510e6e0068045001220ec6434081808a00342b286190bfe41fc6b687a51b761ee46e2817f0532076c1cd81a3050213fc011812d162e0b24218807f01023d545798e89017a0d747868a9c873700342b2907f0f4a36ec6e28299008a18646b680090fe2327a1c5c4bb17b90dc62d58370819b033428041bd837a0d0e74f8166837b00340b58167037a076c41d8d46865f41c42d28342837b00340de856507360e5c0a88b0d071605fc19787b8873701142b28023140606047e4871b0e3e02bc74b8743022a14ac8518487218202d21cbc28101690dce1ad8f4082d7059c0068e9f02d5068e140881282d705ac0d18373070220ec6a14381808a37846bb878b1b761e5c3dc8dc5008214b48388187044636bc3dd875686e720ec68241a385020dcc82580450c3235b46c48b3f055604b41c084ff086245ac7648e93096a3fb40d18f0c870335841e48c9d030240d48614373808a18646b68d2d08ce117c638434587b2478a0b5c0451aee34f46d04167801a05ac1a2839702ce03dc006838117920a841408bd50fe22f94145d2151ffe406a0b3c00d17ce0f442288565025a11840b38bd3051602d40a8839b242a1c6c74b837282cf114415580ab1bea04fc0b380b5161a0e6e1648bfa872f01146b9900f1aee05fc0d880f718f6409c68d41b19ace1e946dd8dc50f2e4024111867320ce1ea438487a71d2e35cc0c28187008a35dc2b283f5041e34dc061824103623fd21c5cca1204e36321c3c6730cea105a1c0c5ff06ef0a045ea437581ee2f9a1b9ca59084a388c50a8e0917f50d160b5800d008a35dc07b834486cb391c3dc436188be425474043459a7a3622196c0f71b1507263f88d8882d700340b585651ace1e9c3d2878d1b761e5c0228d771de2266c6e280410a5a41c40bf8187044619cc18183651bc20f448138bfa82d7003419682ab008a35dc0e4816b08ca0d142d58de106c2264c5fb43618e6e06dc3ed4345808a35dc0b5846508ce2fe41b087050f16))) (q (q (ReplayFast.packedGroup 6 0x120c20e85cf0c22178475c86d107263d021efc0f503d6157c4e240f581fe014407a85e5186908b608d900681eb014407080ff01ea31445478a91104a08b4632845f085200a4022811b0af2165c210843b0db62adc2a8817f033e37c425787b90e3a13743cd840b1e7108b607f822118ce18645488a8f008a14bc08d8825085200a4110858d1eea3d3c24184bd09463e3c187831b0da2421c37382370d6229b471e82b681eb0384116805103d600ec07f80f518a60f7c08d845f0daa0ff207ac04f01ea117c8b586d502360ff61f583db0c2a183c8e8823087f71e643e7806483d7157c270804508ca084c3d387a51d2e36ec3cb80890a5a41c414d81eb0b3212c431086870ba2144c3f38e31091d0c060228dbb0f2e022418087b887bf45ac62943cf854e39c218cc4af1355019620e853f0b9e0192173c43b09f63d0470c422d81c2062e028861908ce1e943cb9071095e046c2188f74830b1f343b982e70b5208f410340e1845a03840c28bc924862f4a0c2c18501c2062c03a870d1b761e5c3dc8e5f008e41c429b8bf683170614070822d0dfa011488780750e22011c3848bfb24860f7a0c2c0e1045a00ec07f8b8f01fe2e142df844f14560c62070c04507ea062c0c2813f00e6433c75b8f211eae1c343888673043e36ec3cb80c30e120224833805507560abc07087be830b062c23080ff014e06121c7c075066f0abc7d24249a042003437e84650aba3ea4888418b81fe01440d7818b184630ec5358a6f04920b068878d3d1879062e11680ff03160cdc633418b81fe01440d7818b071e309a0c5c04507ea377c11f82c10e0e1c144c2910f1b761e5c1e780892012419c0c583bb053616640f585d10c4e464c3f6438f807603fc6188a69089e16fc18cc52113821ad44128647092a1032116c04507f604fc11683fd071e2f3c03a870d0e1e36ec3d3808906320a643f88bd0871f0fec11683fd027e17cc022861900f21c343878dbb0f4e1ee483f817f08320e3c0068fb91ada2e7c8508bf6871f03fc1c744219f1e137220cc0ff0aca00341c7c297071e0e647cd43fd81fe01440b785f3052d08b609f804507fa01cc8678eb7164e3d5c386870f046e173c3cb822d0f4e41c423286d50a6e2d446a243fd80a217941fe43fb88c203fc05383fb07fe2e145e48be300ea1c3c4e2855d0abe09ae1358be487ff0ff40c2c0751466397c387818500190ff607f8c27164230d21fdc5f301fe01141fd85e5001a04b404083fd179e3ee40a78b951eae02e4516829687fb011430c8d6d222e294c5fb807516ae104c58c870d1f7210ec7a08dbb07a22e7a0f6c797008a0fd4299853703221d1c0f6841c87f70fc40d78a3301010fc62f2800c87c70f948b543df97ca3dfc68d43d98a52126485943d58d8e0fb434891d887a701a47a78ea91eea067c897426b808a1c6c3cc826a87a30d7c09e43cf9b761e5c0ca43cd8492443a1dbc56500190ebe7bd907083db17b464941eb9b761e5c6e2852d053616642e887e90be1063602283f51bc21e2c6dd87970de61ee46e2852d03da07ac0c683a283a718640e941958f72371429690710756088c07081950f761cea1d4c3f51bc21e2c6dd87970e8e1ee46e2852d0bda06341d3c223074736bc3ac85d0865b1c6c3cc90ea841b011410640ff81fe3a1419643779bf20032196c32d04fa0dda1c0c03f07ea40144d88e77080e36ec2fa903c86ef0ddc07f432d84fa0cb21bbc45505020bca196c07100a108d611a82f39d820b0e6898e632335061e1798dcc81ff01c4040818702aa10dc04780ff02da00ac086803b1f861e94232855d211e16e40f383b7086201a20c3c277050a0b0c07f8071010205b40c3832d1a7a2fec88781d702621e945d1817f1bee0dd621f8fc2865b05b40d7802b06061194887855d065a356c088896b080a121c26b915301a10cb60d7830308ca1574022803b02da00ac4c98361080a101c2d090ff0e0a138c10780b7046e178c416916a86071e9c3d282c10f1a36ec3cb8405080e3714296848b12b1061e161804501fe01c4040816d00562fe46ac896b030e10142038465090e43fc2ae870500aa138c07980bb016e34f479f42c3850a0b0c07f837501fe01c404081af01ee351c13e8d1d1baa0b04382910f20be3632161c28501fe0cb20c3c7a90e12375413e8d2e81ff01c4040818704ee03fa15ccf7522d60fac3f884bb12f509ae3dc82c31b8903fe15c8071010203dc18180ff179234f45e890051bc209f45db40ff808a01c404081af07ea03fc69e826b0abe443c09882cf13ea1e940c980dd0ce6030c10e426b808a2c2c13e8d071bc216ac3c5897f0bfa36ec3cb83350f72371429689d904d503fe0d780ff058209f467f4303808a00ac1fa861908ce411c3d387a505361e346dd87970a5a41c42e7867306060ddc825827d14763ae45e181d708c612c45c98a270222455c76e43779cb23a5c30c804500563ae45f2855f1da20ddc5cc8111147a0762181c61908ce1e943cb852d0b9e36ec3d38e591d2e01140d7802b1642074c13e8eb91a36157c7688c7b02220a0476e83031a150c1622f85790daa45ac4e791e11ce10c0e24381d883a7119c3d2879720ce1c843d487091bb2074c85542b981ee17cc1818d4304fa0ae46f082db200a355a181c5f3060609f415c4303a0962c845f142b98572) (ReplayFast.packedGroup 6 0x1ee40bf8dc505320aac17180bf18960ba205fc26500ea1c346dd92151f721e5c15582e3008a32c45ba8b510b9e02fc20e430b87e207da158c42505560b8c1f68b2523b20d141ea86310da6198c33084210212336a0fbc061055607dc0308047061601d438787a70562359c006430b97c60c2c6c5807500de003459f82ab05c601143868dbb0f2e48546e287b91b120a640bf831988be0ce2185c06f001a10c402285f300ea1c346dd8797242a36242bb82c0817702ec5ab843b09090ba622f8425063107561328af90fe245ac163824a821f043c0d54047808e075417440479e7601d4386879703aa003403080451466011c2188581058309945108b2b0b36173c3338f7708390ac6037804683ab3cec03082ab03aa011c0fbc04507ea01d47848e5b0e1a090411c8dbb0f2e030c6e287b90a5a0eac06e86731e55075603080750e1a36ec6e282991edd011e03a8e5f0e1a36ec3cb80470f7241c429b8be480cb0aac1718265005247f44c6406181fe018403281f700a2075461d80ff05622e048c682c081f71ca407d41d581fe308c0ea809d05150c1e2c184d483ab03fc61f8de1200a264c61e418b80ea1c443c784070b421c343cb91851f6d019603080ff03ee07540c5806516fe46344b58d3d080e30bc2d0910f1f3a30b2032c0ff060e30b407f8d3d185e443c2af84e100ca1e92183c0ff14ca0a2a0c5c1d503ee018407f8c310c32062c1dc8b7e831703fc0c58c3083ab01840fb83070616412c01d805101fe118405381d51a7a2e34145858d1716075c0988b7b02fe0564762430ba09603fc0ea8b8e860f01840fb80510563046c2c689431ac6427211ec03b051508be2e785d5082e04048d0421b9aee00320fbd1eb00c107a6218858d02363d3c84e84af090610742e785e90bc2099c2d08e3f08f61ab40f480250de203bc1ed89de839326a422986c505e504e62af80ea823f10c48a786c90dae14fc7a4916281d71384218811b0b1a3dd47a784af090e14fc28986c90d3a1b9a030c0eb00c2072408f813900763b840fb800d051603fc6c6807509e61c347dc8dbb19420ac414b41f7827200ec770828b0436363209cc139172e003209cc03b08623b8408d85830f920a2c02280750e1a36ec3dc8ed102fe07dc650411f839203ac0308ee10272047c6a2807509e61c346dd830a823f072403080eb1dc217cc21880ff08c21864117800d025a02a403a87150e1a27143b08dbb0f7206e415d82370bce01b452e811f02160d4c183422f8392018403a870d1b761ee40bf8d12843701d410d870c8273072403080eb1dc210c4297822f013a2bd403a870d1b761ee490a817f1546003427c815f1e4604e4852811b0b063e0471c422f9dc201141fa86191ada00342c1822f00ea1c5438689c50ec236ec3cb80c301121ee4768829b053a05fc29b841d0ce607b411e82bb07860f1471c815f02ea3232117c6191ada003408d852f08623b8403a870d1b763b4402e8f4f1eea31ec249822f0979072603080eb03920142183c97b1e5e20aa10dc45f008a36ec3cb80890f720a640bf86131ed63ca20fbc4f902be3c8c09c90a501fa0d7478641c98b0610c485e40f58d7e2722075c46101fe029c03080eb01ea027479d8bc903920a2c6a341c9808a0ffc519813f001a3d5c023815f154503d679d8b27007603d47d7828b17cd03d601d8f3b05163472075c06100a2118407f80e1814e03aa030c06101ea03840fb8d431a3201d43868dbb008a022414c821b1b1607242188dbb0f721e5c59d8b3f008a3b4490a8c9d001a0f4408d83070a6e10747ba8f4f0b9e120c71f85e0860f36ec90a800d023610c43dc879716762cfc02280651eea3d3c29d8483083a38fc34f421b80ea1c346dd804501120a6438a8761138a07242ae86191b761ee40bf804501120a7414d8b39167a118476881ed141a327411e811b0576475c1e28d6083ef07dc03a870d1b761ee40bf804501120a643cb8b09013a086c1a18d568437011490a821a85630d5c09e41f78442011415880750e1a36ec044829903ee1fc46d042b1808a01d43868dbb0f2e022490a829904370c1c006406180c203d407082b10436011c6a242d988be050c16c43939f0a1c321a1c45f0daa3a6430882e70b9e3da42ad43198c2a184c36d85d306850c1e214858d02361f241c942b181ea0384270855f05610196218804500c90ac62188045056102fe257882507a23e3c05f421b81fe086a158c0750e1a01966dd80890532019210dc461060e17940544065808a36ec3cb8771242a019418c800c80c3038407a83df04360ff403a870d1b76011404482990fe201d43868dbb008a022414c87130e861e5c218803b01fe11845a18061001a02a47dc8565029e445c64f82b1038e03cc0368f5b04ce102e138835d1e5e094216cc45f0aee1fc47b982d887fb186488b800d008a10c408d80750e1a27146dd87970aba02243e4829900c3046c2188f4f1eea120c257841d0b9e18445958eb90bc21b5c3688267168212f40308f2f01d20094580421b87fa007402280ff08c2102c00680a90aca053c01d84290052088403a870d0e2641a46dd874301120ac40e380f3155a3d6c02487f116f2086a205c045023610a42c687c900ea1c343cb8392817f10a48428501017e3d021fec619222e0fc21e8c50307a10e4e7ba8f4f095e)) (q (ReplayFast.packedGroup 6 0x259a02cc0910c3201140ca8137001a03fc2308a7714f6160c06c804f2092029c82387ad0f4a1ea414d829d0ec236ec3cb87090f7241c40bf84af00b23ca41218c5303da259a06cc00d032a03fc53c8a7d001601ac5c24091832a03fc0e98c55026e00340f58b8f12d6024420385a1057a05ac63480f10e0a376410780f3055e03640eb41eb81fe074c54c803b001a01ac00541d381b604da0cac18d026f03fc0ca813703a630ec628828f001603fc13f8c6683a704dc07f8195001a074c04e8a71186a463488783051879074e07f813708c2065402780a7001a002c0f586192092074c3d387a51cb236ec13d87b91882380c0bf8efd08660974088813f0bad07ae07f812718aa0c0c8878d3d18d104de07f800b080200d41fb8f950b8e10942ac8411092a128c10e81eb026e319a10ec0ff013a29c432384370da216e20f5c43700160fdc0f581378c3204da0f5c0ff007607ac54c864718d21b6c2dc405980b23b6c15d4195801a002c07f819515222a3c0358b8a832b04c4005800d01fe08740ca809d14e201ac5c04213809207de218811b042506560ca8431001a046c30c81f6832b1864022800b01fe28a45128b85208e119c14d87a70f4a09ec72c8dbb0f2e2e0c838852d0d423bf48d88433144e0974258814b0329087601d80ff001a002c0938a99171e01ae013825f023610c403580490427250c7ba822d225d07de23387a50f2e0eba09bc437008a002c23390470f4a0a643cb8e790a5a384409b41d7807e402483385cf095e178c82682371ea1063680a800a82631e0c005412784fe002a06dc2470015031e2c6800c817f1dfc12a817f095e020e55387b880c31c6c3cc87a72005014622782c8808f0d2c3dc400b808e014403087b101fe011c0058a6314ce02fc01f8061055630bc0418c2d221e157c09882cf0326064410e408381fe002c0238061010609e4618408380c203fc023800b010602fc6179005080e1684202848714c6299c53482ab00a20b8c1fa8381018e2ffc2fa815f09f242941f691d902d61b5c131832d0bc610d4117853306c9020e07f800b008e30bc05f80610556020c616910f04261e946dd87971b8a1ee48048193044616641d1408381fe002c0238370802316fc22784250822004420684a31cd20b34290400b8016011c02887b100c1002e05f804700a206bc03082ab01fe020c00580db04f231a206dc00b1bc21e2c6dd87970f7206541d481270319002e01f83f5200a101c0058dbb0f2e030c0788dc50f7240242328193032219cc11187a90e12015c72282410611002e8028407080a196401f83f50e0a1e946ec805708ca443c12081fd065a036c0054083808e014407f81d7010617946294083817e01840238051035e07dc212803f05560b8c07f808308ca443c0788a910e0a0fb459291d900aa015c34880f3046e3d3c4199236810700fc0d782ab07ea1e943d48dbb0f2e030c07887091b8a1ee480489f500ae0fb42c68083142d07de07f8a7b14ee0f3462841d7808e03fc0eb8f3b18a5075e0308279008e01442c180bf007e018407f83ed164a260c34e81f701e2075c3828c5500aa127432d41f78b0600fc07f89f508ca03cc3d28dbb0f2e0a4c0fb41d7808e01442c180bf007e03c4382805501e6075c24e849083af02fc01f80f10e0a015c11c805501e60184023805107da160c07f8a7b14ee07dc38e879b03ae0b941f041f78f723b440bf91bd1809075e11b80f10fe6402483385cf095e12c429b85e3230e1ee42d085cd090e1c6c30085910bde17443f387e50f9a205c871865e81e336ec3cb82530f7102fe023805100c203fc05f806f16fd02fe05f804700a2018407880ff247e0b6c07f8b8d03ee2e3c8168b8b221e04c40eb87a502fe2dec1ba8f7083ef40146f040f1808e07dc02840bf80c2011c02880bf01fe01bc91f40bf808e014403080ff017e10940378b84817f02fc030804700a203fc0378b8501e22e0c13a806081e303fc0378b8b06c60b0415880f117190ac60378a2b0be615e415842c1827e052c7398b7a81e303fc0378b8b09c2157c15086a106c601142f980f10f863a5c6dd87ff07f62dec2578b250b1a0f446ff84d2817f0184023805101fe01bc6d98b84808f018409180bf1466018402380bf05823cec174830b084a06bc09682211a5e2bac7dc833919060ca4252811513d613642a381bc85d33cec1a181af025a0bb40a785651f720ba451f8b9308262c642d085c30b6e191c1ad841f17710ba6132901d008a06bc096870d1b761e5c3dc817f05d10bb60228bc105da01dc13a8d0e85db0994212870d0f2e0bb21a1cf3b1cfa2f0c696814f0aca3ee464084130626168420f88128673053c19942ed9656129408a82ec858328cc16082791a390b0619c8d19177610c40a783331a3640742bb82c0866701141994339977626a47dc8c7a858317cc5dd8431008a1c343cb82c0817f0fc405f432997860884698430b84f22f1205fc0bf001907de0378060817f011c56c8ad700c20aac663806f1775011e0fb804714660fc2023c1f700c2011c18580bf04f215940a780750e1a36ec90a8dc50532018419487f117f609d440986a124821d9a174cb511ed610948fe8a210aee16dc2aa84d30da63e3a05fc0750e1a36ec90a8fb90f7205fc15582e3017e294c5cf81bd17ed02fe03a870d1b76) (ReplayFast.packedGroup 6 0x1545448a8d00d206c40cd81368363045421880b9004a0d6c0b18fd101a2125c71f8fb30c8d066e60d8561000e054458640698862066c4df80b9022a00940ac8edd092e10c47e3830f061a06ec25e80691c7e136c28181cd1ee105de02a817718363024218814500aa2a245468333026d05de4df805515122a3416c80551812001c0a5843115122a34022810d09ce0094630818f0ffe08340e787c3015e250c0fb8f75090e129c187831b035a14647e382fd00d20db41b481d113c1049e02a8c2b1712302411f8f24818b007402a828b050a2a2201ec1891bd1007613f803d018a072400e410398fe3b4469440c5818a00f400e845300aa3b84671804505060b2c00381eb029a3e4a062c0c5007a007402a8b97158e2b1416840c5807a007402a80c516d20a2a062c03d0522007201ec055007a0314666810308a60b2c6a98bcd007e11e2081c03d00aa03146668bcd2486350457f8b0503ae053c80e91210d821c3438887130912122c3cb87091bc6374c0818d53221244040d99008820708dc2d0809d0bc6174c08140c5835e015401e8bcd16062bfc0ee403d807a03140eb805502ee3ebc0938a5105a105de06281d70be6404c6b5828a807b015406281d7007a091c5df403d807a03140eb8055202607b2062c055248603140f48177043a17cc13f8055197e053c89090cf0d8206c475b41e9818a01540f4821d84fe2efa0f4c0c5035e490c0bb820500aa09fc57281dd80ea3edc78484b30e1905de02a81ec818b05dc0888071014e015403a870d1b763ebc0228dc50f720a640bf905f17e6018c5ce81591ee2077c0ee843f018905de03a870d1b7601547d78baf008a371423f82990fe22fca093cfaf1499007600e81d7043a00dc024812700ea1c346dd81e8824f01c402a80a9051242c465f8177024e11fc6248d28843b10c408a801d00e2075c128915d100a02a402a8045004a01d4386905f1a52018c63f8283044507ae6718fe11b09007603a870d1b76087c00e804903d30874218811503d5007600e82b300ea1c3410f802522b608dc16a8797008a07a2111c0b902b23f1a10fc431022a01d43868dbb004a01c4054806d00ce3d6c1338049043a47041388283084605f41ae8f2f045247ca10ec2991b8907b613f8d1683af01540eb828518bd075e02a8d5103ae09fc69341d780aa075c7d78bf083af011402a827f00ea1c346dd87970f7205fc0eb8d9b031e11e46558cf305060246086858d0121075e5b28b671faa0a640228318836f1a7491a851883370b242bc819b08be10ec55b87e10aa631bc36d84b904dd04de16c8c608263418c80e8092824f01542b48cbe81ff36ec7e187b901bf10fc28440db808a01547f08a031959024601280b902b23f1c067833b03c1020605c802080c300c406a923d030d016658f840680ab04c402c805500ea00fc00581fb07ea1c34388870f1b761e5c06187090f4e37141c3805708ce0abc3b440558122020409b8bc908c203fc053804500aa016406d8bd500c22f9c30c80df08d201d43868dbb1b8a1ee414c817f024e003402e87f117ca3b4429b8b9912c6057c85291511e45049e6b6877f17c9037e09b8055010201643d387a50e1e36ec03d87b923322e6206dc27b0015018606d805580aa04dc02c8d3d1b123ea403040558016037c143812700aa04fc02c808101fe1184053824881bf0164093805502a6037c810800d008a06dc58a8b110abe443c4fa87a51fe21ea202ac05900e63c8402a8337219d049e0408059024e2f8c09180590102002c5e78b2704fe2fe2093c08101be002c09382731791049e00580590102037c0eb812717ce186403c870f0f4e41fc846855d04d5075e0a98149029e2f545cc81d70019037e02c812300b231ac0a9800b04fe09ec0948b270169015602c803f001607ec039870d0e221c3c3cb87090f4e419c804805700aa443c10f833501be09143a787e51c0e40da0ebc11105ed02060058273010102fe80f80768103002c3c1800b04be02fc02c81d7021a07b409f91eb01023f6c6a1408182a6052404041ed817e01646358af503ae002c04e806a83d7250c7ba84970fe212f205fc059164e02fa0ebc00b01fe118414440d982a604a205fc00b0f06036409b8127001602fc0068b47007601aa05fc0451aee02fc6c641d384be009c218811b104e421c02583dd05de0d1a06cc03b00b2002c09b81271b162d1c06c80790e1a36ec6e282990fe201ac6c69215001903660a9814f029202d400680d9194106de0a9814915d2204a0c6d021001904de8f5805881b3043417b4081990e0bdc0944059810206340db80d900b2002c07f8045026e35dc629827301fe01640228d77152a03640d7812d001611840548c3d0c320a3c2339047077e1e9414c827b1cf6009c12f8dbb140630341ae81da836f02fc04041958fe206dc8b5416b930239ea09bcd7718d1036606d808180b206bc04040838a6614c4041405980b20246139800a80b303fc09b8059012202fc61e409181fe0164048800d026e160c0ca8c3514e202740058461200a01ac5c080a7080a0e0412c8487180203c4818815f0e0a10dc2938dd90b7203cc37081e6812304dc02c80ff01b630fa02cc09100b20a3c00681370b06024430c84670f4a36ec3dc817f0f2e41c42578f2901fe118406c84a1060d03660538b8d0a6e)))) (q (q (q (ReplayFast.packedGroup 6 0x85400e81a3036a3c9c12c42159e7600760668213003a08540d180cd04a6096602a8bed1afe372c13e8d2284a70154011808f17b2046c218804b00922d645ad83d2803b08540d180cd00aa1ce401784510c322d645ad8bed00723a44212858d1bae348c3fe862f047e0adc14c86d105021b9c308881314da176c00e41a3819a091c0d1825304ab038c0ff41a384a6033400680551b2a36642ff81a284a7033410a824780aa353210ac0cd036a084e02a8d98836b033402a8b2718b503366cf80cd1b0a06d410982151dc6354c793825317e508566cf8c61042a01d4388878f048d092e4a58b1c842706d410981ff01c606d2109cc6100ea1c346dd8d91240e049a0dacd531b0a367c0da824b04262fcc6c881f11dc5084e5b58b6904262f62125cd53036a092c7718d8517e6354c6cf825383e23642125cd9b1dc6364467a8d9f03f610c408a828110261a841e48151049232b4896812703021c6c0e381c51d2e157478285188493008c0b080b91f8e3f44133859a836b36146cf8c6100ea1c443c781b5042a091e5b58b69128601ac2438b1d1a5106d66308d85036a08565f9818b1b2106d60548c6100ea1c346dd8b6b16d236447ea8127053210c40da8d29004e097c73c835d049506d65b58b6903f604f612890b1002e01241a98f0c819b3cec06640db82e6161c169844d104a06d402e83d91e89033607b85e5019a1e0c14b40cd9b3631846a98cf5203a1c346dd80cd17e6036c13d8d2881b71c3411f8b57082610ec2d0906108f6085465640cd96d200a42148d911b8a036c14c8357027a10ec0668410848b02a44b3423d80aa2f2a117c0551a7d08b677b8074845341f403a4205926e08a454d8204845325541568940832f065c7b8422389fa0b9a05dc4a50175019621480648217042c8e8400b83f6002a110c4a123bd087e15689c6842319cc513420981d24132009c04d00250816157893e83d307a40a9814b180d07a66218c8f029235a20dfc25b1e5e08220d8c00d19d5055e1ed83eb0236421a06ccc3701b2352a074c0ef0979004613f801081a700f46738181193d027625380d280d301a4003407d87820ef430a4069a3ea027462f4011850a004200ec93d13e601f44ce836b06ce0dbc4f689f7071a27e2008c01d0022347c0088069003a2fa413c8d49047e055c62b401181d201a400e8011177a004400e81b1185106de0ac81248363004400e8adb15be385a0a1c1111f4504961f691248243052c3ff401180d20074008812100ea1c4438481251bbe2faa092c01d00d2049403a87110e12377a092c0750e1e1e9c3868dbb0be600ec524910f17da117c3f88143053206c474941218be600ec5428c59170e08fc0908c0703ba261462d817f08be050c7494121824a313422782c918b601460df8dde8023007400882791a950046034801d03d20144008820502462f2c57d8c890392281c831401180d200740f48051024200742f9803b043e0044831814909ce1c4c6f181b70422418a0dbcd7f036e1482008cc990022329a10fc5f300762fb40088bde824300748f68beb1a96329401c818f1eae051c1468d6880a3007402881210246352c6a6902106ed075e6fc8bec82430814090801d02462f2c6a58afb03ad07f613a8bd680a300740fe82791a7e01446a6421d80ea08463868dbb1d6507f600e827923da352a0fbcbdf03db00e423f41e984f230da0eec18f0abe3e7a092ca8314fe04840eb8c5b09fe37e40928ebd1ae5075e1f980390abe443c7cf87a70f5206440c9878d0e121014203820f0912090411c81fd1a19071e3a0873f0e6236ec83c417780023d5a040c025010101a60348177050a00745a5828b003a315c6758d8f029e407438687710e26378c0e38b4d16960b620e3cd8f19d636440c48db906aa121c8b34177850a01a400e81d704f202a414185f3007600340bb85f3007609e414580750e261d0c2f9803b03d2071c6b48d95029a07720e3c0750e261d0c386872f1b761c543b08565029e445c40e81c71026062432a808a838f10c41e490a3038e06240798b5b194e01b47ad823704ce0ad414c840a83d301d438787a71a9a443c6a541d784f202a4141801d150a17cc01d8c4305160b640068c5902a2075a0eec1890ac63b1a0ebcc590862003462d833d039f00dc72141c99a963bc46444069850a01a20d9c299036305fc0454069839201a2074c5f3047901a600e822100d235ec00e8c57221a250a034c01d137e06c42f9803b03662d5403a870d023610c47ba81f705b20c3c0748d95004a01a47e38749194906ce0d880750e26378c08d84310be600ec4a1858d1eea121c3e481f705b20c3c02480e91f8a06cc0e68a19194e139c28c802504a21a7410880ce839b1c4c6f1870d0ee204e20d9c431023617cc01d858d0f9201a20d8c9bf18b22a142f9803b188601a4603814b0362139c2af87ff0f86252c28a41b185b2316a0cdc2d7194505560ce838a826f052c72941278f7200f402a80db19e903166798fe11b35007613c801c813b052c604401d84fe0a1400e8055185630e404e8b891baa1c14062905f18c1031602a8c2b171230e411f80c500aa2e246158dd50e0a03fc09340c5a0ae306a04ec0c5026e015400e8c39052a001c0eb845702aa33340a8809d08620ccc6a9817788be423c16c4137850a007406281d702ee) (ReplayFast.packedGroup 6 0x1e3402a904b177a07746d28405067e31f202fc0590042004c04a8619001a17fc02a82810862273408a8249191d016600e80210026017c02c827d0189007e26e801f09b503166c180c51af62f8468b823f00723dfc4c28705016603fc64d405980b2017c009827d17e2349c0f88d8e80b3017c02c801d002609f409380eb197e07c40d8412781d62eba08ec0390242052c382878b041a02bc2714103807203fc05c8ac280b3016407cc27d0025016600980c7003a004c02f80f909c20fcc0818bbf1a3e00e408e8dbb0e8e37142fa82af00b1040e0818dcb17d1040e0f88de10f16048407f8b9c81f303e45f48dcb1a3d03e602280f9177e04746dd80ff02050476382878b1bb210140798487005605b4826915309c503e6350917280bf004c010801d00be02446c180c581d6338a02fc01300be363c04880c504fa349a062c04511a2031202fc013003a017c04881b101d7084c063c281000d017e00e80130042025413e80230502001c02f86a104262b1c5628cbf0b5610c48a780eb0aba031c31d811d1e923c5c08f40c7809e25cc51089711bba251c3808821022a1bfc07c891080bf0114011800704262b1c5628cbf0862453c075855d018e18ec08e805f1e923fb408fc6d70dcd047626d84dd01ca120c10a40c7886228842f0805f0b9e136c26e84af090e031c20e40eb886232fc2d580070d42045412482bf024e172c38d40c79f062c7204ac0130123023c011858d023610c44a1909d1eb6007e24180e88027007c0098619003a029c02a8b27170e31642af80391aee031c4b3405780aa313200fc013003a2c9c30c805518b2157c84687a70f4a3a5c3b8843101d6003405481cf1ad9004e00e8013003e015c62f84e118ae01140488c1b0ac206247f087c50e361c7c00387310f1a1f442a183f9004a09ec08a8e871856302458e80b9090e26d2048cc5701222a34544806a812330ac048878b049502460228dbb1da237143dc8c0900330a640bf80190121015e00f801300ea1c343888dbb0f1e015c5b38b651b1e0114062806b128646fc6934057803e004c00e80570512025437c8d1e812b02a4022847903462b1c09e4057803e007403a870d0e221e3c0098057012a01d43898de30e1a1dc407580750e1a36ec3dc80ef8f2e14dc83840959a3e2c74891819a80af01d427087131bc609ec00381530d42252c28c401f8026008400e8d83189e35ec022801f1f5607aa00fcc4f1af6007c03a870d052e36ec8918dc50f72081c64d401f966a2cdc0354013803a047c04a8b8918be315c0f88c2b03e6004c00f8c1b03121f148c8401f83e230ac62f84e1003e1c143c587c31bb210140798487023a00c413d8edd00d2145a00fc0391b763b4407f8c0880272e2462b80390aba03c4382878b1bb2015c202840701e608dc24385a109ae178c4db803122a603bc00f8012812b047c05383f3003a01d438687130e2e378c13384e11ece04e42f78283033209bc04a85f71e9a2ebc65f8faf036102560038975012a246440b89490eea0e141c4894f12aa0e7c1a6426f80ea1c4c6f1826e850715845d780f10361099e5f8818b1b1d04e608f80750e221e3c38b80a707e600747b381390506101c2fa8266850706bc84d86f90a1a2efc5728ae112ad04e608f801d09c201d43898de3014e04e4137c199232104e61f980750e2e3d9c2f685ef0e221e3c38a877d2136101c24584890a1a142c2fa892312ee0e64003837d12ea19bc8ba905c823f008400e8d8317c235ec08f8c4f00ea1c3427087131bc636ec6e287b922460a640bf8c9b0032001c0788198823f313c5f081ed19c501b65f0910b19c5019e38687130e8e378c2fc90fa804309bc770826f1d3e09bc00e8067004210a40148b5f00aa365c62e8b630abe138403a870d0e261dc46f18139001a053c3d59109090e1a742079085086e047c8a786150c1e1ba41d985db1e9202a403641398ee2015409c8d9684df0084033826f1fc6015462e8bef202a349424e8eb1084a160426e85a10c8509be07b826e84ff01546cb426f8042007403380551b2e31745f785e504d707b400642678b1a259a129c1730812119c3fa8252804303dc010425b807a069c4984253882a3cb42934119a36204640ec402180ce186400e825b0bca094c0068563215201543d28771004202a40c4829712620d8c0d38a1d06ae1e8c4a78c5907f2371a010c00d0c3200a405481891ada24c401b81f3143a008212ec0551dc2316212dc067003a179412980550c3200345c390a90f4a09666dd910a84a7019c2f2801d001a158c4e2424782a63c1c0cc42158b3a03a2109c1890f89019e07b8066840f0a640bf801880cf1794033411d8d3a1a847cd83e5000d025e187811d12a500fe01f84250b1a3d3c26980f3095e014c6d1841c80cf1e0c25280671e76081c0568b57003a10ec14b836320c200f40d3892d1266246449482f1012e0e5449a85111225081e2128c5f1b1e349c5f88075007e08fc38a87110e9a1c2402980f30066104c25285a109b2081c8a98ef280cf3a7c03341b58c2601f43954067822a11142098429015201b42ed84a500cd068e562847f16c9019e214802900ce01247ad840f09b210dc33d80e90c8a38cc0c14095a0ba1a0433e87010c9625bc1938949012a25da066c6a11025007600e8247019900760668213019a)) (q (ReplayFast.packedGroup 6 0x8bc80a8296802b004c6a08015199a3b845e68c39025201dc12c870c802b3b845e68d49187201d438887090e1a1e5c24e803e8027004c00c80150043015461b4015803204a400a85e51a8500662f28d408003003c00e80010152006402a8c3700aa0084665908908f1008602a8ccb08f210c401b8784803330e46668b971a910006000800f003a006402a8c3700aa04a4010805d02be016202ec0a700ea1c3c02a858722222f2a010c0550252008402cc053191100860af84f9214a161c08d8943213a124c25e4019803a003c61c80010b0e04a403a80530e1e322c0af8019179a029c8884019987201d4388878f0e1a161c07580188003003c00e80010027004c0948d51187233342708561048d0056270855f048d000600e800f0002004e02a812901b230dc1958d4a800304a46a88c3909c21a840a980790e1a1c4c6dd872f1bc614642438013191604dc0c7812b00020d2471e808c802704a40a98aff160606bc89489571799003e010800f00d6004c062801503fe004c00a808301ea09f416140158042004c00780c5002a016430c80ad01c2017413d80e680bb017414b406d801a05346ae405d83e6186403d80e0802b03140078013004200745f08c4f00ea1c346dd8b35166e029c036812f136236b42c3817f19360a6402e8e7f1e46057c852801503c639c4127829681f335740298c9881c3069c069893080f70384747405393f61c3403d400f818a03e4029800f00aa00745f78039043503e600980f904fa040a07cc053001e031402a8bef16ba2d8470b8c5c801f03e413e801301f200740298619018a043c055800f04b5043e00980f9020703d422a823481ff00f404340f980a6016430c8013003a160412285630019016607c80a700b2004c877858702e212840888e0509ae077c1ed81ac81f3016407c801280b3004c07a829680a7004c00e805300b2095407f400f8156003a07fccf718c62e5c6c94059803a014c009805908aa03fc13e80f505e503fe0298013003a0164041c5871d2901666318083195e063c02c8bc68107318c03a870d1b763a3c0bf87b91b25003e13e800e80a7014c0628013003a020c13e801d00a6031405580ff034e00f449883f30242040c4ed8b890072442c73b871b0bea1cd207fc01d0026014c06280831d1e07cc070c4f90062059464b810e810702ac6f680fe801f402c0b4800f203238044dc80e1063e09a41408c77010503fe05583f301fe069c01e8931052e1afc49a85f7020604844ed8e7700722e22090cc0904522e72081cbaf0452306a07fc0ab052e039e73f80e101ce1e8a070c1ab133e3cdc1de8204810709b4102405b9bee325c8b481aa80a7014c13e805a809b0c5c18a804d05a9016e0098053003a016c0b984550b0e372c5718ae71a3e08642c88ae115ca00e42e980830f161e546dd87970e1604bc6e2841b041e064c0c8829b0ba2090c1844083880e16847eb405b8026014c0b984550b0e031400e8a51149a08642c88bbf1496293c1f98be9008a37843c9878b0e9a36ec3cb8089010e41c4296829b053a064429d84b10ba21d1c3f387ef0bde0612029c01d0026031405380e10b0e14140298b89150e2a2c62b8171035e0fcc888878d080e168c2d3805b0bea10d427584e901061c0c4b4881720b9016e4b3839d12e9014e07a800703f6161c03a870d0e2236ec4fd870901fe08a401c818b1b5a05fc029815f1945014e0f181df01e6042402d8053055e25d4684894881ff161c5288a4d173a057c27c90a519ba0fdc4bd821915e610dc1ae8e1281f3161c075c0270236209c2188017003d031607180128033161c07a811b128642740038487092627ec58e84bd18fe057c8cf40138042004c00c806b9b0e014602a8d808033004c00c827f1b390066009801d0032014403580550abe00340c48f9f17dd01ae028801d0032004c0358055001a03ac0c4855f018903ae08a84310e6203ac243876f02a20e5a075c18909b20e0c2578ca90faa000481740c58e82428c1cb406b815201540068c5d08fe00dc1284051803a0064009806b018a0144016805517de443c0ee803912d61ea4654870902b61392062c055003a47b462e405180aa34940288bee80d70244009801d0032015462e805f839a01d200cc013003a0064035827d00bd01ae00e8013003233dc695806b17ea025611f905680d733dc6958d93031215845b88b6d09c20fcc09d87b9095e12c438d871f1d2e1e3421a87430fa2428c2a1868b022a10c426c84870806144c2d685a50f69017e67b8c6308fe01660228d9280330074009801904fa34ac0488bf5047e364c4c2818f195e00ac0b6810280330074009801918c601645fa80a70072018c6578bf51b26017c1c78fb680bf0564491815302220bdc05a405996e62d7c03540198026318c695805900322fd202ccfaf1b250066009801d1b26318c03a870d224632bc6dd87b900323712009c02100b2017c00980551af9004e07c805900be0084009809500aa003414085ff1ab9025602c801d0c3242343d487090f4a36ec3d6876100aa017c0108013012a2f7c68a8039136204bc11f8053193205fc15d80f302b6449a04ac281011e186484687a71cb23a5c3d280550abe3574350812103b225dc64c84870381017e009827d00b2017c82580551a41017e02f8059003a004c30c908d0f4e) (ReplayFast.packedGroup 6 0x2d846cb8a071bf20444654906318ba05b401580d1016e117c5b1846116be1b54046916a815f03cc0d7848707e60d440b680d1015e1bec0f780fa801f0aac230800e81eb09cc16140ad815a09dc078c0ad013a015c09180f0815b08f404ec0ad08c2043c04e80f51d3a000204ec11b01ea02b402b810f0206003404e80550391046e08e80ad0236040a08ec0f505c604440b6802b08be1b548b583e307b60fac3f8860f04fa425c118411b850a03d2087c461002103d60568055186e2bec57b8e16815b09dc05640c380aa316a056c057024602b413c80e6815b015c139803900aa137c1f98c290b5637842fe87db0f1608e41208dbb018604bc04480dd07560a7c3ab8a830e490276813817f0e3204bc079871b1fca0e0a02bc057045e015c04e846100222754081409d80ae027402a8d4a80af015c062809d00ae3cec05640eb80aa2fba056c05517d5015e13b805700aa027407580f5001a01d43868dbb015903d602a8d7d00aa01d43868dbb025e05fc38887091a6e03cc09287b101ea057c07cc0f91afd03ae02b809d05c63cec075800d00ea01543868dbb1b5a442c14c87f11b29015e04e80571e76017204ec10f013a08f201ac035135a16ec2608410821f027411780f7013a118402a8c3700720044087811b19120e4c831411b89fe37e4006814f1d7a4352087c055021b353429781028213118400e410388c2000204ec09d04ee042402a8b870206157c08741039736139c230801102062fba084c05502120edc2af81d68213118400880f102120034086810f941e2fb2086cbef148e290c01681fc821311840088bef1bf22fb42708103848e07f2078c055170d0016500800481771b247bc409d813a179405d40eb8b1a0fb4305842523b21b5c36880eb0b6e0394084810104c617545a840eb87da476436886d7084a163430592030bc204242e986f4817703dc17180bb001a1184008803900aa03ac0f6901d029e1c347ab8dbb02fe06046d68299056632a40de8d9881d7118400880e780aa317205dc0f705c60034810895100aa2a1460380bb18b606540e540bb88262a0c53f8a850a0e00b42578c4301760dca070cec922d61fc41f4872681b300445b18e231b3100162708004813b09dc04e8056818f015468a409d813a031602a8bde815b442c6d690351afd027602a80750e1a1c3c6dd87a71b5a0a643f8910f1afd0246350807b8b562c7403d87930866452203dd06f163901ae1d883b521e1017602a8c5880470174011801c80bb046c00e857d00ba01ac2f9803b004a055458c84310f9201ec3568e3f03761b641ed91d8811f117c36a877f03661852046c9cf1ce101ae00e806b0af227aa041c14902ee36da035c06b003a04342be816f07ca07840cf819d0c16080402f81d31e1a10c42cd406b821a01ac5ed829680d700740aa857d1bf2117c1b0806b02d63abc10083ce804715f4047810d02da079c1f2802280bb0174140805d003a008e08d857d011e008c77689bd1be637e40aa816d033e3a0c0f38cdd1ce23a9c113822504e2379c7e786e680f710c47cd811f1e1a055a02ec01100ba007422f86d50fe2273c154807b0efe1474041407b96ca01ea041c19d0af20d847388eea80f715e41b086d51d5e0fac8f0832480bb141402e406b83a23aba02ec01d0af227ac00e845900ba09ec00e845900ba15e40358eaf03a23f32035c01d08be37e40b582a9054e05542bc8361023608040df8f53086203f202fc2f90139017614b816f0402117c16281550af20d843f8897b07ba0bfc71c405989ce1384653403f807e35840a38c9c807f054c64a401d8022000600780010033355400ac0551a9d000600e800f0002005400c803f001a158c02a8d4b03123e7c0718bca807f09546a8402d8ac200b200cc01500320074000800f001a157c02a8af715f600b41408128805b0624270901b02a21f0c3e58dbb0ee200143a28fe10082022c2a185ef038a010c82d83ad078d006600a8001001e00746668d4903121ee438d8e972036031a00ac001001e00740168019002a01547f18d4a802b006400a823d005e11441718055221e1e946dd89b11912056c88787a51b7601544d88c8915fa157c2c689f501e610946eb801f0a063d52016c02d003a003c000827d003208bc01f80551a0100fe2d58de10f1636ec02a8bcb15ee2bec01c8203025e022411c824103260644795402d8122000200cc0f7050204a4048858d179a00e46a08b0505c6352400c8d5108aa05cc10c8591005a36ec3cb87b91b8a106c0c983a6805b19046a487050f1637646f0840501e6340c243802d03ea082200cc4e10d4205b4015811d0222322c1c184870f8e1014078878a802b023c011858d0236109c7ad801e8003003c00a80210032007400a8001001e00fc02a80591052352a02cc05504d62f2a01fc019002a0074000800f0152003402a84311052352c0e7847e8033163400c800107ca029c01f4019803a003c0008015004203d402a805f1a95005600a801d001e00040548829199a30e46a88561029e138480e8f430e1a276c0028c8b0bee058c4914015801e000400e8015003100fe08890a6803330e45e680a70072006407a8d508033018c645815d028500560078001003a30e407a8d511a9201140318c8b0b1a046c8eb817f00273eac3dc4001801e00740008013002a))) (q (q (ReplayFast.packedGroup 6 0x32aa02ec0031739015e0018ca280ab000c6c8405180062fa2021c0031a3d01060018c568077000c6c7403580063522017c00317e100b60018bae8053000c68b40278006340a010c003177d00560018d26801f000c615400d8006313a005c003187100260018a8c800b12ec0d08bdc8007043c230800900160aac011800d00e202a400280550076003c001802704be2d8c8b5802903b50036001827d0019000e005800f000a002402a811508622d8c01d8003021615dc26e84a70b363c3422f8d7922d5002e00280551a9e0054091800a802b001400a80091076003600280e68017000c028800580162c9c0058055001a0014086800904be01c42308023015201546658afd004e0b8c03a870d1b7610c48ed81db153a00dc6b78087191205fc278400d85c61184002805700010016507800b09be002402a80031afe2cbc59980750e1a1c4c6dd874305423dbc00681890ac601047f0808b008609d4002806d2276070c1d083311e55002e0108103001620ec004400b8042040c1398275006a00bc03280550016017453f8a830059019600482650006008421882f4806b0084061402f805e0032010c035004209f42308009004604b402bc45f001210c4001810b1d9245ac3f88eb91fda0d046bc823080530ecc3f8402188c2002401a8023001a00a4001845900ba008430c82c9016d00d6070802f80de0022014c0e30011001600180551ab9000e00284610012000c011812d002200a402a8d4f16c6015c054800f044645ac0858e93076a060a002c08900aa027400284610012000c0118071015200d40478b550c3200bc096802920d615742b18d95021647940c1403580aa000c57e84610012008c09680110052040c8b5810b08be35e40c1402f88c200240018023000a01c4054808900aa04b40088077005e186404e8b551ad2019421387d70aba158c11b8d9514ba2bc436a845f0d520d4c55b803480ef000c04780bf0251019602a8d691a96270c03b400580ae00141b1808900aa11840048003004600440548c3704ba18642b280b706ae000436a857712da0fe44a6400580aa001402bce9f001100be7708d4a800b000c23080110012023412e4003815e000c056818c80070154004800308c200447708d96800709d40578055000601c4004802f00ae01943868713001a378c0a79117000a283c409402f815e002405f80650019000e05780ad001a01541398009128a00a402784271dc234846b48b5516a62d3c1328075029a1c343898dbb0e8601042f581d50b4236542b181891fc2022c0e28003005d02be13a80ae816f273402a8c06815f09cc056809d08c2004413b800d00ba002c073805514fe2a0c0168a0f18b5002e612800b188502b60328008813b3b84004408f8c32445a046c4610012008c0068c37188617fc62e408980121184006806f0045015e03a8c42805f087c23d400981120024062808900ae01540468009055617cc230802f17d62754000402f8112015c01780550012023430c9117001a02742af8bed011e02b403c409d811a022402b861920d600ba047c13f011e282c5f5408f829237e42a740358aae155427d8034805f0024046808900ae186402a8b87011e2fac017855d013a003487982531a750276004856313aa2fb2017c00900aa023c5f5802f14922914046808900ae11840688bed20fe1ebc3a2828117ae036c1558bad015645548058b9a811f002402a8a49148a023c2af8e2317d9023e1408055001202dc5eb403589fa00d2004c461011a17cc04480570556000400484f308be031c76a809c8013023c02a80c7013a2a145408c59084a02bc044805700aa00e40468c19001217fc603921b1885031e0448057011a1864068827d018e08fc85640d18112015c155802f084a3a440268e2306220c8413491fc816f023404480570c3241fc3d38e971cb20462047c08f00ea02b638a8761011a022402b86191229023e0448057011e023204ec08900ae01540468c4d00ea1c346dd8eb3011f17cc007408d811a022402b8055021e360404780550076118406c852f001d023e0878089016e015a044c0ad0556043c2308001013a3a7405682ab021e11840008055013a02245c380750e1a36ec04740af88be1b548b582b90c2a0ecc4e78100813b02b402a809d015e0224825827d177902be05680af00aa02740448beb00aa02245c383b7138902be05780f105560422057c45f01e2015404e861905561004230810f08b202245c382c922d60f8c0b583c3053208b204ec089011b043c0754089821e118404e82ab011a02ac0448ded08c20aac00080af00aa317430c84670f4a36ec097817f0efd0226230809d0556043c0468001007202242338f850f49022602a861901120abc10787090f520342044c03900aa02246dd87a501a30f2c232408d813a043c007809d015e25ac20284870072043c23082ab00aa15e40468573014e034430c904b208e3694233829901e61e946dd812f02fe077c614815f02ea39e46da826081a325ac20284870ae602de07380af807208ca046c579013a25ac20284070072043c23082ab011a18648258b27208e168c8568da508ce0a6414d824301e61e943d78dbb025e05fc06e845f016e02bc77640b7821e118404e82ab00aa10040538459185207940ef82c5026639e2046c1af12d61014243805516ba) (ReplayFast.packedGroup 6 0x3a4a058c175022a00947fc875502ba10ec2ba836108562b2405d80b104be09ec07e908702fa457a05dc317034a3a4a058c1151ff21d540ae857506c210ac04284bb1e31012e054810d023e00247e6813c8093006c0248119171e2a6454b8c5d000b011400281150eaa3fe40ae8f0d01790126024801b09fe026422f80b10aea05d43aa8ff906c2060c0ae804b00c20a5a042c115004a3c3484381170b35018601284ff0172117c31e81632412373c16f822b0285012e3aa8ff902ba05d408a857506c210ac05c8b1904160fdc12f915d05f6005c01b804b0176470c2d0821700c24264243813f01862a04621864701ca1a846df817f0532021438d8e971cb24472061c175017b10ac2ba8b2b213a05a40a940bba2ba00dc05c811505f6097c1fb842b151e31643238f190bd212bc2e7909307a102c6024832e807300e464287b88133283c00d40499352288c086401b807a006c13b89210039006e00d80491832042422e81728093006c02780490132028c900801c81330264061845d18d2316c1398fc3237230ba04cc099034e02ec885871f0fa21d0c38d8e970e4606241558ac90856302c0be8991016213842b081332212150c0e28687074a049a05dc1190206044c0204099a2161c6c04c8a2308ba442c38f87d1031210ac05d80b1a2161c743cd818918b21cdc8048f3320ad02663c68119001203a406384a102ca13e44c58c97063e04140c38de1001d012600d804f009202f40588099183e117401c80ff0e3a1e6c6f285cf2012306205ec049003620a409481a7025602f46348c0d18ca10ac0a3871b1406316a0a3c3f30e6e0eec2fa89e4817b04a4095801b009220a405e817082670fcc7b340bda2161c7c3e8845d017a02ee2708561017502f613d80bc8253012400d80b184ea013c05840bd8ace1cda024c01b105200e406181190212031c7f0871b018603a400e401b803600f60c280108037053422e84b7029a006c024803d171e028c5c68b7d17022e2c0c481570ac202c40d3892e8163028c830843b15dd00f622e8115025230845308c1f183a13840588093007a02f413d8c0b02fa30540b582a9054e1ffc48d8186817b308408a8c110b5635940998c18816304a405882970172298452f80bc825304a4095814718ce303c634856109c205160a287ff038e1f0c0e2910907861a742c486f0828f04a408a8025085a051c6068589031607cc00f418b822a30bc2d58d6518b6121c58d8a02828f04a409581a7022a10b40a38c0b02fa062c2b08589131d062e0be8c0b08ba2a445478c3b188e0f244c484b5052e05ac6bc897b049a03f48af4147822a0094216845d211e16245948d650876125c253801f05c207e432386b10da20d62094c12918ce30fc6348561016202d40a88b0d18b904a608a842d016204a4632881302a2051c6178091090e3d7a0a3ca93152a051a094c0b1022a06240c5812904260644612818f1885064653a8a73028d04a60c4812920361f0c6dd87b9186d062e0c58c2d0312045462c818f8f721c6c3c687871639062e5478a91028f02e405ec115004a07cc17d80bd14360396216845d028e0fdc88a90d106be0b148e1846d01c902c605c8115004a058c0584049829a117400d8049171e2e345be8b8b0312158427081790f86406c1cd41798ee202ea024c2ab05c601220a6c14d04ee00720a6c01b01c7031c08c801d0186042407181890e361ee402040e98212038e74b901b0299006e564801a815715fc223818b1de9006e0718ded04ee02ac21881791fba006c01581150936128407484d881c7038c086411394061c6c3c68112831b35c40084185885606120c5c42d0b0906164c3801083070684637417788be1dfc36a8edf22d505d67fc87550896028a089cde1022505ce7e187050f16376420280f30f0d02ee05d854282e3013c04c416d82fe42820b4c5cf0e3a12bc848406789c2019a099c48716361ee2096c12d026504d64fd8f9681633f44040c0b902c6373c0588357026a43b431c81f91d760ef4040406b805602e403581611e29057e4e8877e82bb1b7422e846d00fa2ada0abcb8d04262e0a0a0c14102ad056e65a8fb91b31055e2a78791174105563dc805682a715ec36a87f123ce1a3a024c04902a5044e139800e813f388403c404984ae027c22e842f1b860de40258049022648420a9c09f085e09946e885e7054a484a0a6c275000d02067978080826b02e40b1835701620d3c191831d026904b60c0812c815f008c0574147885e0de2050c0a10219050e15981b4827737f400840e58f92039209cc023051104de28281e8826700f405f40a181d60284057412d831201b2095c18903023032034c17f03023a3c0814003800601a2093c0031071049600191388167000c059412180062dca003c003000d047e0018a88823b000c543411b80062a2a08cc00318c5043e0018b68821b000c5c441098006306a081c003181104060018b6a81f7000c30f40f1800615aa075c00317e9039e0018d2a81c3000c6c940dd8006367a06dc00319ed03660018d4081a3000c6a840c78006317a062c0031b35030e0018c60817f000c67a40b780062fca057c00317c102b60018d7a813b000c6c1408f80063612046c00319c5022e0018b348113000c59b4087800633ca03bc003193501be0018cae80db000c65640658006)) (q (ReplayFast.packedGroup 6 0x7b4041805c802b12940198005002a053c01780179f56442a00ac0b90312004c0f684e10ac203ac123800702c639d4079809e80274354017400f801a003c0018ee10312004c00a870d026100566dd912302a9004e0328fb90075003e0018f7d087612947338427022a003401980b90626016c06a813f0cae383c01b8f931fc1000600882750001003600180f700160044071400b9e76000a004c04500c500167f381051315000e01e800500e2000c004800d000600247fc875502ba10ec2ba836108560014038916b1d261fc475c80bb03420b1c49388e90172018454f802507de033c402813f006e3e4c0a94009800610ac564845d000a003c00581110b16420421d8f4f1eea121c24b84bd062e065c00a8ac9000a004c01f80790e1a002407c4013959201c41f986cf00ea1c3438980091bc6004c02c813700ce033428c4015a44e02d4039870d1f8632a409a8d98802735a46ca80531949002e005800308560014038801d000a01c40018ac9001e00540be800b022a009421585890026359400f9153002e033c8ae88051f890056005800308560014038801d000a000c005800f1592117403881150b12202c0098d650876125c25384bd096a03b48a68a6d0de1003e001842b001e04440b7805f146e002c13d8f4f1eea166c24b8014801f002c001800500e2003c18b8645097a004e2c492010146045478c400f8016000c564845d000a01c400d85891016480421d80a313de045484e8487092e12f4076920901a6004c007401b885601c400d801d81463e2200dc42b1592117401281150b12202c84e8d650876007c2438497002e12f48ae80ed241200741f3801b00e61c3400487ff1951007672480750e1a002463e8cbd13b6348a00dc15b19f5002e0018ac9000a0aac76c800b21b6006c17180091691006e6708d7f03ee35f2007cce11afe1eac6be40098f2e36ec22e908f0b1201146e282990c2618542e785d50dae10747f984af1e31000e0028071001e0024011801b0af20d8400e8df9035e0f8c00180730e2a1df414b80070a5e01c405381fb0daa45ac76483c30d3a0dfc1bd8d0912d225e406080f0803b0f8416e81768013006c007800500e2007422c82eb00e202a40fd8021000e049403987150efa45ac76483c30d3a0dfc6848009124900861fb8071027200c458c85771d920d8402686b0803b006c007800500e200744148296803b117c2b784f31d02128458c803107ee00743bf916b076a057c7558fe6803b05ec11081a90d65006e000800f800a01c4139801b0222048c05680750e1a1c4c6dd8de30f7205fc6898459013a00746fc85790dd601dc27381491d46003a00ec17f022202cc0db807680370014005808d015a01d4022870d1b763f846e29035011d002e091800480130b240be4005800a002475f800b001b1d5421d8efb146e1fc48b589270fc5002e006801b00160014004858b146e3afc22e842b027630fc5c78c31161e317200dc00b000a002400685f3146e04442158d651eea125c253859b002b12f404b8e9a801b00c400280090b1610ac0f98111003d002e0028ed9001300140088009001a006c0058d3d01c1002e1f1827d0af2002c05780d9005202b411f86d522d61fc418083c305321d6c15a400b82223a7401185791bf20054005801d1a7a010a00ec00700ba0084028814b0122121c26b84af1eda41c2005c45f004e002c01a401580460344017801503e200ea00dc009003334f4020400d84ee0032007c45f058a032c2a584d6801b09cc007801102320034004845f0082002e7e191b88013007400c8277000a002413a800701ea000c0638011023209cc00786a100f61224245811d02360aac8b987f70bde17b43b6880101f500260048011000a002c0508011023209cc00780411bc21e2c6dd8fc301be04ba005c1590222026c1eb81070fb244a2002c03d003600ac01c8049007200ac00d80b10016006c015803902ea29e453e8005189900e601589210056117400d800b18aa305c61a8c53031200e462087c50156314201cc00b182e314c0c4802b007230142768ac918a215840a240398016305c00d8c3518a600ac13d8c2702c60d5c876845d00fa205402f8081012a2e12015c01b0016023400680d90056000474e809d0072001c1e4815100960274003808d02a201dc0c084e70daa15dc22f808b01121fc430789cf05523fcc05d84fd1d5e12d447486e7015a37fc811804680970b2403f80688073012c000401b941e002c00d8277182e314c13a8ac904ee3154620818908ba31442b084e1203605e43e1401b8016006613b800c8017006c0c6801b0132002c01c804f02ea00e413e806b0032039c06d823f130a05fc0c0902700dd01ae13e80391a7a00d4021cdcb008501a60b0806b123900e601c804988e605d201cc45f04fa00e4075812116be10c42bb916b021635e40424039807209f4024802d00a2008402e88d11405012621881151d3a012c2bb91450091012e764839122d50126764916b0d8e274427e8e9280730a04035916a8017026400d8049009e05d4024809900360fcc08c81090236047400580410072040c0c08ffb0e6e261438d871d0b4e168c11d878d0f361014804907108fa13bc108843480730464005804103e2003c018832f017201a40b280388093026400d80490162012a05dcfbd0d32) (q (ReplayFast.packedGroup 4 0x140d8800700ea1c346dd903b00010016007800b001a001c0008005203a1c346dd805100ae06040084005800a003e005800d000e00047dc821d00b9002e00581b10016000427f800d000e003c80e870d1b763a4c0bf8051002340d4355400f8016001600080050005002e0008007001601d2006c00102ce000a005c70d1b7605b43dc4007800e0026001845b0001001e00180f700320002002c45f054600ea000c003146a000c006800f0002024c00281491e76021a002c001001a003c05f8005012600240d84005800204b4007800d0006021c770800a80030034008800f01b6000c2528033017200140438013005a000409f8e7501e63c22000c00f0362003400780030022036c01984a5000a021c009802d017e435427080730e1a000400380ef048d004e05c81151cea04fc009400f801a003c00a800f021e004406e8101001a000c252803301720014062814f203a1c543be801702fe006c00386a1082616dc2e185a1222a107c1a481b906f5006e05c816321da0e1406b4017801a003c00b80b7000600cc2528005018a41f480e4017801e004406e800d00063b84062814f002600560368fb900a9004e2528e670b420c4c00380c9083d003e00680710022000c0c4800f014a00540d3801b001604fc00b81408017002c009401b8312) (ReplayFast.packedGroup 0 0x2179400140018012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31084 : (runProg 6 (evenMask 217) (s31084,get4 s31084 0) p31084).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1.H2 := by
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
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
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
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
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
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
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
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
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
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
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z852 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z947 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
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
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1069 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1073 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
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
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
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
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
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
  have Z1307 := (m.sepC 25 (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1371 := (m.upC 26 0 [30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [30, 10] (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [27, 24] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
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
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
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
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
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
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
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
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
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
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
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
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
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
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4745 := (m.poolC true [7, 11, 49] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5895 := (m.poolC false [15] [24, 58] 1 0 (by decide))
  have Z5918 := (m.poolC false [34] [24, 58] 0 1 (by decide))
  have Z5919 := (m.poolC false [34] [24, 58] 1 0 (by decide))
  have Z5953 := (m.poolC false [3, 5] [24] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [58] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5965 := (m.poolC false [3, 12] [24] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [58] 0 1 (by decide))
  have Z5969 := (m.poolC false [3, 15] [24] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5971 := (m.poolC false [3, 15] [58] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [58] 0 1 (by decide))
  have Z5973 := (m.poolC false [3, 17] [24] 0 0 (by decide))
  have Z5975 := (m.poolC false [3, 17] [58] 0 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [58] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5993 := (m.poolC false [3, 34] [24] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [58] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5997 := (m.poolC false [3, 39] [24] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 39] [58] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6009 := (m.poolC false [3, 46] [24] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6045 := (m.poolC false [5, 17] [24] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [58] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6053 := (m.poolC false [5, 23] [24] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [58] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6061 := (m.poolC false [5, 33] [24] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [58] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6065 := (m.poolC false [5, 34] [24] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [58] 0 0 (by decide))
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
  have Z6233 := (m.poolC false [12, 15] [24] 0 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [24] 1 0 (by decide))
  have Z6235 := (m.poolC false [12, 15] [58] 0 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6257 := (m.poolC false [12, 34] [24] 0 0 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6261 := (m.poolC false [12, 39] [24] 0 0 (by decide))
  have Z6293 := (m.poolC false [15, 17] [24] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6295 := (m.poolC false [15, 17] [58] 0 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [58] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [24] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 29] [24] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [24] 0 0 (by decide))
  have Z6315 := (m.poolC false [15, 34] [58] 0 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6317 := (m.poolC false [15, 39] [24] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 45] [24] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 46] [58] 0 1 (by decide))
  have Z6337 := (m.poolC false [15, 53] [24] 0 0 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6339 := (m.poolC false [15, 53] [58] 0 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 33] [24] 0 0 (by decide))
  have Z6363 := (m.poolC false [17, 33] [58] 0 0 (by decide))
  have Z6365 := (m.poolC false [17, 34] [24] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6367 := (m.poolC false [17, 34] [58] 0 0 (by decide))
  have Z6369 := (m.poolC false [17, 39] [24] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [58] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 53] [58] 0 1 (by decide))
  have Z6449 := (m.poolC false [23, 29] [24] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6451 := (m.poolC false [23, 29] [58] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6457 := (m.poolC false [23, 34] [24] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6459 := (m.poolC false [23, 34] [58] 0 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6461 := (m.poolC false [23, 39] [24] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6463 := (m.poolC false [23, 39] [58] 0 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6473 := (m.poolC false [23, 46] [24] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6493 := (m.poolC false [29, 33] [24] 0 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [58] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6497 := (m.poolC false [29, 34] [24] 0 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6501 := (m.poolC false [29, 39] [24] 0 0 (by decide))
  have Z6502 := (m.poolC false [29, 39] [24] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 39] [58] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 39] [58] 0 1 (by decide))
  have Z6513 := (m.poolC false [29, 46] [24] 0 0 (by decide))
  have Z6515 := (m.poolC false [29, 46] [58] 0 0 (by decide))
  have Z6521 := (m.poolC false [29, 53] [24] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6523 := (m.poolC false [29, 53] [58] 0 0 (by decide))
  have Z6533 := (m.poolC false [33, 34] [24] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [58] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6545 := (m.poolC false [33, 45] [24] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 45] [58] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 45] [58] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 39] [24] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6577 := (m.poolC false [34, 45] [24] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 45] [58] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6581 := (m.poolC false [34, 46] [24] 0 0 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6589 := (m.poolC false [34, 53] [24] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 53] [58] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6617 := (m.poolC false [39, 53] [24] 0 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6619 := (m.poolC false [39, 53] [58] 0 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6656 := (m.poolC false [45, 46] [58] 0 1 (by decide))
  have Z6663 := (m.poolC false [45, 53] [58] 0 0 (by decide))
  have Z6680 := (m.poolC false [46, 53] [58] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  intro h2 h7 h8 h36 h38 h39 h55 h71 h74 h85 h86 h99 h108 h116 h119 h128
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u7 := posOk (f:=f) (i:=7) ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mpr h7)
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u71 := negOk (f:=f) (i:=71) (fun eq => h71 ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u21 := (R u85 Z1042 85)
  have u22 := (R u86 Z1095 86)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u52 := (R u116 Z2647 116)
  have u117 := (R u119 (R u101 (R u85 Z2742 85) 101) 119)
  have u120 := (R u128 (R u119 (R u116 Z2890 116) 119) 128)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u128 (R u116 (R u108 Z3095 108) 116) 128)
  have u64 := (R u128 Z3264 128)
  have u5 := (R u37 (R u7 (R u1 Z207 1) 7) 37)
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have good : Claims4 f s31084 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3828,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R (R Z904 u2 2) u22 22),Z5601,(R (R Z904 u2 2) u22 22),(R (R Z904 u2 2) u22 22)⟩,⟨Z1712,Z6920,Z1712,Z1712⟩,(R (R Z2778 u22 22) u38 38)⟩,⟨⟨(R u86 Z293 86),Z4168,(R u86 Z293 86),(R u86 Z293 86)⟩,⟨(R u86 (R u85 Z1129 85) 86),(R Z6066 u99 99),(R u86 (R u85 Z1129 85) 86),(R u86 (R u85 Z1129 85) 86)⟩,⟨(R u57 Z2074 57),Z7315,(R u57 Z2074 57),(R u57 Z2074 57)⟩,(R (R (R Z3077 u44 44) u52 52) u64 64)⟩,⟨⟨(R u74 Z592 74),Z4688,(R u74 Z592 74),(R u74 Z592 74)⟩,⟨(R u27 Z1364 27),Z6462,(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨(R u101 Z2320 101),(R Z7503 u99 99),(R u101 Z2320 101),(R u101 Z2320 101)⟩,Z3339⟩,⟨⟨(R u7 Z726 7),(R Z4999 u124 124),(R u7 Z726 7),(R u7 Z726 7)⟩,⟨(R u86 Z1528 86),Z6719,(R u86 Z1528 86),(R u86 Z1528 86)⟩,⟨(R u128 (R u108 Z2473 108) 128),(R Z7738 u99 99),(R u128 (R u108 Z2473 108) 128),(R u128 (R u108 Z2473 108) 128)⟩,Z3614⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3863,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u27 Z947 27),(R Z5918 u99 99),(R u27 Z947 27),(R u27 Z947 27)⟩,⟨(R u116 Z1856 116),Z6943,(R u116 Z1856 116),(R u116 Z1856 116)⟩,(R u57 Z2915 57)⟩,⟨⟨Z399,(R Z4384 u36 36),Z399,Z399⟩,⟨(R u119 (R u85 Z1178 85) 119),Z6246,(R u119 (R u85 Z1178 85) 119),(R u119 (R u85 Z1178 85) 119)⟩,⟨(R u108 (R u74 Z2156 74) 108),Z7359,(R u108 (R u74 Z2156 74) 108),(R u108 (R u74 Z2156 74) 108)⟩,Z3178⟩,⟨⟨Z618,(R Z4761 u8 8),Z618,Z618⟩,⟨(R u91 Z1391 91),Z6503,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2375,(R Z7533 u99 99),Z2375,Z2375⟩,Z3388⟩,⟨⟨Z763,Z5087,Z763,Z763⟩,⟨(R u27 Z1558 27),Z6774,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2541,Z7834,Z2541,Z2541⟩,Z3663⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z3980 u8 8),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1003,Z5982,Z1003,Z1003⟩,⟨(R u101 Z1898 101),Z6982,(R u101 Z1898 101),(R u101 Z1898 101)⟩,(R u121 Z2942 121)⟩,⟨⟨(R u74 Z488 74),Z4488,(R u74 Z488 74),(R u74 Z488 74)⟩,⟨(R u86 Z1230 86),(R Z6316 u99 99),(R u86 Z1230 86),(R u86 Z1230 86)⟩,⟨(R u108 Z2251 108),Z7405,(R u108 Z2251 108),(R u108 Z2251 108)⟩,Z3201⟩,⟨⟨Z673,(R (R Z4822 u8 8) u120 120),Z673,Z673⟩,⟨(R u91 Z1425 91),Z6550,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R Z2404 u39 39),Z7644,(R Z2404 u39 39),(R Z2404 u39 39)⟩,Z3470⟩,⟨⟨Z796,Z5158,Z796,Z796⟩,⟨(R u91 Z1598 91),Z6800,(R u91 Z1598 91),(R u91 Z1598 91)⟩,(R u116 Z2580 116),Z3724⟩⟩,⟨⟨⟨Z185,(R Z4048 u8 8),Z185,Z185⟩,⟨Z1032,Z6044,Z1032,Z1032⟩,⟨Z2011,Z7011,Z2011,Z2011⟩,(R u121 Z2977 121)⟩,⟨⟨(R u27 Z531 27),(R (R Z4576 u36 36) u120 120),(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z6369,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u37 Z2278 37),(R Z7444 u99 99),(R u37 Z2278 37),(R u37 Z2278 37)⟩,(R u128 Z3294 128)⟩,⟨⟨(R u74 Z702 74),(R (R (R Z4865 u8 8) u36 36) u124 124),(R u74 Z702 74),(R u74 Z702 74)⟩,⟨Z1496,(R Z6591 u99 99),Z1496,Z1496⟩,⟨Z2439,Z7691,Z2439,Z2439⟩,Z3550⟩,⟨⟨Z826,Z5236,Z826,Z826⟩,⟨Z1646,Z6840,Z1646,Z1646⟩,(R (R (R u116 Z2694 116) u120 120) u124 124),Z3776⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3833,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u86 Z910 86),(R (R Z5647 u120 120) u124 124),(R u86 Z910 86),(R u86 Z910 86)⟩,⟨Z1752,Z6924,Z1752,Z1752⟩,(R (R Z2800 u117 117) u120 120)⟩,⟨⟨(R (R (R u7 (R Z323 u5 5) 7) u8 8) u39 39),Z4208,(R (R (R u7 (R Z323 u5 5) 7) u8 8) u39 39),(R (R (R u7 (R Z323 u5 5) 7) u8 8) u39 39)⟩,⟨(R u86 Z1133 86),Z6070,(R u86 Z1133 86),(R u86 Z1133 86)⟩,⟨Z2122,(R Z7334 u99 99),Z2122,Z2122⟩,(R u57 Z3112 57)⟩,⟨⟨(R u108 Z598 108),(R (R Z4712 u120 120) u124 124),(R u108 Z598 108),(R u108 Z598 108)⟩,⟨(R u27 Z1377 27),Z6472,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2335,Z7509,Z2335,Z2335⟩,Z3353⟩,⟨⟨(R u7 Z733 7),Z5062,(R u7 Z733 7),(R u7 Z733 7)⟩,⟨(R u86 Z1537 86),Z6723,(R u86 Z1537 86),(R u86 Z1537 86)⟩,⟨(R u128 (R u108 Z2478 108) 128),Z7754,(R u128 (R u108 Z2478 108) 128),(R u128 (R u108 Z2478 108) 128)⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3873,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u91 Z971 91),Z5955,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u116 Z1860 116),(R Z6950 u99 99),(R u116 Z1860 116),(R u116 Z1860 116)⟩,(R u57 Z2926 57)⟩,⟨⟨(R Z403 u71 71),Z4424,(R Z403 u71 71),(R Z403 u71 71)⟩,⟨(R u119 (R u85 Z1189 85) 119),Z6261,(R u119 (R u85 Z1189 85) 119),(R u119 (R u85 Z1189 85) 119)⟩,⟨Z2160,(R Z7367 u99 99),Z2160,Z2160⟩,Z3183⟩,⟨⟨(R Z640 u5 5),(R Z4771 u8 8),(R Z640 u5 5),(R Z640 u5 5)⟩,⟨(R u27 Z1395 27),Z6521,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2379,Z7541,Z2379,Z2379⟩,Z3433⟩,⟨⟨(R Z774 u71 71),Z5115,(R Z774 u71 71),(R Z774 u71 71)⟩,⟨(R u27 Z1566 27),Z6782,(R u27 Z1566 27),(R u27 Z1566 27)⟩,Z2559,Z3691⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4000 u8 8),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1013 u52 52),(R Z5996 u99 99),(R Z1013 u52 52),(R Z1013 u52 52)⟩,⟨(R u101 Z1934 101),Z6987,(R u101 Z1934 101),(R u101 Z1934 101)⟩,Z2946⟩,⟨⟨(R u74 Z501 74),Z4512,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R u86 Z1238 86),Z6326,(R u86 Z1238 86),(R u86 Z1238 86)⟩,⟨(R u108 Z2258 108),Z7424,(R u108 Z2258 108),(R u108 Z2258 108)⟩,Z3211⟩,⟨⟨Z680,(R (R Z4834 u8 8) u120 120),Z680,Z680⟩,⟨Z1447,(R Z6569 u99 99),Z1447,Z1447⟩,⟨Z2418,(R Z7652 u99 99),Z2418,Z2418⟩,Z3489⟩,⟨⟨Z806,Z5164,Z806,Z806⟩,⟨Z1620,Z6819,Z1620,Z1620⟩,Z2586,Z3747⟩⟩,⟨⟨⟨Z190,Z4100,Z190,Z190⟩,⟨Z1036,Z6048,Z1036,Z1036⟩,⟨(R (R (R Z2035 u8 8) u38 38) u39 39),Z7028,(R (R (R Z2035 u8 8) u38 38) u39 39),(R (R (R Z2035 u8 8) u38 38) u39 39)⟩,(R u121 Z2981 121)⟩,⟨⟨(R u91 Z554 91),Z4596,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1329,Z6390,Z1329,Z1329⟩,⟨(R u37 Z2287 37),Z7450,(R u37 Z2287 37),(R u37 Z2287 37)⟩,(R u128 (R (R Z3312 u120 120) u124 124) 128)⟩,⟨⟨Z706,(R (R Z4886 u8 8) u124 124),Z706,Z706⟩,⟨Z1504,Z6610,Z1504,Z1504⟩,⟨(R (R Z2458 u44 44) u64 64),(R Z7699 u99 99),(R (R Z2458 u44 44) u64 64),(R (R Z2458 u44 44) u64 64)⟩,Z3570⟩,⟨⟨Z830,(R Z5310 u124 124),Z830,Z830⟩,⟨(R u128 Z1650 128),(R Z6848 u99 99),(R u128 Z1650 128),(R u128 Z1650 128)⟩,(R (R (R u116 Z2698 116) u120 120) u124 124),Z3787⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3841,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u86 Z922 86),(R Z5689 u120 120),(R u86 Z922 86),(R u86 Z922 86)⟩,⟨Z1761,Z6932,Z1761,Z1761⟩,(R (R u119 (R Z2854 u117 117) 119) u120 120)⟩,⟨⟨Z391,(R Z4240 u120 120),Z391,Z391⟩,⟨(R u86 Z1138 86),Z6080,(R u86 Z1138 86),(R u86 Z1138 86)⟩,⟨(R (R Z2143 u10 10) u44 44),Z7345,(R (R Z2143 u10 10) u44 44),(R (R Z2143 u10 10) u44 44)⟩,(R u121 Z3132 121)⟩,⟨⟨(R u108 (R u74 Z604 74) 108),(R Z4745 u8 8),(R u108 (R u74 Z604 74) 108),(R u108 (R u74 Z604 74) 108)⟩,⟨(R u91 Z1382 91),Z6493,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2348,Z7517,Z2348,Z2348⟩,Z3375⟩,⟨⟨(R u7 Z742 7),(R Z5069 u120 120),(R u7 Z742 7),(R u7 Z742 7)⟩,⟨(R u86 Z1541 86),Z6764,(R u86 Z1541 86),(R u86 Z1541 86)⟩,⟨Z2488,(R Z7771 u99 99),Z2488,Z2488⟩,Z3637⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z3879,(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,⟨(R u91 Z980 91),Z5968,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u116 (R u108 Z1864 108) 116),Z6956,(R u116 (R u108 Z1864 108) 116),(R u116 (R u108 Z1864 108) 116)⟩,(R u121 Z2932 121)⟩,⟨⟨(R u1 Z417 1),Z4448,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨Z1210,Z6296,Z1210,Z1210⟩,⟨Z2181,Z7383,Z2181,Z2181⟩,(R u128 Z3188 128)⟩,⟨⟨Z647,(R (R Z4780 u8 8) u120 120),Z647,Z647⟩,⟨(R u27 Z1400 27),(R Z6534 u99 99),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2383,Z7558,Z2383,Z2383⟩,Z3443⟩,⟨⟨Z778,Z5125,Z778,Z778⟩,⟨(R u91 Z1580 91),Z6787,(R u91 Z1580 91),(R u91 Z1580 91)⟩,(R Z2563 u52 52),Z3708⟩⟩,⟨⟨⟨Z149,(R Z4016 u8 8),Z149,Z149⟩,⟨Z1021,Z6000,Z1021,Z1021⟩,⟨(R u101 Z1938 101),Z6995,(R u101 Z1938 101),(R u101 Z1938 101)⟩,(R u57 Z2950 57)⟩,⟨⟨(R u74 Z507 74),(R Z4539 u120 120),(R u74 Z507 74),(R u74 Z507 74)⟩,⟨(R Z1252 u120 120),Z6339,(R Z1252 u120 120),(R Z1252 u120 120)⟩,⟨(R u108 Z2267 108),Z7429,(R u108 Z2267 108),(R u108 Z2267 108)⟩,(R u128 (R u119 Z3239 119) 128)⟩,⟨⟨Z687,(R Z4852 u8 8),Z687,Z687⟩,⟨(R Z1472 u21 21),(R Z6578 u99 99),(R Z1472 u21 21),(R Z1472 u21 21)⟩,⟨Z2429,Z7661,Z2429,Z2429⟩,Z3510⟩,⟨⟨Z817,Z5177,Z817,Z817⟩,⟨(R Z1631 u64 64),Z6824,(R Z1631 u64 64),(R Z1631 u64 64)⟩,(R (R Z2616 u52 52) u55 55),Z3754⟩⟩,⟨⟨⟨Z247,Z4136,Z247,Z247⟩,⟨(R (R u85 (R Z1094 u69 69) 85) u117 117),Z6056,(R (R u85 (R Z1094 u69 69) 85) u117 117),(R (R u85 (R Z1094 u69 69) 85) u117 117)⟩,⟨(R Z2058 u120 120),Z7297,(R Z2058 u120 120),(R Z2058 u120 120)⟩,(R u57 (R u27 Z3012 27) 57)⟩,⟨⟨Z560,Z4632,Z560,Z560⟩,⟨(R u74 Z1345 74),Z6451,(R u74 Z1345 74),(R u74 Z1345 74)⟩,⟨(R u37 Z2296 37),(R Z7458 u99 99),(R u37 Z2296 37),(R u37 Z2296 37)⟩,(R u128 (R (R Z3316 u120 120) u124 124) 128)⟩,⟨⟨(R u74 Z710 74),(R (R Z4891 u8 8) u124 124),(R u74 Z710 74),(R u74 Z710 74)⟩,⟨Z1512,Z6619,Z1512,Z1512⟩,⟨(R u128 Z2464 128),Z7707,(R u128 Z2464 128),(R u128 Z2464 128)⟩,Z3577⟩,⟨⟨(R u65 Z859 65),Z5350,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1659,Z6857,Z1659,Z1659⟩,(R (R Z2722 u21 21) u55 55),Z3805⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3859,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u86 Z928 86),Z5736,(R u86 Z928 86),(R u86 Z928 86)⟩,⟨(R (R Z1787 u36 36) u39 39),(R Z6937 u99 99),(R (R Z1787 u36 36) u39 39),(R (R Z1787 u36 36) u39 39)⟩,Z2875⟩,⟨⟨Z395,Z4292,Z395,Z395⟩,⟨Z1148,Z6092,Z1148,Z1148⟩,⟨Z2148,(R Z7353 u99 99),Z2148,Z2148⟩,(R u121 Z3150 121)⟩,⟨⟨Z608,(R Z4755 u8 8),Z608,Z608⟩,⟨(R u91 Z1387 91),(R Z6497 u99 99),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R Z2354 u38 38),Z7525,(R Z2354 u38 38),(R Z2354 u38 38)⟩,Z3382⟩,⟨⟨Z753,Z5079,Z753,Z753⟩,⟨(R u86 Z1546 86),Z6769,(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨(R u57 Z2499 57),(R Z7788 u99 99),(R u57 Z2499 57),(R u57 Z2499 57)⟩,Z3644⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3884,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z992,Z5972,Z992,Z992⟩,⟨(R u101 Z1890 101),Z6974,(R u101 Z1890 101),(R u101 Z1890 101)⟩,(R u121 Z2936 121)⟩,⟨⟨(R u74 (R u65 Z437 65) 74),Z4464,(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,⟨(R (R Z1225 u8 8) u22 22),Z6310,(R (R Z1225 u8 8) u22 22),(R (R Z1225 u8 8) u22 22)⟩,⟨(R u108 Z2197 108),Z7400,(R u108 Z2197 108),(R u108 Z2197 108)⟩,(R u128 Z3197 128)⟩,⟨⟨(R Z668 u69 69),(R Z4788 u8 8),(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u27 Z1404 27),Z6545,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2392,Z7637,Z2392,Z2392⟩,Z3456⟩,⟨⟨Z787,(R Z5135 u124 124),Z787,Z787⟩,⟨(R u91 Z1591 91),Z6795,(R u91 Z1591 91),(R u91 Z1591 91)⟩,(R u116 Z2571 116),Z3718⟩⟩,⟨⟨⟨(R (R (R Z167 u2 2) u8 8) u36 36),(R Z4032 u8 8),(R (R (R Z167 u2 2) u8 8) u36 36),(R (R (R Z167 u2 2) u8 8) u36 36)⟩,⟨(R u116 Z1028 116),Z6020,(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨Z1957,(R Z7003 u99 99),Z1957,Z1957⟩,(R u57 Z2954 57)⟩,⟨⟨(R u74 Z511 74),(R Z4560 u36 36),(R u74 Z511 74),(R u74 Z511 74)⟩,⟨(R u57 (R u27 Z1269 27) 57),Z6363,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R (R u108 Z2273 108) u124 124),Z7436,(R (R u108 Z2273 108) u124 124),(R (R u108 Z2273 108) u124 124)⟩,(R u128 Z3247 128)⟩,⟨⟨(R u74 Z698 74),(R Z4857 u8 8),(R u74 Z698 74),(R u74 Z698 74)⟩,⟨(R u85 Z1482 85),(R Z6582 u99 99),(R u85 Z1482 85),(R u85 Z1482 85)⟩,⟨Z2433,Z7675,Z2433,Z2433⟩,Z3543⟩,⟨⟨Z822,(R Z5189 u120 120),Z822,Z822⟩,⟨(R u128 Z1641 128),Z6831,(R u128 Z1641 128),(R u128 Z1641 128)⟩,(R u116 Z2676 116),Z3759⟩⟩,⟨⟨⟨(R (R (R (R Z272 u2 2) u5 5) u22 22) u38 38),(R Z4152 u36 36),(R (R (R (R Z272 u2 2) u5 5) u22 22) u38 38),(R (R (R (R Z272 u2 2) u5 5) u22 22) u38 38)⟩,⟨(R u86 (R u85 Z1125 85) 86),Z6062,(R u86 (R u85 Z1125 85) 86),(R u86 (R u85 Z1125 85) 86)⟩,⟨(R Z2062 u120 120),Z7304,(R Z2062 u120 120),(R Z2062 u120 120)⟩,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨(R (R Z587 u10 10) u44 44),(R Z4660 u120 120),(R (R Z587 u10 10) u44 44),(R (R Z587 u10 10) u44 44)⟩,⟨(R u74 Z1352 74),(R Z6458 u99 99),(R u74 Z1352 74),(R u74 Z1352 74)⟩,⟨(R u101 Z2311 101),Z7476,(R u101 Z2311 101),(R u101 Z2311 101)⟩,Z3322⟩,⟨⟨(R u74 Z715 74),(R (R Z4902 u8 8) u124 124),(R u74 Z715 74),(R u74 Z715 74)⟩,⟨(R Z1521 u22 22),Z6680,(R Z1521 u22 22),(R Z1521 u22 22)⟩,⟨(R u108 Z2468 108),Z7724,(R u108 Z2468 108),(R u108 Z2468 108)⟩,Z3595⟩,⟨⟨(R u85 (R u65 Z875 65) 85),(R Z5413 u120 120),(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨(R u37 (R u1 Z1678 1) 37),Z6871,(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,Z2758,Z3816⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3829,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R (R Z906 u2 2) u22 22),Z5602,(R (R Z906 u2 2) u22 22),(R (R Z906 u2 2) u22 22)⟩,⟨(R (R Z1733 u36 36) u38 38),Z6921,(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,(R (R Z2779 u22 22) u38 38)⟩,⟨⟨(R Z295 u69 69),(R Z4176 u120 120),(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R u86 (R u85 Z1130 85) 86),(R Z6067 u99 99),(R u86 (R u85 Z1130 85) 86),(R u86 (R u85 Z1130 85) 86)⟩,⟨(R u121 Z2093 121),Z7317,(R u121 Z2093 121),(R u121 Z2093 121)⟩,Z3105⟩,⟨⟨(R u74 Z593 74),(R Z4696 u120 120),(R u74 Z593 74),(R u74 Z593 74)⟩,⟨(R u27 Z1365 27),Z6463,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R u101 Z2322 101),Z7504,(R u101 Z2322 101),(R u101 Z2322 101)⟩,Z3341⟩,⟨⟨Z728,(R Z5054 u124 124),Z728,Z728⟩,⟨Z1529,Z6720,Z1529,Z1529⟩,⟨(R u108 Z2474 108),Z7742,(R u108 Z2474 108),(R u108 Z2474 108)⟩,Z3615⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3864,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u27 Z954 27),(R Z5919 u99 99),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1857,Z6947,Z1857,Z1857⟩,(R u57 Z2917 57)⟩,⟨⟨(R Z400 u71 71),Z4400,(R Z400 u71 71),(R Z400 u71 71)⟩,⟨(R u119 Z1181 119),Z6254,(R u119 Z1181 119),(R u119 Z1181 119)⟩,⟨(R u108 Z2157 108),(R Z7362 u99 99),(R u108 Z2157 108),(R u108 Z2157 108)⟩,(R Z3179 u64 64)⟩,⟨⟨Z619,(R (R Z4764 u8 8) u120 120),Z619,Z619⟩,⟨(R u91 Z1392 91),Z6504,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2376,(R Z7534 u99 99),Z2376,Z2376⟩,Z3390⟩,⟨⟨Z766,Z5106,Z766,Z766⟩,⟨(R u27 Z1559 27),Z6776,(R u27 Z1559 27),(R u27 Z1559 27)⟩,Z2547,Z3670⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z3984 u8 8),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1006,(R Z5993 u99 99),Z1006,Z1006⟩,⟨(R (R u101 (R Z1904 u69 69) 101) u117 117),(R Z6983 u99 99),(R (R u101 (R Z1904 u69 69) 101) u117 117),(R (R u101 (R Z1904 u69 69) 101) u117 117)⟩,(R u121 Z2943 121)⟩,⟨⟨(R u74 Z497 74),Z4492,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨Z1232,Z6317,Z1232,Z1232⟩,⟨(R u108 Z2253 108),Z7406,(R u108 Z2253 108),(R u108 Z2253 108)⟩,Z3203⟩,⟨⟨Z674,(R Z4827 u8 8),Z674,Z674⟩,⟨(R u91 Z1426 91),Z6552,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R Z2406 u39 39),Z7646,(R Z2406 u39 39),(R Z2406 u39 39)⟩,Z3472⟩,⟨⟨(R Z799 u8 8),Z5159,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨Z1606,Z6801,Z1606,Z1606⟩,(R u116 Z2581 116),Z3742⟩⟩,⟨⟨⟨Z186,Z4052,Z186,Z186⟩,⟨(R u116 Z1033 116),Z6045,(R u116 Z1033 116),(R u116 Z1033 116)⟩,⟨(R (R (R Z2032 u36 36) u38 38) u39 39),Z7013,(R (R (R Z2032 u36 36) u38 38) u39 39),(R (R (R Z2032 u36 36) u38 38) u39 39)⟩,(R u121 Z2978 121)⟩,⟨⟨(R u91 Z544 91),(R (R Z4580 u36 36) u124 124),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z6370,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u37 Z2281 37),Z7445,(R u37 Z2281 37),(R u37 Z2281 37)⟩,(R u128 Z3300 128)⟩,⟨⟨(R u74 Z703 74),(R (R Z4879 u8 8) u120 120),(R u74 Z703 74),(R u74 Z703 74)⟩,⟨Z1500,(R Z6592 u99 99),Z1500,Z1500⟩,⟨Z2444,Z7692,Z2444,Z2444⟩,Z3551⟩,⟨⟨Z827,(R Z5244 u124 124),Z827,Z827⟩,⟨(R u128 Z1647 128),Z6842,(R u128 Z1647 128),(R u128 Z1647 128)⟩,(R (R (R u116 Z2695 116) u120 120) u124 124),Z3780⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u5 5),Z3835,(R (R (R u1 Z18 1) u2 2) u5 5),(R (R (R u1 Z18 1) u2 2) u5 5)⟩,⟨(R u86 Z914 86),(R Z5648 u120 120),(R u86 Z914 86),(R u86 Z914 86)⟩,⟨Z1755,Z6926,Z1755,Z1755⟩,(R u119 Z2849 119)⟩,⟨⟨(R (R (R u7 (R Z324 u5 5) 7) u8 8) u39 39),(R Z4216 u36 36),(R (R (R u7 (R Z324 u5 5) 7) u8 8) u39 39),(R (R (R u7 (R Z324 u5 5) 7) u8 8) u39 39)⟩,⟨(R u86 Z1135 86),Z6071,(R u86 Z1135 86),(R u86 Z1135 86)⟩,⟨Z2134,Z7335,Z2134,Z2134⟩,(R u57 Z3116 57)⟩,⟨⟨(R u108 Z600 108),(R Z4716 u120 120),(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R u91 Z1378 91),Z6473,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2341,Z7512,Z2341,Z2341⟩,Z3359⟩,⟨⟨(R u7 Z735 7),Z5064,(R u7 Z735 7),(R u7 Z735 7)⟩,⟨Z1538,Z6725,Z1538,Z1538⟩,⟨(R u108 Z2479 108),Z7756,(R u108 Z2479 108),(R u108 Z2479 108)⟩,Z3632⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z3874,(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,⟨(R u91 Z973 91),Z5956,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u116 (R u108 Z1861 108) 116),Z6951,(R u116 (R u108 Z1861 108) 116),(R u116 (R u108 Z1861 108) 116)⟩,(R u57 Z2929 57)⟩,⟨⟨(R Z404 u71 71),Z4428,(R Z404 u71 71),(R Z404 u71 71)⟩,⟨Z1201,Z6293,Z1201,Z1201⟩,⟨(R u74 Z2161 74),Z7371,(R u74 Z2161 74),(R u74 Z2161 74)⟩,(R Z3184 u64 64)⟩,⟨⟨(R Z642 u5 5),(R Z4772 u8 8),(R Z642 u5 5),(R Z642 u5 5)⟩,⟨(R u27 Z1397 27),Z6522,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2380,Z7543,Z2380,Z2380⟩,Z3437⟩,⟨⟨(R Z775 u71 71),Z5120,(R Z775 u71 71),(R Z775 u71 71)⟩,⟨(R u27 Z1570 27),Z6783,(R u27 Z1570 27),(R u27 Z1570 27)⟩,Z2560,Z3692⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4004 u8 8),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1014 u52 52),Z5997,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨(R u101 Z1935 101),Z6989,(R u101 Z1935 101),(R u101 Z1935 101)⟩,(R u57 Z2947 57)⟩,⟨⟨(R u74 Z504 74),(R Z4516 u36 36),(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R u86 Z1239 86),Z6332,(R u86 Z1239 86),(R u86 Z1239 86)⟩,⟨(R u108 Z2260 108),(R Z7425 u99 99),(R u108 Z2260 108),(R u108 Z2260 108)⟩,(R (R Z3233 u55 55) u64 64)⟩,⟨⟨Z681,(R Z4838 u8 8),Z681,Z681⟩,⟨Z1450,(R Z6570 u99 99),Z1450,Z1450⟩,⟨Z2420,(R Z7654 u99 99),Z2420,Z2420⟩,Z3491⟩,⟨⟨Z811,Z5165,Z811,Z811⟩,⟨(R Z1628 u64 64),(R Z6820 u99 99),(R Z1628 u64 64),(R Z1628 u64 64)⟩,Z2587,Z3749⟩⟩,⟨⟨⟨Z191,(R Z4108 u120 120),Z191,Z191⟩,⟨(R u86 (R u85 Z1069 85) 86),Z6053,(R u86 (R u85 Z1069 85) 86),(R u86 (R u85 Z1069 85) 86)⟩,⟨Z2046,Z7293,Z2046,Z2046⟩,(R u121 Z2982 121)⟩,⟨⟨(R u91 Z555 91),Z4604,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R Z1330 u10 10),Z6392,(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨(R u37 Z2290 37),(R Z7453 u99 99),(R u37 Z2290 37),(R u37 Z2290 37)⟩,(R u128 (R Z3313 u124 124) 128)⟩,⟨⟨Z707,(R Z4887 u8 8),Z707,Z707⟩,⟨Z1506,Z6612,Z1506,Z1506⟩,⟨(R (R Z2460 u44 44) u64 64),(R Z7700 u99 99),(R (R Z2460 u44 44) u64 64),(R (R Z2460 u44 44) u64 64)⟩,Z3572⟩,⟨⟨(R u1 Z833 1),Z5340,(R u1 Z833 1),(R u1 Z833 1)⟩,⟨(R u128 Z1651 128),(R Z6850 u99 99),(R u128 Z1651 128),(R u128 Z1651 128)⟩,(R (R (R u116 Z2699 116) u120 120) u124 124),Z3789⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3843,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z924,Z5691,Z924,Z924⟩,⟨Z1762,Z6934,Z1762,Z1762⟩,(R (R u119 (R Z2855 u117 117) 119) u120 120)⟩,⟨⟨Z392,(R Z4276 u36 36),Z392,Z392⟩,⟨(R u86 Z1140 86),Z6082,(R u86 Z1140 86),(R u86 Z1140 86)⟩,⟨(R u108 Z2144 108),Z7347,(R u108 Z2144 108),(R u108 Z2144 108)⟩,(R u121 Z3137 121)⟩,⟨⟨(R u74 Z605 74),(R Z4751 u8 8),(R u74 Z605 74),(R u74 Z605 74)⟩,⟨(R u91 Z1383 91),Z6494,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R Z2350 u38 38),Z7519,(R Z2350 u38 38),(R Z2350 u38 38)⟩,Z3376⟩,⟨⟨(R u7 Z744 7),(R Z5070 u124 124),(R u7 Z744 7),(R u7 Z744 7)⟩,⟨Z1542,Z6765,Z1542,Z1542⟩,⟨(R u57 Z2490 57),(R Z7773 u99 99),(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3639⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z3880,(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,⟨(R u91 Z982 91),Z5969,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u37 Z1885 37),Z6971,(R u37 Z1885 37),(R u37 Z1885 37)⟩,(R u121 Z2933 121)⟩,⟨⟨(R u1 Z424 1),Z4452,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1219,Z6302,Z1219,Z1219⟩,⟨Z2188,Z7385,Z2188,Z2188⟩,Z3194⟩,⟨⟨Z654,(R (R Z4781 u8 8) u124 124),Z654,Z654⟩,⟨(R u27 Z1401 27),(R Z6535 u99 99),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2386,Z7633,Z2386,Z2386⟩,Z3445⟩,⟨⟨Z781,Z5131,Z781,Z781⟩,⟨(R u91 Z1584 91),Z6788,(R u91 Z1584 91),(R u91 Z1584 91)⟩,(R Z2565 u52 52),Z3712⟩⟩,⟨⟨⟨(R (R Z162 u2 2) u8 8),(R Z4020 u8 8),(R (R Z162 u2 2) u8 8),(R (R Z162 u2 2) u8 8)⟩,⟨(R u116 Z1022 116),Z6008,(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨(R u101 Z1939 101),Z6996,(R u101 Z1939 101),(R u101 Z1939 101)⟩,(R u57 Z2951 57)⟩,⟨⟨(R u74 Z508 74),(R Z4540 u120 120),(R u74 Z508 74),(R u74 Z508 74)⟩,⟨Z1254,Z6340,Z1254,Z1254⟩,⟨(R (R u108 Z2270 108) u124 124),Z7431,(R (R u108 Z2270 108) u124 124),(R (R u108 Z2270 108) u124 124)⟩,(R u128 Z3240 128)⟩,⟨⟨Z691,(R Z4853 u8 8),Z691,Z691⟩,⟨(R u85 Z1475 85),(R Z6579 u99 99),(R u85 Z1475 85),(R u85 Z1475 85)⟩,⟨Z2430,Z7662,Z2430,Z2430⟩,Z3512⟩,⟨⟨Z818,(R Z5180 u124 124),Z818,Z818⟩,⟨(R Z1632 u64 64),Z6826,(R Z1632 u64 64),(R Z1632 u64 64)⟩,(R u119 (R u116 Z2621 116) 119),Z3756⟩⟩,⟨⟨⟨(R (R (R (R Z269 u2 2) u5 5) u8 8) u38 38),Z4140,(R (R (R (R Z269 u2 2) u5 5) u8 8) u38 38),(R (R (R (R Z269 u2 2) u5 5) u8 8) u38 38)⟩,⟨(R u86 (R u85 Z1122 85) 86),Z6058,(R u86 (R u85 Z1122 85) 86),(R u86 (R u85 Z1122 85) 86)⟩,⟨Z2059,(R Z7298 u99 99),Z2059,Z2059⟩,(R u57 (R u27 Z3014 27) 57)⟩,⟨⟨Z565,(R Z4636 u120 120),Z565,Z565⟩,⟨(R u74 Z1347 74),Z6454,(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨(R u101 Z2304 101),Z7462,(R u101 Z2304 101),(R u101 Z2304 101)⟩,Z3317⟩,⟨⟨Z712,(R Z4892 u8 8),Z712,Z712⟩,⟨Z1513,Z6620,Z1513,Z1513⟩,⟨Z2465,Z7709,Z2465,Z2465⟩,Z3579⟩,⟨⟨(R u85 (R u65 Z862 65) 85),(R Z5359 u120 120),(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,⟨(R u37 (R u1 Z1666 1) 37),Z6858,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,Z2753,Z3810⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3860,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z933,(R Z5866 u124 124),Z933,Z933⟩,⟨(R (R Z1788 u36 36) u39 39),Z6938,(R (R Z1788 u36 36) u39 39),(R (R Z1788 u36 36) u39 39)⟩,(R (R (R Z2880 u52 52) u55 55) u64 64)⟩,⟨⟨Z396,(R Z4300 u120 120),Z396,Z396⟩,⟨(R u7 Z1154 7),Z6233,(R u7 Z1154 7),(R u7 Z1154 7)⟩,⟨(R u74 Z2150 74),Z7354,(R u74 Z2150 74),(R u74 Z2150 74)⟩,(R Z3155 u117 117)⟩,⟨⟨(R u108 Z609 108),(R Z4756 u8 8),(R u108 Z609 108),(R u108 Z609 108)⟩,⟨(R u91 Z1388 91),(R Z6498 u99 99),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2361,Z7526,Z2361,Z2361⟩,Z3384⟩,⟨⟨Z754,Z5081,Z754,Z754⟩,⟨Z1549,(R Z6770 u99 99),Z1549,Z1549⟩,⟨(R u121 Z2516 121),Z7803,(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3645⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3885,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z995,Z5973,Z995,Z995⟩,⟨(R u101 Z1891 101),Z6976,(R u101 Z1891 101),(R u101 Z1891 101)⟩,(R u121 Z2939 121)⟩,⟨⟨(R u74 (R u65 Z441 65) 74),Z4472,(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,⟨(R (R Z1227 u8 8) u22 22),Z6312,(R (R Z1227 u8 8) u22 22),(R (R Z1227 u8 8) u22 22)⟩,⟨(R u108 Z2203 108),Z7401,(R u108 Z2203 108),(R u108 Z2203 108)⟩,(R u128 Z3198 128)⟩,⟨⟨(R Z669 u69 69),(R (R Z4789 u8 8) u36 36),(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u91 Z1421 91),Z6546,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2395,Z7638,Z2395,Z2395⟩,Z3463⟩,⟨⟨Z789,Z5137,Z789,Z789⟩,⟨(R u91 Z1592 91),Z6796,(R u91 Z1592 91),(R u91 Z1592 91)⟩,Z2577,Z3719⟩⟩,⟨⟨⟨Z172,(R (R Z4036 u8 8) u120 120),Z172,Z172⟩,⟨Z1029,Z6038,Z1029,Z1029⟩,⟨(R u101 Z1986 101),(R Z7004 u99 99),(R u101 Z1986 101),(R u101 Z1986 101)⟩,(R u57 Z2955 57)⟩,⟨⟨(R u27 Z515 27),(R Z4564 u36 36),(R u27 Z515 27),(R u27 Z515 27)⟩,⟨(R u57 (R u27 Z1270 27) 57),(R Z6365 u99 99),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R (R u108 Z2274 108) u124 124),Z7438,(R (R u108 Z2274 108) u124 124),(R (R u108 Z2274 108) u124 124)⟩,(R u119 Z3251 119)⟩,⟨⟨Z699,(R (R Z4859 u8 8) u36 36),Z699,Z699⟩,⟨Z1483,(R Z6584 u99 99),Z1483,Z1483⟩,⟨Z2434,Z7679,Z2434,Z2434⟩,Z3545⟩,⟨⟨Z823,(R Z5190 u124 124),Z823,Z823⟩,⟨(R u128 Z1642 128),Z6834,(R u128 Z1642 128),(R u128 Z1642 128)⟩,(R u116 Z2677 116),Z3760⟩⟩,⟨⟨⟨(R u86 Z285 86),Z4156,(R u86 Z285 86),(R u86 Z285 86)⟩,⟨(R u86 (R u85 Z1126 85) 86),Z6063,(R u86 (R u85 Z1126 85) 86),(R u86 (R u85 Z1126 85) 86)⟩,⟨(R Z2063 u120 120),Z7310,(R Z2063 u120 120),(R Z2063 u120 120)⟩,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨(R (R Z588 u10 10) u44 44),Z4668,(R (R Z588 u10 10) u44 44),(R (R Z588 u10 10) u44 44)⟩,⟨(R u74 Z1353 74),(R Z6459 u99 99),(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨(R u101 Z2313 101),Z7480,(R u101 Z2313 101),(R u101 Z2313 101)⟩,Z3327⟩,⟨⟨(R u74 Z716 74),(R Z4917 u120 120),(R u74 Z716 74),(R u74 Z716 74)⟩,⟨(R Z1524 u22 22),Z6715,(R Z1524 u22 22),(R Z1524 u22 22)⟩,⟨(R u128 Z2469 128),(R Z7733 u99 99),(R u128 Z2469 128),(R u128 Z2469 128)⟩,Z3596⟩,⟨⟨Z883,(R Z5415 u124 124),Z883,Z883⟩,⟨(R u101 (R u65 Z1692 65) 101),Z6875,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,Z2764,Z3817⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3830,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R (R Z908 u2 2) u22 22),Z5636,(R (R Z908 u2 2) u22 22),(R (R Z908 u2 2) u22 22)⟩,⟨(R (R (R Z1734 u2 2) u36 36) u38 38),Z6922,(R (R (R Z1734 u2 2) u36 36) u38 38),(R (R (R Z1734 u2 2) u36 36) u38 38)⟩,Z2796⟩,⟨⟨(R (R u7 (R Z321 u5 5) 7) u8 8),(R Z4180 u124 124),(R (R u7 (R Z321 u5 5) 7) u8 8),(R (R u7 (R Z321 u5 5) 7) u8 8)⟩,⟨(R u86 (R u85 Z1131 85) 86),(R Z6068 u99 99),(R u86 (R u85 Z1131 85) 86),(R u86 (R u85 Z1131 85) 86)⟩,⟨Z2112,Z7332,Z2112,Z2112⟩,(R u57 Z3106 57)⟩,⟨⟨(R u108 (R u74 Z595 74) 108),(R Z4700 u124 124),(R u108 (R u74 Z595 74) 108),(R u108 (R u74 Z595 74) 108)⟩,⟨(R u27 Z1371 27),Z6464,(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨Z2329,Z7506,Z2329,Z2329⟩,Z3351⟩,⟨⟨(R u7 Z729 7),Z5057,(R u7 Z729 7),(R u7 Z729 7)⟩,⟨(R u86 Z1531 86),Z6721,(R u86 Z1531 86),(R u86 Z1531 86)⟩,⟨(R u128 Z2475 128),Z7743,(R u128 Z2475 128),(R u128 Z2475 128)⟩,Z3616⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z3866,(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨(R u91 Z964 91),Z5953,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u116 (R u108 Z1858 108) 116),Z6948,(R u116 (R u108 Z1858 108) 116),(R u116 (R u108 Z1858 108) 116)⟩,(R u57 Z2923 57)⟩,⟨⟨(R Z401 u71 71),(R Z4408 u120 120),(R Z401 u71 71),(R Z401 u71 71)⟩,⟨(R u119 Z1183 119),(R Z6257 u99 99),(R u119 Z1183 119),(R u119 Z1183 119)⟩,⟨(R u108 (R u74 Z2158 74) 108),(R Z7364 u99 99),(R u108 (R u74 Z2158 74) 108),(R u108 (R u74 Z2158 74) 108)⟩,(R Z3180 u64 64)⟩,⟨⟨Z621,(R (R Z4765 u8 8) u124 124),Z621,Z621⟩,⟨(R u91 Z1393 91),Z6513,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2377,(R Z7536 u99 99),Z2377,Z2377⟩,Z3403⟩,⟨⟨(R Z771 u71 71),(R Z5112 u124 124),(R Z771 u71 71),(R Z771 u71 71)⟩,⟨(R u27 Z1560 27),Z6779,(R u27 Z1560 27),(R u27 Z1560 27)⟩,Z2551,Z3689⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z3988 u8 8),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1011 u52 52),(R Z5994 u99 99),(R Z1011 u52 52),(R Z1011 u52 52)⟩,⟨(R u101 Z1932 101),Z6984,(R u101 Z1932 101),(R u101 Z1932 101)⟩,(R u121 Z2944 121)⟩,⟨⟨(R u74 Z498 74),Z4496,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨Z1233,Z6318,Z1233,Z1233⟩,⟨(R u108 Z2254 108),Z7408,(R u108 Z2254 108),(R u108 Z2254 108)⟩,Z3204⟩,⟨⟨Z675,(R Z4831 u8 8),Z675,Z675⟩,⟨(R u91 Z1428 91),Z6558,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2414,Z7647,Z2414,Z2414⟩,Z3475⟩,⟨⟨(R Z801 u8 8),(R Z5161 u120 120),(R Z801 u8 8),(R Z801 u8 8)⟩,⟨Z1617,Z6803,Z1617,Z1617⟩,(R u116 Z2582 116),Z3743⟩⟩,⟨⟨⟨Z188,Z4072,Z188,Z188⟩,⟨(R u116 Z1034 116),Z6046,(R u116 Z1034 116),(R u116 Z1034 116)⟩,⟨(R (R (R (R Z2033 u8 8) u36 36) u38 38) u39 39),Z7022,(R (R (R (R Z2033 u8 8) u36 36) u38 38) u39 39),(R (R (R (R Z2033 u8 8) u36 36) u38 38) u39 39)⟩,(R u121 Z2979 121)⟩,⟨⟨(R u91 Z548 91),(R Z4584 u36 36),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1307,Z6371,Z1307,Z1307⟩,⟨(R u37 Z2284 37),Z7447,(R u37 Z2284 37),(R u37 Z2284 37)⟩,(R u128 Z3306 128)⟩,⟨⟨(R u74 Z704 74),(R Z4883 u8 8),(R u74 Z704 74),(R u74 Z704 74)⟩,⟨Z1501,Z6606,Z1501,Z1501⟩,⟨Z2450,Z7694,Z2450,Z2450⟩,Z3564⟩,⟨⟨Z828,(R (R Z5273 u36 36) u120 120),Z828,Z828⟩,⟨(R u128 Z1648 128),Z6843,(R u128 Z1648 128),(R u128 Z1648 128)⟩,(R (R u116 Z2696 116) u120 120),Z3784⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3837,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u86 Z920 86),Z5656,(R u86 Z920 86),(R u86 Z920 86)⟩,⟨Z1759,Z6927,Z1759,Z1759⟩,(R u119 Z2850 119)⟩,⟨⟨(R (R u7 (R Z326 u5 5) 7) u39 39),Z4232,(R (R u7 (R Z326 u5 5) 7) u39 39),(R (R u7 (R Z326 u5 5) 7) u39 39)⟩,⟨(R u86 Z1136 86),Z6072,(R u86 Z1136 86),(R u86 Z1136 86)⟩,⟨(R (R Z2140 u10 10) u44 44),Z7343,(R (R Z2140 u10 10) u44 44),(R (R Z2140 u10 10) u44 44)⟩,(R u57 Z3118 57)⟩,⟨⟨(R u74 Z602 74),(R Z4720 u120 120),(R u74 Z602 74),(R u74 Z602 74)⟩,⟨(R u91 Z1379 91),Z6474,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2342,Z7514,Z2342,Z2342⟩,Z3372⟩,⟨⟨(R u7 Z738 7),Z5065,(R u7 Z738 7),(R u7 Z738 7)⟩,⟨Z1539,Z6726,Z1539,Z1539⟩,⟨(R u128 (R u108 Z2480 108) 128),Z7760,(R u128 (R u108 Z2480 108) 128),(R u128 (R u108 Z2480 108) 128)⟩,Z3633⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3875,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u91 Z977 91),Z5965,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u108 Z1862 108),Z6953,(R u108 Z1862 108),(R u108 Z1862 108)⟩,(R u121 Z2930 121)⟩,⟨⟨Z405,(R Z4432 u36 36),Z405,Z405⟩,⟨Z1206,Z6294,Z1206,Z1206⟩,⟨(R u74 Z2163 74),Z7372,(R u74 Z2163 74),(R u74 Z2163 74)⟩,(R u128 Z3186 128)⟩,⟨⟨(R Z643 u5 5),(R Z4775 u8 8),(R Z643 u5 5),(R Z643 u5 5)⟩,⟨(R u27 Z1398 27),Z6523,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2381,Z7552,Z2381,Z2381⟩,Z3439⟩,⟨⟨(R Z776 u71 71),(R Z5123 u120 120),(R Z776 u71 71),(R Z776 u71 71)⟩,⟨(R u27 Z1571 27),(R Z6784 u99 99),(R u27 Z1571 27),(R u27 Z1571 27)⟩,Z2561,Z3694⟩⟩,⟨⟨⟨(R (R Z139 u71 71) u99 99),(R Z4008 u8 8),(R (R Z139 u71 71) u99 99),(R (R Z139 u71 71) u99 99)⟩,⟨Z1018,Z5998,Z1018,Z1018⟩,⟨(R u101 Z1936 101),(R Z6992 u99 99),(R u101 Z1936 101),(R u101 Z1936 101)⟩,(R u57 Z2948 57)⟩,⟨⟨(R u74 Z505 74),Z4532,(R u74 Z505 74),(R u74 Z505 74)⟩,⟨(R u86 Z1241 86),Z6337,(R u86 Z1241 86),(R u86 Z1241 86)⟩,⟨(R u108 Z2262 108),Z7426,(R u108 Z2262 108),(R u108 Z2262 108)⟩,(R (R Z3236 u55 55) u64 64)⟩,⟨⟨Z685,(R Z4842 u8 8),Z685,Z685⟩,⟨(R Z1469 u21 21),(R Z6572 u99 99),(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨Z2424,(R Z7655 u99 99),Z2424,Z2424⟩,Z3495⟩,⟨⟨Z812,Z5171,Z812,Z812⟩,⟨(R Z1629 u64 64),Z6821,(R Z1629 u64 64),(R Z1629 u64 64)⟩,Z2592,Z3750⟩⟩,⟨⟨⟨Z192,Z4116,Z192,Z192⟩,⟨(R u86 (R u85 Z1070 85) 86),Z6054,(R u86 (R u85 Z1070 85) 86),(R u86 (R u85 Z1070 85) 86)⟩,⟨Z2052,Z7295,Z2052,Z2052⟩,(R Z2998 u124 124)⟩,⟨⟨(R u91 Z557 91),(R Z4608 u120 120),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R Z1331 u10 10),Z6449,(R Z1331 u10 10),(R Z1331 u10 10)⟩,⟨(R u37 Z2291 37),(R Z7455 u99 99),(R u37 Z2291 37),(R u37 Z2291 37)⟩,(R u128 (R Z3314 u120 120) 128)⟩,⟨⟨(R u74 Z708 74),(R Z4888 u8 8),(R u74 Z708 74),(R u74 Z708 74)⟩,⟨Z1507,Z6617,Z1507,Z1507⟩,⟨(R (R Z2461 u44 44) u64 64),(R Z7702 u99 99),(R (R Z2461 u44 44) u64 64),(R (R Z2461 u44 44) u64 64)⟩,Z3574⟩,⟨⟨(R u1 Z840 1),(R Z5348 u120 120),(R u1 Z840 1),(R u1 Z840 1)⟩,⟨(R u128 Z1652 128),(R Z6851 u99 99),(R u128 Z1652 128),(R u128 Z1652 128)⟩,(R u37 Z2706 37),Z3791⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3854,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u86 Z926 86),(R Z5705 u124 124),(R u86 Z926 86),(R u86 Z926 86)⟩,⟨Z1763,Z6935,Z1763,Z1763⟩,(R (R u119 (R Z2856 u117 117) 119) u120 120)⟩,⟨⟨Z393,Z4280,Z393,Z393⟩,⟨(R u86 Z1141 86),Z6084,(R u86 Z1141 86),(R u86 Z1141 86)⟩,⟨(R u108 Z2145 108),Z7348,(R u108 Z2145 108),(R u108 Z2145 108)⟩,(R u121 Z3138 121)⟩,⟨⟨(R u108 (R u74 Z606 74) 108),(R Z4752 u8 8),(R u108 (R u74 Z606 74) 108),(R u108 (R u74 Z606 74) 108)⟩,⟨(R u91 Z1384 91),Z6495,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R Z2351 u38 38),(R Z7522 u99 99),(R Z2351 u38 38),(R Z2351 u38 38)⟩,Z3378⟩,⟨⟨Z747,Z5072,Z747,Z747⟩,⟨(R u86 Z1543 86),Z6767,(R u86 Z1543 86),(R u86 Z1543 86)⟩,⟨(R u57 Z2493 57),(R Z7782 u99 99),(R u57 Z2493 57),(R u57 Z2493 57)⟩,Z3641⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3881,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z985,Z5970,Z985,Z985⟩,⟨(R (R (R u37 (R Z1888 u5 5) 37) u38 38) u39 39),Z6972,(R (R (R u37 (R Z1888 u5 5) 37) u38 38) u39 39),(R (R (R u37 (R Z1888 u5 5) 37) u38 38) u39 39)⟩,(R u121 Z2934 121)⟩,⟨⟨(R Z429 u10 10),(R Z4456 u120 120),(R Z429 u10 10),(R Z429 u10 10)⟩,⟨(R (R Z1222 u8 8) u22 22),Z6304,(R (R Z1222 u8 8) u22 22),(R (R Z1222 u8 8) u22 22)⟩,⟨(R Z2193 u44 44),Z7389,(R Z2193 u44 44),(R Z2193 u44 44)⟩,(R u128 Z3195 128)⟩,⟨⟨(R Z665 u69 69),(R Z4782 u8 8),(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u27 Z1402 27),Z6538,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2388,(R Z7634 u99 99),Z2388,Z2388⟩,Z3446⟩,⟨⟨Z783,Z5132,Z783,Z783⟩,⟨(R u91 Z1585 91),Z6790,(R u91 Z1585 91),(R u91 Z1585 91)⟩,(R u116 Z2568 116),Z3713⟩⟩,⟨⟨⟨(R (R (R Z163 u2 2) u8 8) u36 36),(R Z4024 u8 8),(R (R (R Z163 u2 2) u8 8) u36 36),(R (R (R Z163 u2 2) u8 8) u36 36)⟩,⟨(R u116 Z1025 116),Z6009,(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨(R u101 Z1940 101),Z6998,(R u101 Z1940 101),(R u101 Z1940 101)⟩,(R u57 Z2952 57)⟩,⟨⟨(R u74 Z509 74),Z4548,(R u74 Z509 74),(R u74 Z509 74)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z6354,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u108 Z2271 108),Z7434,(R u108 Z2271 108),(R u108 Z2271 108)⟩,(R u128 (R u119 Z3245 119) 128)⟩,⟨⟨(R Z692 u10 10),(R (R Z4855 u8 8) u120 120),(R Z692 u10 10),(R Z692 u10 10)⟩,⟨Z1476,(R Z6580 u99 99),Z1476,Z1476⟩,⟨Z2431,Z7664,Z2431,Z2431⟩,Z3514⟩,⟨⟨Z819,(R Z5183 u120 120),Z819,Z819⟩,⟨(R u128 Z1636 128),Z6829,(R u128 Z1636 128),(R u128 Z1636 128)⟩,(R u119 (R u116 Z2627 116) 119),Z3757⟩⟩,⟨⟨⟨(R (R (R (R (R Z270 u2 2) u5 5) u8 8) u22 22) u38 38),Z4144,(R (R (R (R (R Z270 u2 2) u5 5) u8 8) u22 22) u38 38),(R (R (R (R (R Z270 u2 2) u5 5) u8 8) u22 22) u38 38)⟩,⟨(R u86 (R u85 Z1123 85) 86),Z6060,(R u86 (R u85 Z1123 85) 86),(R u86 (R u85 Z1123 85) 86)⟩,⟨(R Z2060 u120 120),Z7299,(R Z2060 u120 120),(R Z2060 u120 120)⟩,(R u57 (R u27 Z3015 27) 57)⟩,⟨⟨Z570,Z4644,Z570,Z570⟩,⟨(R u74 Z1349 74),Z6456,(R u74 Z1349 74),(R u74 Z1349 74)⟩,⟨(R u101 Z2307 101),Z7463,(R u101 Z2307 101),(R u101 Z2307 101)⟩,Z3319⟩,⟨⟨Z713,(R (R (R Z4898 u8 8) u120 120) u124 124),Z713,Z713⟩,⟨Z1516,Z6656,Z1516,Z1516⟩,⟨(R u108 Z2466 108),Z7718,(R u108 Z2466 108),(R u108 Z2466 108)⟩,Z3589⟩,⟨⟨(R u65 Z866 65),(R Z5360 u124 124),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u37 (R u1 Z1672 1) 37),Z6860,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,Z2754,Z3811⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3861,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u27 Z941 27),(R (R Z5869 u120 120) u124 124),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R Z1789 u36 36),Z6940,(R Z1789 u36 36),(R Z1789 u36 36)⟩,(R (R (R Z2881 u52 52) u55 55) u64 64)⟩,⟨⟨Z397,Z4308,Z397,Z397⟩,⟨(R u7 Z1156 7),Z6234,(R u7 Z1156 7),(R u7 Z1156 7)⟩,⟨(R u108 Z2154 108),Z7356,(R u108 Z2154 108),(R u108 Z2154 108)⟩,Z3158⟩,⟨⟨(R u108 Z610 108),(R Z4757 u8 8),(R u108 Z610 108),(R u108 Z610 108)⟩,⟨(R u91 Z1389 91),Z6501,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2365,Z7528,Z2365,Z2365⟩,Z3385⟩,⟨⟨Z757,(R Z5084 u120 120),Z757,Z757⟩,⟨Z1553,Z6771,Z1553,Z1553⟩,⟨(R u121 Z2523 121),Z7805,(R u121 Z2523 121),(R u121 Z2523 121)⟩,Z3651⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3886,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1000,Z5975,Z1000,Z1000⟩,⟨(R u101 Z1894 101),Z6977,(R u101 Z1894 101),(R u101 Z1894 101)⟩,(R u121 Z2940 121)⟩,⟨⟨(R u65 Z443 65),(R Z4476 u36 36),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u86 Z1228 86),(R Z6313 u99 99),(R u86 Z1228 86),(R u86 Z1228 86)⟩,⟨(R Z2222 u99 99),(R Z7402 u99 99),(R Z2222 u99 99),(R Z2222 u99 99)⟩,(R u128 Z3199 128)⟩,⟨⟨(R Z670 u69 69),(R (R Z4795 u8 8) u120 120),(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u91 Z1422 91),Z6547,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2401,Z7640,Z2401,Z2401⟩,Z3465⟩,⟨⟨Z790,Z5141,Z790,Z790⟩,⟨(R u91 Z1596 91),(R Z6797 u99 99),(R u91 Z1596 91),(R u91 Z1596 91)⟩,(R u116 Z2578 116),Z3721⟩⟩,⟨⟨⟨Z174,(R (R Z4040 u8 8) u124 124),Z174,Z174⟩,⟨(R u116 Z1030 116),Z6040,(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨(R u119 (R u101 Z1987 101) 119),(R Z7006 u99 99),(R u119 (R u101 Z1987 101) 119),(R u119 (R u101 Z1987 101) 119)⟩,(R u57 Z2956 57)⟩,⟨⟨(R u27 Z518 27),(R Z4568 u36 36),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R Z6366 u99 99),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R (R u108 Z2275 108) u124 124),Z7439,(R (R u108 Z2275 108) u124 124),(R (R u108 Z2275 108) u124 124)⟩,(R u119 Z3257 119)⟩,⟨⟨Z700,(R (R Z4861 u8 8) u36 36),Z700,Z700⟩,⟨(R u85 Z1487 85),(R Z6589 u99 99),(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨Z2435,(R Z7688 u99 99),Z2435,Z2435⟩,Z3546⟩,⟨⟨Z824,(R Z5191 u124 124),Z824,Z824⟩,⟨Z1644,Z6836,Z1644,Z1644⟩,(R u116 Z2683 116),Z3762⟩⟩,⟨⟨⟨(R u86 Z287 86),Z4160,(R u86 Z287 86),(R u86 Z287 86)⟩,⟨(R u86 (R u85 Z1127 85) 86),Z6064,(R u86 (R u85 Z1127 85) 86),(R u86 (R u85 Z1127 85) 86)⟩,⟨(R u57 Z2067 57),(R Z7311 u99 99),(R u57 Z2067 57),(R u57 Z2067 57)⟩,(R (R (R Z3073 u44 44) u52 52) u64 64)⟩,⟨⟨(R (R Z589 u10 10) u44 44),(R Z4680 u120 120),(R (R Z589 u10 10) u44 44),(R (R Z589 u10 10) u44 44)⟩,⟨Z1355,(R Z6460 u99 99),Z1355,Z1355⟩,⟨(R u101 Z2316 101),Z7501,(R u101 Z2316 101),(R u101 Z2316 101)⟩,Z3331⟩,⟨⟨Z721,(R Z4934 u124 124),Z721,Z721⟩,⟨(R Z1525 u22 22),Z6716,(R Z1525 u22 22),(R Z1525 u22 22)⟩,⟨(R u128 Z2471 128),(R Z7735 u99 99),(R u128 Z2471 128),(R u128 Z2471 128)⟩,Z3603⟩,⟨⟨Z887,Z5591,Z887,Z887⟩,⟨(R u101 (R u65 Z1703 65) 101),Z6917,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,(R (R Z2776 u22 22) u38 38),Z3823⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3831,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R Z909 u2 2) u22 22),(R Z5644 u124 124),(R (R Z909 u2 2) u22 22),(R (R Z909 u2 2) u22 22)⟩,⟨(R (R (R Z1735 u2 2) u36 36) u38 38),(R Z6923 u99 99),(R (R (R Z1735 u2 2) u36 36) u38 38),(R (R (R Z1735 u2 2) u36 36) u38 38)⟩,(R u86 Z2797 86)⟩,⟨⟨(R (R (R u7 (R Z322 u5 5) 7) u8 8) u39 39),Z4184,(R (R (R u7 (R Z322 u5 5) 7) u8 8) u39 39),(R (R (R u7 (R Z322 u5 5) 7) u8 8) u39 39)⟩,⟨(R u86 Z1132 86),Z6069,(R u86 Z1132 86),(R u86 Z1132 86)⟩,⟨Z2117,Z7333,Z2117,Z2117⟩,(R u57 Z3110 57)⟩,⟨⟨Z596,Z4704,Z596,Z596⟩,⟨(R u27 Z1372 27),Z6470,(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨Z2330,Z7507,Z2330,Z2330⟩,Z3352⟩,⟨⟨(R u7 Z732 7),Z5061,(R u7 Z732 7),(R u7 Z732 7)⟩,⟨Z1536,(R Z6722 u99 99),Z1536,Z1536⟩,⟨(R u128 Z2477 128),Z7745,(R u128 Z2477 128),(R u128 Z2477 128)⟩,Z3619⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3868,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u91 Z967 91),Z5954,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u108 Z1859 108),Z6949,(R u108 Z1859 108),(R u108 Z1859 108)⟩,(R u57 Z2924 57)⟩,⟨⟨(R Z402 u71 71),Z4416,(R Z402 u71 71),(R Z402 u71 71)⟩,⟨(R u119 (R u85 Z1187 85) 119),(R Z6258 u99 99),(R u119 (R u85 Z1187 85) 119),(R u119 (R u85 Z1187 85) 119)⟩,⟨(R u108 (R u74 Z2159 74) 108),(R Z7365 u99 99),(R u108 (R u74 Z2159 74) 108),(R u108 (R u74 Z2159 74) 108)⟩,(R Z3181 u64 64)⟩,⟨⟨Z631,(R Z4767 u8 8),Z631,Z631⟩,⟨Z1394,Z6515,Z1394,Z1394⟩,⟨Z2378,Z7540,Z2378,Z2378⟩,Z3432⟩,⟨⟨(R Z772 u71 71),Z5114,(R Z772 u71 71),(R Z772 u71 71)⟩,⟨(R u27 Z1565 27),Z6781,(R u27 Z1565 27),(R u27 Z1565 27)⟩,Z2558,Z3690⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z3996 u8 8),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1012 u52 52),(R Z5995 u99 99),(R Z1012 u52 52),(R Z1012 u52 52)⟩,⟨(R u101 Z1933 101),Z6986,(R u101 Z1933 101),(R u101 Z1933 101)⟩,(R u121 Z2945 121)⟩,⟨⟨(R u74 Z499 74),(R Z4500 u120 120),(R u74 Z499 74),(R u74 Z499 74)⟩,⟨Z1235,Z6320,Z1235,Z1235⟩,⟨(R u108 Z2256 108),Z7423,(R u108 Z2256 108),(R u108 Z2256 108)⟩,Z3209⟩,⟨⟨Z679,(R Z4832 u8 8),Z679,Z679⟩,⟨(R Z1446 u124 124),Z6560,(R Z1446 u124 124),(R Z1446 u124 124)⟩,⟨Z2415,Z7649,Z2415,Z2415⟩,Z3479⟩,⟨⟨(R Z803 u8 8),(R Z5162 u124 124),(R Z803 u8 8),(R Z803 u8 8)⟩,⟨Z1618,Z6818,Z1618,Z1618⟩,(R u116 Z2583 116),Z3746⟩⟩,⟨⟨⟨Z189,(R Z4084 u36 36),Z189,Z189⟩,⟨(R u116 Z1035 116),Z6047,(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨(R (R (R (R Z2034 u8 8) u36 36) u38 38) u39 39),Z7024,(R (R (R (R Z2034 u8 8) u36 36) u38 38) u39 39),(R (R (R (R Z2034 u8 8) u36 36) u38 38) u39 39)⟩,(R u121 Z2980 121)⟩,⟨⟨(R u91 Z550 91),(R Z4588 u36 36),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1322,Z6372,Z1322,Z1322⟩,⟨(R u37 Z2285 37),Z7448,(R u37 Z2285 37),(R u37 Z2285 37)⟩,(R u128 (R (R Z3311 u120 120) u124 124) 128)⟩,⟨⟨Z705,(R (R Z4885 u8 8) u120 120),Z705,Z705⟩,⟨Z1503,Z6608,Z1503,Z1503⟩,⟨(R (R Z2456 u44 44) u64 64),(R Z7697 u99 99),(R (R Z2456 u44 44) u64 64),(R (R Z2456 u44 44) u64 64)⟩,Z3569⟩,⟨⟨Z829,(R Z5294 u120 120),Z829,Z829⟩,⟨Z1649,Z6845,Z1649,Z1649⟩,(R (R u116 Z2697 116) u124 124),Z3786⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3840,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u86 Z921 86),Z5657,(R u86 Z921 86),(R u86 Z921 86)⟩,⟨Z1760,Z6929,Z1760,Z1760⟩,(R (R u119 (R Z2853 u117 117) 119) u120 120)⟩,⟨⟨Z390,(R Z4239 u120 120),Z390,Z390⟩,⟨(R u86 Z1137 86),Z6078,(R u86 Z1137 86),(R u86 Z1137 86)⟩,⟨(R (R Z2141 u10 10) u44 44),(R Z7344 u99 99),(R (R Z2141 u10 10) u44 44),(R (R Z2141 u10 10) u44 44)⟩,(R u57 Z3123 57)⟩,⟨⟨(R u74 Z603 74),(R Z4724 u124 124),(R u74 Z603 74),(R u74 Z603 74)⟩,⟨(R u91 Z1381 91),Z6482,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2345,Z7516,Z2345,Z2345⟩,Z3373⟩,⟨⟨(R u7 Z739 7),Z5066,(R u7 Z739 7),(R u7 Z739 7)⟩,⟨(R u86 Z1540 86),Z6728,(R u86 Z1540 86),(R u86 Z1540 86)⟩,⟨(R u128 Z2481 128),(R Z7770 u99 99),(R u128 Z2481 128),(R u128 Z2481 128)⟩,Z3635⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3876,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u91 Z979 91),Z5966,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u116 Z1863 116),Z6954,(R u116 Z1863 116),(R u116 Z1863 116)⟩,(R u121 Z2931 121)⟩,⟨⟨Z406,Z4444,Z406,Z406⟩,⟨Z1208,Z6295,Z1208,Z1208⟩,⟨Z2170,Z7374,Z2170,Z2170⟩,(R u128 Z3187 128)⟩,⟨⟨(R Z644 u5 5),(R Z4777 u8 8),(R Z644 u5 5),(R Z644 u5 5)⟩,⟨(R u27 Z1399 27),(R Z6533 u99 99),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2382,Z7554,Z2382,Z2382⟩,Z3441⟩,⟨⟨Z777,(R Z5124 u124 124),Z777,Z777⟩,⟨(R u27 Z1572 27),Z6785,(R u27 Z1572 27),(R u27 Z1572 27)⟩,(R Z2562 u52 52),Z3696⟩⟩,⟨⟨⟨Z141,(R (R Z4012 u8 8) u36 36),Z141,Z141⟩,⟨(R u116 Z1019 116),Z5999,(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨(R u101 Z1937 101),Z6993,(R u101 Z1937 101),(R u101 Z1937 101)⟩,(R u57 Z2949 57)⟩,⟨⟨(R u74 Z506 74),Z4536,(R u74 Z506 74),(R u74 Z506 74)⟩,⟨Z1244,Z6338,Z1244,Z1244⟩,⟨(R u108 Z2264 108),Z7428,(R u108 Z2264 108),(R u108 Z2264 108)⟩,(R Z3237 u55 55)⟩,⟨⟨Z686,(R (R Z4845 u8 8) u120 120),Z686,Z686⟩,⟨Z1470,(R Z6577 u99 99),Z1470,Z1470⟩,⟨Z2427,(R Z7657 u99 99),Z2427,Z2427⟩,Z3508⟩,⟨⟨Z815,(R Z5175 u124 124),Z815,Z815⟩,⟨(R Z1630 u64 64),Z6823,(R Z1630 u64 64),(R Z1630 u64 64)⟩,Z2594,Z3752⟩⟩,⟨⟨⟨Z193,Z4128,Z193,Z193⟩,⟨(R u86 (R u85 Z1073 85) 86),Z6055,(R u86 (R u85 Z1073 85) 86),(R u86 (R u85 Z1073 85) 86)⟩,⟨Z2055,Z7296,Z2055,Z2055⟩,(R u57 (R u27 Z3003 27) 57)⟩,⟨⟨(R u91 Z558 91),Z4616,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1344,Z6450,Z1344,Z1344⟩,⟨(R u37 Z2294 37),(R Z7456 u99 99),(R u37 Z2294 37),(R u37 Z2294 37)⟩,(R u128 (R (R Z3315 u120 120) u124 124) 128)⟩,⟨⟨(R u74 Z709 74),(R (R Z4890 u8 8) u120 120),(R u74 Z709 74),(R u74 Z709 74)⟩,⟨Z1510,Z6618,Z1510,Z1510⟩,⟨(R u108 Z2462 108),Z7706,(R u108 Z2462 108),(R u108 Z2462 108)⟩,Z3575⟩,⟨⟨(R Z852 u21 21),(R Z5349 u124 124),(R Z852 u21 21),(R Z852 u21 21)⟩,⟨Z1653,(R Z6853 u99 99),Z1653,Z1653⟩,(R u37 Z2708 37),Z3792⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3858,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u86 Z927 86),(R Z5710 u36 36),(R u86 Z927 86),(R u86 Z927 86)⟩,⟨(R (R Z1786 u36 36) u39 39),Z6936,(R (R Z1786 u36 36) u39 39),(R (R Z1786 u36 36) u39 39)⟩,(R u119 (R Z2858 u117 117) 119)⟩,⟨⟨Z394,Z4288,Z394,Z394⟩,⟨(R u86 Z1147 86),Z6090,(R u86 Z1147 86),(R u86 Z1147 86)⟩,⟨(R u108 (R u74 Z2147 74) 108),Z7350,(R u108 (R u74 Z2147 74) 108),(R u108 (R u74 Z2147 74) 108)⟩,(R u121 Z3144 121)⟩,⟨⟨(R u108 (R u74 Z607 74) 108),(R Z4754 u8 8),(R u108 (R u74 Z607 74) 108),(R u108 (R u74 Z607 74) 108)⟩,⟨(R u91 Z1385 91),Z6496,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R Z2353 u38 38),Z7523,(R Z2353 u38 38),(R Z2353 u38 38)⟩,Z3380⟩,⟨⟨Z751,Z5076,Z751,Z751⟩,⟨(R u86 Z1544 86),Z6768,(R u86 Z1544 86),(R u86 Z1544 86)⟩,⟨(R u57 Z2497 57),(R Z7784 u99 99),(R u57 Z2497 57),(R u57 Z2497 57)⟩,Z3642⟩⟩,⟨⟨⟨Z88,Z3883,Z88,Z88⟩,⟨Z989,Z5971,Z989,Z989⟩,⟨(R u101 Z1889 101),(R Z6973 u99 99),(R u101 Z1889 101),(R u101 Z1889 101)⟩,(R u121 Z2935 121)⟩,⟨⟨(R u74 (R u65 Z434 65) 74),(R Z4460 u124 124),(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,⟨(R (R Z1224 u8 8) u22 22),Z6306,(R (R Z1224 u8 8) u22 22),(R (R Z1224 u8 8) u22 22)⟩,⟨(R Z2194 u44 44),Z7399,(R Z2194 u44 44),(R Z2194 u44 44)⟩,(R u128 Z3196 128)⟩,⟨⟨(R Z666 u69 69),(R Z4785 u8 8),(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u27 Z1403 27),Z6540,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2389,Z7635,Z2389,Z2389⟩,Z3454⟩,⟨⟨Z784,(R Z5134 u120 120),Z784,Z784⟩,⟨(R u91 Z1586 91),Z6794,(R u91 Z1586 91),(R u91 Z1586 91)⟩,(R u116 Z2570 116),Z3716⟩⟩,⟨⟨⟨(R (R (R Z164 u2 2) u8 8) u36 36),(R Z4028 u8 8),(R (R (R Z164 u2 2) u8 8) u36 36),(R (R (R Z164 u2 2) u8 8) u36 36)⟩,⟨Z1027,Z6018,Z1027,Z1027⟩,⟨(R u101 Z1941 101),(R Z7001 u99 99),(R u101 Z1941 101),(R u101 Z1941 101)⟩,(R u57 Z2953 57)⟩,⟨⟨(R u74 Z510 74),(R Z4556 u36 36),(R u74 Z510 74),(R u74 Z510 74)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z6361,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R (R u108 Z2272 108) u124 124),(R Z7435 u99 99),(R (R u108 Z2272 108) u124 124),(R (R u108 Z2272 108) u124 124)⟩,(R u128 (R u119 Z3246 119) 128)⟩,⟨⟨(R Z694 u10 10),(R (R Z4856 u8 8) u124 124),(R Z694 u10 10),(R Z694 u10 10)⟩,⟨(R u85 Z1481 85),(R Z6581 u99 99),(R u85 Z1481 85),(R u85 Z1481 85)⟩,⟨Z2432,Z7673,Z2432,Z2432⟩,Z3539⟩,⟨⟨Z820,(R (R Z5187 u120 120) u124 124),Z820,Z820⟩,⟨Z1640,(R Z6830 u99 99),Z1640,Z1640⟩,(R u119 Z2633 119),Z3758⟩⟩,⟨⟨⟨(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38),Z4148,(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38),(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38)⟩,⟨(R u86 (R u85 Z1124 85) 86),Z6061,(R u86 (R u85 Z1124 85) 86),(R u86 (R u85 Z1124 85) 86)⟩,⟨(R Z2061 u120 120),Z7301,(R Z2061 u120 120),(R Z2061 u120 120)⟩,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨Z582,Z4652,Z582,Z582⟩,⟨(R u74 Z1350 74),(R Z6457 u99 99),(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨(R u101 Z2310 101),Z7465,(R u101 Z2310 101),(R u101 Z2310 101)⟩,Z3321⟩,⟨⟨(R u74 Z714 74),(R (R Z4899 u8 8) u120 120),(R u74 Z714 74),(R u74 Z714 74)⟩,⟨Z1519,Z6663,Z1519,Z1519⟩,⟨(R u128 (R u108 Z2467 108) 128),Z7720,(R u128 (R u108 Z2467 108) 128),(R u128 (R u108 Z2467 108) 128)⟩,Z3591⟩,⟨⟨(R u85 (R u65 Z868 65) 85),(R Z5369 u120 120),(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨(R u37 (R u1 Z1677 1) 37),Z6869,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,Z2755,Z3813⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3862,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u27 Z945 27),Z5895,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u108 Z1855 108),Z6941,(R u108 Z1855 108),(R u108 Z1855 108)⟩,(R (R (R Z2884 u52 52) u55 55) u64 64)⟩,⟨⟨Z398,Z4380,Z398,Z398⟩,⟨(R (R Z1170 u21 21) u55 55),Z6235,(R (R Z1170 u21 21) u55 55),(R (R Z1170 u21 21) u55 55)⟩,⟨(R u108 Z2155 108),Z7357,(R u108 Z2155 108),(R u108 Z2155 108)⟩,Z3166⟩,⟨⟨(R u108 Z611 108),(R Z4759 u8 8),(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R u91 Z1390 91),Z6502,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2374,(R Z7531 u99 99),Z2374,Z2374⟩,Z3386⟩,⟨⟨Z760,(R Z5085 u124 124),Z760,Z760⟩,⟨(R u27 Z1554 27),Z6773,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R Z2537 u117 117),Z7809,(R Z2537 u117 117),(R Z2537 u117 117)⟩,Z3661⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z3976 u8 8),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1001,Z5976,Z1001,Z1001⟩,⟨(R u101 Z1895 101),Z6979,(R u101 Z1895 101),(R u101 Z1895 101)⟩,(R u121 Z2941 121)⟩,⟨⟨(R u65 Z450 65),Z4484,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u86 Z1229 86),(R Z6315 u99 99),(R u86 Z1229 86),(R u86 Z1229 86)⟩,⟨(R u108 Z2250 108),Z7403,(R u108 Z2250 108),(R u108 Z2250 108)⟩,(R u128 Z3200 128)⟩,⟨⟨Z671,(R Z4815 u8 8),Z671,Z671⟩,⟨(R u91 Z1423 91),Z6548,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R Z2403 u39 39),(R Z7643 u99 99),(R Z2403 u39 39),(R Z2403 u39 39)⟩,Z3469⟩,⟨⟨Z793,Z5142,Z793,Z793⟩,⟨(R u91 Z1597 91),Z6798,(R u91 Z1597 91),(R u91 Z1597 91)⟩,(R u116 Z2579 116),Z3722⟩⟩,⟨⟨⟨Z184,(R Z4044 u8 8),Z184,Z184⟩,⟨(R u116 Z1031 116),Z6042,(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨(R u119 (R u101 Z1998 101) 119),Z7010,(R u119 (R u101 Z1998 101) 119),(R u119 (R u101 Z1998 101) 119)⟩,Z2972⟩,⟨⟨(R u27 Z522 27),(R Z4572 u36 36),(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R Z6367 u99 99),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2276,Z7441,Z2276,Z2276⟩,(R u128 Z3293 128)⟩,⟨⟨Z701,(R (R (R Z4864 u8 8) u36 36) u120 120),Z701,Z701⟩,⟨(R u85 Z1493 85),(R Z6590 u99 99),(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨Z2437,Z7689,Z2437,Z2437⟩,Z3547⟩,⟨⟨Z825,(R Z5204 u120 120),Z825,Z825⟩,⟨(R u128 Z1645 128),(R Z6839 u99 99),(R u128 Z1645 128),(R u128 Z1645 128)⟩,(R u116 Z2689 116),Z3763⟩⟩,⟨⟨⟨(R u86 Z289 86),Z4164,(R u86 Z289 86),(R u86 Z289 86)⟩,⟨(R u86 (R u85 Z1128 85) 86),(R Z6065 u99 99),(R u86 (R u85 Z1128 85) 86),(R u86 (R u85 Z1128 85) 86)⟩,⟨(R u57 Z2070 57),Z7312,(R u57 Z2070 57),(R u57 Z2070 57)⟩,(R (R Z3076 u44 44) u52 52)⟩,⟨⟨(R (R Z591 u10 10) u44 44),(R Z4684 u124 124),(R (R Z591 u10 10) u44 44),(R (R Z591 u10 10) u44 44)⟩,⟨(R u27 Z1363 27),Z6461,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R u101 Z2317 101),Z7502,(R u101 Z2317 101),(R u101 Z2317 101)⟩,Z3337⟩,⟨⟨Z724,(R Z4988 u124 124),Z724,Z724⟩,⟨(R Z1526 u22 22),Z6717,(R Z1526 u22 22),(R Z1526 u22 22)⟩,⟨(R u108 Z2472 108),(R Z7736 u99 99),(R u108 Z2472 108),(R u108 Z2472 108)⟩,Z3613⟩,⟨⟨Z898,(R Z5595 u124 124),Z898,Z898⟩,⟨(R u101 (R u65 Z1704 65) 101),Z6918,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,(R (R Z2777 u22 22) u38 38),Z3827⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31084 ok31084)
