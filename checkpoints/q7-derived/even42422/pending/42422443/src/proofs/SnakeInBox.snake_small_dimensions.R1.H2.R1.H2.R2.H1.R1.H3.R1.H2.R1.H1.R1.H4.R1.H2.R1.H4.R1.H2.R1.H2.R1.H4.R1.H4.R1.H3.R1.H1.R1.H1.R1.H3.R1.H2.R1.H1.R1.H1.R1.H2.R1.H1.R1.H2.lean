import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s33234 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3342673) (lf 15570108496) (lf 57349)) (node (lf 12081004712) (lf 131951999713310) (lf 12081004712) (lf 12081004712)) (node (lf 22549241934) (lf 1144024269400817728) (lf 22549241934) (lf 22549241934)) (node (lf 140203773452463) (lf 8191237151226128269324) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 88520417976457) (lf 3539327) (lf 88520417976457) (lf 88520417976457)) (node (lf 1369121227842879528) (lf 9150287705672744402968) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 12839366271999406669852) (lf 16577036300) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 974935) (lf 9932685332) (lf 974935) (lf 974935))) (node (node (lf 10330428900450345582600) (lf 878296496611885096) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 16845856923) (lf 1026930676673052700) (lf 16845856923) (lf 16845856923)) (node (lf 140752589668512) (lf 1044942877702815812) (lf 140752589668512) (lf 140752589668512)) (node (lf 9445881521099734106302) (lf 8781641055673546145818) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 1302559) (lf 1116999922857476160) (lf 1302559) (lf 1302559)) (node (lf 581699) (lf 1026930677478359080) (lf 581699) (lf 581699)) (node (lf 132506789388489) (lf 8191047997842755108872) (lf 132506789388489) (lf 132506789388489)) (node (lf 3326223) (lf 1044956066809086000) (lf 3326223) (lf 3326223)))) (node (node (node (lf 73735) (lf 3375457) (lf 122060555403356) (lf 73735)) (node (lf 1384489) (lf 837768496401563700) (lf 1384489) (lf 1384489)) (node (lf 12544200348022960848916) (lf 1144037464077221984) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 1007733) (lf 1062926485121794060) (lf 1007733) (lf 1007733))) (node (node (lf 1220629) (lf 16107307075) (lf 1220629) (lf 1220629)) (node (lf 16443187381) (lf 6862900449926877265948) (lf 16443187381) (lf 16443187381)) (node (lf 9298167940976811344028) (lf 98416223453204) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 1121531563521933496) (lf 140747421515796) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 10404224882845128286226) (lf 954870334929666092) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 8389140525) (lf 9298167905236374257692) (lf 8389140525) (lf 8389140525)) (node (lf 128108474425541) (lf 135805524607046) (lf 128108474425541) (lf 128108474425541)) (node (lf 141304359002353) (lf 990879885126320160) (lf 141304359002353) (lf 141304359002353))) (node (node (lf 122606218076311) (lf 1117009268907638868) (lf 122606218076311) (lf 122606218076311)) (node (lf 12027736550504854511682) (lf 9150449846254446313516) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 7315742819) (lf 9127378952) (lf 7315742819) (lf 7315742819)) (node (lf 3457315) (lf 1044942872669454404) (lf 3457315) (lf 3457315)))) (node (node (node (lf 92918464454791) (lf 3178861) (lf 8707908158857985982556) (lf 92918464454791)) (node (lf 1044936279962468488) (lf 1116998270368809024) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 1098999269653250196) (lf 1117024664016584800) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 2056419) (lf 9445777877827245113356) (lf 2056419) (lf 2056419))) (node (node (lf 117110136283283) (lf 1116999920173121560) (lf 117110136283283) (lf 117110136283283)) (node (lf 1564839) (lf 7084324429206577840156) (lf 1564839) (lf 1564839)) (node (lf 140202833862875) (lf 1044933530176258074) (lf 140202833862875) (lf 140202833862875)) (node (lf 2072701) (lf 990876586591256602) (lf 2072701) (lf 2072701))) (node (node (lf 51129505521691) (lf 1116999921649516590) (lf 51129505521691) (lf 51129505521691)) (node (lf 4228341791) (lf 7895981169550786134046) (lf 4228341791) (lf 4228341791)) (node (lf 1892455) (lf 14899634270) (lf 1892455) (lf 1892455)) (node (lf 141303956250817) (lf 8781641058972081029152) (lf 141303956250817) (lf 141303956250817))) (node (node (lf 10625756967207516225564) (lf 1117018065000661092) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 1695949) (lf 1135039059036438572) (lf 1695949) (lf 1695949)) (node (lf 1639378441399517284) (lf 666609716033650700) (lf 1639378441399517284) (lf 1639378441399517284)) (node (lf 3408183) (lf 8781650085962545086532) (lf 3408183) (lf 3408183)))) (node (node (node (lf 147337511018500) (lf 3408249) (lf 147337511018500) (lf 147337511018500)) (node (lf 15906218125) (lf 131956428898400) (lf 15906218125) (lf 15906218125)) (node (lf 6107586587) (lf 98415418064904) (lf 6107586587) (lf 6107586587)) (node (lf 7852564533) (lf 81369229557780) (lf 7852564533) (lf 7852564533))) (node (node (lf 10268893319) (lf 1144021518205829148) (lf 10268893319) (lf 10268893319)) (node (lf 8120639529) (lf 7084387479601361141788) (lf 8120639529) (lf 8120639529)) (node (lf 53332689952801) (lf 1466416) (lf 53332689952801) (lf 53332689952801)) (node (lf 1153060609606910172) (lf 1044919782925189146) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 6241361933) (lf 963877535123947578) (lf 6241361933) (lf 6241361933)) (node (lf 4362592305) (lf 131954818400286) (lf 4362592305) (lf 4362592305)) (node (lf 1908841) (lf 8190984947447971807240) (lf 1908841) (lf 1908841)) (node (lf 3383707) (lf 573488) (lf 3383707) (lf 3383707))) (node (node (lf 123705863938193) (lf 131951597060120) (lf 123705863938193) (lf 123705863938193)) (node (lf 15906480269) (lf 1144024268595511348) (lf 15906480269) (lf 15906480269)) (node (lf 9298240007368015970476) (lf 720652909414711308) (lf 9298240007368015970476) (lf 9298240007368015970476)) (node (lf 3547567) (lf 17180917830) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 9518817198302440767492) (lf 3359063) (lf 999920069864292432) (lf 9518817198302440767492)) (node (lf 15302295724) (lf 837761899331797032) (lf 15302295724) (lf 15302295724)) (node (lf 6107603027) (lf 9371954901322555981888) (lf 6107603027) (lf 6107603027)) (node (lf 9372026984762365821102) (lf 76971183226892) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 10738606220) (lf 107213659177000) (lf 10738606220) (lf 10738606220)) (node (lf 1466419) (lf 7084360455804573614104) (lf 1466419) (lf 1466419)) (node (lf 139103322218715) (lf 1112511163147206668) (lf 139103322218715) (lf 139103322218715)) (node (lf 2023639) (lf 1153002877057810452) (lf 2023639) (lf 2023639))) (node (node (lf 88520954912905) (lf 109964250382376) (lf 88520954912905) (lf 88520954912905)) (node (lf 4362559517) (lf 1135017067730141212) (lf 4362559517) (lf 4362559517)) (node (lf 7181492323) (lf 12013142086) (lf 7181492323) (lf 7181492323)) (node (lf 2105473) (lf 8707908122574102265882) (lf 2105473) (lf 2105473))) (node (node (lf 4228128799) (lf 117661167542358) (lf 4228128799) (lf 4228128799)) (node (lf 1613893) (lf 1144024267790204968) (lf 1613893) (lf 1613893)) (node (lf 128108474212521) (lf 882780298319101960) (lf 128108474212521) (lf 128108474212521)) (node (lf 3408153) (lf 1071978764487606320) (lf 3408153) (lf 3408153)))) (node (node (node (lf 581639) (lf 3539297) (lf 140752253354076) (lf 581639)) (node (lf 57727649128457) (lf 864793392700719162) (lf 57727649128457) (lf 57727649128457)) (node (lf 121510330785989) (lf 1144039663100477540) (lf 121510330785989) (lf 121510330785989)) (node (lf 1007699) (lf 122055186694156) (lf 1007699) (lf 1007699))) (node (node (lf 29139004497941) (lf 139651064135806) (lf 29139004497941) (lf 29139004497941)) (node (lf 466967) (lf 8412426952121298173980) (lf 466967) (lf 466967)) (node (lf 1826911) (lf 1044933529773604884) (lf 1826911) (lf 1826911)) (node (lf 8389615723) (lf 9445732846229017837588) (lf 8389615723) (lf 8389615723))) (node (node (lf 102815008792731) (lf 131952938606636) (lf 102815008792731) (lf 102815008792731)) (node (lf 8389042205) (lf 9298185919634883772444) (lf 8389042205) (lf 8389042205)) (node (lf 15369789637) (lf 655411) (lf 15369789637) (lf 15369789637)) (node (lf 141304358969569) (lf 999887084515360800) (lf 141304358969569) (lf 141304358969569))) (node (node (lf 8191210140627843104918) (lf 131955758227542) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 98531217821735768159698950) (lf 131954818514988) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15906726115) (lf 1152996279988125704) (lf 15906726115) (lf 15906726115)) (node (lf 3522857) (lf 120959433146436) (lf 3522857) (lf 3522857)))) (node (node (node (lf 110512261111943) (lf 3309933) (lf 8707908159957497610334) (lf 110512261111943)) (node (lf 15704899756) (lf 125357748519012) (lf 15704899756) (lf 15704899756)) (node (lf 12618104422856248672278) (lf 9372063005305799114848) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 1859763) (lf 693635711173345300) (lf 1859763) (lf 1859763))) (node (node (lf 117110136348821) (lf 878297595318222876) (lf 117110136348821) (lf 117110136348821)) (node (lf 2023591) (lf 8264916049926136627228) (lf 2023591) (lf 2023591)) (node (lf 140202699579551) (lf 98417028759584) (lf 140202699579551) (lf 140202699579551)) (node (lf 8389501021) (lf 1071941381091885082) (lf 8389501021) (lf 8389501021))) (node (node (lf 1946378253) (lf 109964250480692) (lf 1946378253) (lf 1946378253)) (node (lf 8523341855) (lf 1080959578684112926) (lf 8523341855) (lf 8523341855)) (node (lf 61029808365639) (lf 15839158380) (lf 61029808365639) (lf 61029808365639)) (node (lf 9482770506747171700928) (lf 9445732852826087604256) (lf 9482770506747171700928) (lf 9482770506747171700928))) (node (node (lf 88521357631633) (lf 1117019164512288870) (lf 88521357631633) (lf 88521357631633)) (node (lf 1695939) (lf 9372080991117006307372) (lf 1695939) (lf 1695939)) (node (lf 139104396091627) (lf 8707529812508821061644) (lf 139104396091627) (lf 139104396091627)) (node (lf 3522871) (lf 655430) (lf 3522871) (lf 3522871)))) (node (node (node (lf 112710479126669) (lf 3506553) (lf 112710479126669) (lf 112710479126669)) (node (lf 61027123601455) (lf 131956697333860) (lf 61027123601455) (lf 61027123601455)) (node (lf 14832853147) (lf 806225706555179020) (lf 14832853147) (lf 14832853147)) (node (lf 16712114389) (lf 1044916484390125588) (lf 16712114389) (lf 16712114389))) (node (node (lf 10671546503) (lf 878304192522305566) (lf 10671546503) (lf 10671546503)) (node (lf 12416622745) (lf 8486340029205837201436) (lf 12416622745) (lf 12416622745)) (node (lf 70925010313249) (lf 122057803939888) (lf 70925010313249) (lf 70925010313249)) (node (lf 115457138711704186634747998) (lf 990876586591518746) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 86322065875085) (lf 131954483085370) (lf 86322065875085) (lf 86322065875085)) (node (lf 8657575969) (lf 1135039058096914462) (lf 8657575969) (lf 8657575969)) (node (lf 66527500738601) (lf 666607514862911496) (lf 66527500738601) (lf 66527500738601)) (node (lf 3326217) (lf 130849266253872) (lf 3326217) (lf 3326217))) (node (node (lf 123708011454617) (lf 109961632940060) (lf 123708011454617) (lf 123708011454617)) (node (lf 7449747535) (lf 9298276004821570879540) (lf 7449747535) (lf 7449747535)) (node (lf 61030076833839) (lf 882782497342357516) (lf 61030076833839) (lf 61030076833839)) (node (lf 3260741) (lf 1071977664975962182) (lf 3260741) (lf 3260741))))) (node (node (node (node (lf 13020315782) (lf 3490135) (lf 1153042459476590672) (lf 13020315782)) (node (lf 6912532515) (lf 1134999474738790440) (lf 6912532515) (lf 6912532515)) (node (lf 14698602707) (lf 9298276011418640646208) (lf 14698602707) (lf 14698602707)) (node (lf 141303419363565) (lf 1044912086343794700) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 1812111379) (lf 107214867136570) (lf 1812111379) (lf 1812111379)) (node (lf 417811) (lf 8264979098121896673304) (lf 417811) (lf 417811)) (node (lf 123709890928845) (lf 1153019920293822476) (lf 123709890928845) (lf 123709890928845)) (node (lf 13872528070710259515448) (lf 1044916484390387732) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 6789122479188201341064) (lf 131954482937896) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 8389091381) (lf 9150539909450900865052) (lf 8389091381) (lf 8389091381)) (node (lf 1876069) (lf 974918) (lf 1876069) (lf 1876069)) (node (lf 70927023808609) (lf 87966299324448) (lf 70927023808609) (lf 70927023808609))) (node (node (lf 6375596055) (lf 16107765955) (lf 6375596055) (lf 6375596055)) (node (lf 1459221259480481796) (lf 9298275998224501112872) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 136904835670185) (lf 1062924286098276360) (lf 136904835670185) (lf 136904835670185)) (node (lf 3195163) (lf 13153910852) (lf 3195163) (lf 3195163)))) (node (node (node (lf 1122313) (lf 3539301) (lf 140752387571806) (lf 1122313)) (node (lf 89464347826477860678582280) (lf 131953878761530) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 121510330671253) (lf 136355549610104) (lf 121510330671253) (lf 121510330671253)) (node (lf 111830139851395718072385586) (lf 140746884644876) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 46731190509573) (lf 878300893584719896) (lf 46731190509573) (lf 46731190509573)) (node (lf 1515699) (lf 9371657643955939688476) (lf 1515699) (lf 1515699)) (node (lf 53332690001951) (lf 135800021188634) (lf 53332690001951) (lf 53332690001951)) (node (lf 8523833403) (lf 8781713109969049321492) (lf 8523833403) (lf 8523833403))) (node (node (lf 981871590655615122) (lf 1144021519279570988) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 11658900736126495326236) (lf 1117024659453181980) (lf 11658900736126495326236) (lf 11658900736126495326236)) (node (lf 134705812644037) (lf 120952453726259) (lf 134705812644037) (lf 134705812644037)) (node (lf 141304358772929) (lf 120957017227296) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 1318945) (lf 1035951072684589152) (lf 1318945) (lf 1318945)) (node (lf 127556839309448) (lf 9298113870836938735660) (lf 127556839309448) (lf 127556839309448)) (node (lf 16846282987) (lf 8191345235418162102280) (lf 16846282987) (lf 16846282987)) (node (lf 3178801) (lf 130855037943876) (lf 3178801) (lf 3178801)))) (node (node (node (lf 110512261243017) (lf 3285391) (lf 8781713156148537688168) (lf 110512261243017)) (node (lf 1417261) (lf 138551888052348) (lf 1417261) (lf 1417261)) (node (lf 135254360342678) (lf 1144050660901109880) (lf 135254360342678) (lf 135254360342678)) (node (lf 8389599349) (lf 8707556838504631844884) (lf 8389599349) (lf 8389599349))) (node (node (lf 954862087519248530) (lf 878307490923020316) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 4362543157) (lf 1080959578549895196) (lf 4362543157) (lf 4362543157)) (node (lf 9371954918371161129118) (lf 1112511164489383968) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 139105067180253) (lf 8191237158922709663770) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 2214830101) (lf 1035935128759353396) (lf 2214830101) (lf 2214830101)) (node (lf 17114341567) (lf 8486313008707584557086) (lf 17114341567) (lf 17114341567)) (node (lf 131407277777123) (lf 1071977669606621276) (lf 131407277777123) (lf 131407277777123)) (node (lf 9482761497348356702400) (lf 107757508788272) (lf 9482761497348356702400) (lf 9482761497348356702400))) (node (node (lf 123705863954585) (lf 138554572824700) (lf 123705863954585) (lf 123705863954585)) (node (lf 1925315) (lf 8264979113515059462196) (lf 1925315) (lf 1925315)) (node (lf 139104396091565) (lf 693631313126834188) (lf 139104396091565) (lf 139104396091565)) (node (lf 3178813) (lf 129749620490310) (lf 3178813) (lf 3178813)))) (node (node (node (lf 112161729937549) (lf 3391869) (lf 112161729937549) (lf 112161729937549)) (node (lf 16040452263) (lf 139654084034686) (lf 16040452263) (lf 16040452263)) (node (lf 14698569883) (lf 135799081664524) (lf 14698569883) (lf 14698569883)) (node (lf 16980549813) (lf 882786896194338836) (lf 16980549813) (lf 16980549813))) (node (node (lf 1253401) (lf 963877533244899358) (lf 1253401) (lf 1253401)) (node (lf 16711688377) (lf 9371783744745506291740) (lf 16711688377) (lf 16711688377)) (node (lf 12987084341976316379168) (lf 135802839941188) (lf 12987084341976316379168) (lf 12987084341976316379168)) (node (lf 141304358985967) (lf 1153006175592775706) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 121506840682645) (lf 109964250579008) (lf 121506840682645) (lf 121506840682645)) (node (lf 141300197695649) (lf 7084360464600666636328) (lf 141300197695649) (lf 141300197695649)) (node (lf 128108608659657) (lf 8191020976244990836744) (lf 128108608659657) (lf 128108608659657)) (node (lf 3260685) (lf 129749620490288) (lf 3260685) (lf 3260685))) (node (node (lf 8265006124671624773776) (lf 131951865495580) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 647239) (lf 1080987068354265146) (lf 647239) (lf 647239)) (node (lf 13503584176538449985582) (lf 999876089398820876) (lf 13503584176538449985582) (lf 13503584176538449985582)) (node (lf 3162443) (lf 1153043558988234822) (lf 3162443) (lf 3162443))))) (node (node (node (node (lf 1409392645) (lf 3244381) (lf 1062977062656868432) (lf 1409392645)) (node (lf 11745419399) (lf 109962706681900) (lf 11745419399) (lf 11745419399)) (node (lf 51132995625029) (lf 1144031966519083094) (lf 51132995625029) (lf 51132995625029)) (node (lf 132507124990184) (lf 9395896332) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 10403111059) (lf 117660831580246) (lf 10403111059) (lf 10403111059)) (node (lf 1482805) (lf 1144024266716463128) (lf 1482805) (lf 1482805)) (node (lf 139103322218653) (lf 135799618535444) (lf 139103322218653) (lf 139103322218653)) (node (lf 141303956185273) (lf 122055723565076) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 828750302635278472) (lf 878300894926897196) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 4362510381) (lf 9371909845535072895004) (lf 4362510381) (lf 4362510381)) (node (lf 64328745918533) (lf 135804450734150) (lf 64328745918533) (lf 64328745918533)) (node (lf 70926889590849) (lf 1062937480237809696) (lf 70926889590849) (lf 70926889590849))) (node (node (lf 105014166282395) (lf 1008922877850550356) (lf 105014166282395) (lf 105014166282395)) (node (lf 954875284611965122) (lf 1080962878158569516) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 9150634525732254580904) (lf 8117450172732132589576) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3211553) (lf 1153029265336877124) (lf 3211553) (lf 3211553)))) (node (node (node (lf 1188972292462395396) (lf 3457383) (lf 8560289170271767347292) (lf 1188972292462395396)) (node (lf 12416524425) (lf 109964048859200) (lf 12416524425) (lf 12416524425)) (node (lf 990909030104334484) (lf 1080987070099095636) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 2007251) (lf 9445723834631716569100) (lf 2007251) (lf 2007251))) (node (node (lf 83418980840616371454885892) (lf 954870333587488792) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 2023609) (lf 1080956280014962716) (lf 2023609) (lf 2023609)) (node (lf 69825364451415) (lf 135800021450778) (lf 69825364451415) (lf 69825364451415)) (node (lf 17114816731) (lf 8560009910810986151962) (lf 17114816731) (lf 17114816731))) (node (node (lf 1286173) (lf 954870335063883822) (lf 1286173) (lf 1286173)) (node (lf 4362592315) (lf 9372062967922403770396) (lf 4362592315) (lf 4362592315)) (node (lf 16443613413) (lf 140749501890640) (lf 16443613413) (lf 16443613413)) (node (lf 141304224686305) (lf 130852622024736) (lf 141304224686305) (lf 141304224686305))) (node (node (lf 53330676293663) (lf 1135030264486920288) (lf 53330676293663) (lf 53330676293663)) (node (lf 745551) (lf 1080987067414741036) (lf 745551) (lf 745551)) (node (lf 1941613) (lf 5682263784414951669772) (lf 1941613) (lf 1941613)) (node (lf 3391797) (lf 8707854102468317904964) (lf 3391797) (lf 3391797)))) (node (node (node (lf 900812294652502150) (lf 3359091) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 7315234829) (lf 1008923973939626070) (lf 7315234829) (lf 7315234829)) (node (lf 6241869907) (lf 806229004821676040) (lf 6241869907) (lf 6241869907)) (node (lf 8389566565) (lf 87970862596116) (lf 8389566565) (lf 8389566565))) (node (node (lf 5838675991) (lf 1008913529384468508) (lf 5838675991) (lf 5838675991)) (node (lf 4362543145) (lf 8412526031313100505116) (lf 4362543145) (lf 4362543145)) (node (lf 53332690051153) (lf 12013060144) (lf 53332690051153) (lf 53332690051153)) (node (lf 139104664527069) (lf 9445615755937240875034) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 6241394717) (lf 1144021519816441908) (lf 6241394717) (lf 6241394717)) (node (lf 12819226783) (lf 8486340030305348829214) (lf 12819226783) (lf 12819226783)) (node (lf 9076870068535266394278) (lf 1062971565098647603) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3318163) (lf 1044942872669356080) (lf 3318163) (lf 3318163))) (node (node (lf 88521223381137) (lf 1144052856904466556) (lf 88521223381137) (lf 88521223381137)) (node (lf 15906480325) (lf 7822284277342989189172) (lf 15906480325) (lf 15906480325)) (node (lf 130307497500845) (lf 8191048000041778364428) (lf 130307497500845) (lf 130307497500845)) (node (lf 3350935) (lf 14898937926) (lf 3350935) (lf 3350935)))) (node (node (node (lf 148439304486918) (lf 3408255) (lf 148439304486918) (lf 148439304486918)) (node (lf 35737416622125) (lf 6641530511643681980440) (lf 35737416622125) (lf 35737416622125)) (node (lf 53332555767837) (lf 135799081844748) (lf 53332555767837) (lf 53332555767837)) (node (lf 9298276040562678857908) (lf 8560172037099036901396) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 10330320810210796666888) (lf 131954482855966) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 1531963) (lf 1080969474154692636) (lf 1531963) (lf 1531963)) (node (lf 141302345474209) (lf 13154312260) (lf 141302345474209) (lf 141302345474209)) (node (lf 141304358756543) (lf 129752707727386) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 990879889489084564) (lf 1026927930309902400) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 1153027620231119008) (lf 9297996775047603634216) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 132506789404841) (lf 693629112627183624) (lf 132506789404841) (lf 132506789404841)) (node (lf 3211535) (lf 15838576688) (lf 3211535) (lf 3211535))) (node (node (lf 12148121769) (lf 837756401773658142) (lf 12148121769) (lf 12148121769)) (node (lf 16040845519) (lf 1008916280579457088) (lf 16040845519) (lf 16040845519)) (node (lf 132507192058031) (lf 882782497476739084) (lf 132507192058031) (lf 132507192058031)) (node (lf 3211601) (lf 1071986461069115462) (lf 3211601) (lf 3211601)))))) (node (node (node (node (node (lf 155653) (lf 3375445) (lf 15838576720) (lf 155653)) (node (lf 125356406571176) (lf 1116979578671136798) (lf 125356406571176) (lf 125356406571176)) (node (lf 184724396580942) (lf 1080987068756918336) (lf 184724396580942) (lf 184724396580942)) (node (lf 9372026984762366017742) (lf 8560172032700990390284) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 87970662154376) (lf 107212585435160) (lf 87970662154376) (lf 87970662154376)) (node (lf 1369129474381430828) (lf 9297861658262689251352) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 12839492374438441861148) (lf 990890333708189708) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 2040055) (lf 990873288056553492) (lf 2040055) (lf 2040055))) (node (node (lf 88520954929301) (lf 878300894658461736) (lf 88520954929301) (lf 88520954929301)) (node (lf 1126004372998078618) (lf 1035937875927810076) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 140752589652128) (lf 1112516664463523908) (lf 140752589652128) (lf 140752589652128)) (node (lf 9445881521099733975230) (lf 9445723842328297963546) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 2214846491) (lf 1135014321366990912) (lf 2214846491) (lf 2214846491)) (node (lf 1614019) (lf 1035937876733116456) (lf 1614019) (lf 1614019)) (node (lf 132506789388457) (lf 8707556831907562078216) (lf 132506789388457) (lf 132506789388457)) (node (lf 3227925) (lf 1062970465587003440) (lf 3227925) (lf 3227925)))) (node (node (node (lf 4764803079) (lf 3440993) (lf 127558113624156) (lf 4764803079)) (node (lf 26940786663433) (lf 864790094165835828) (lf 26940786663433) (lf 26940786663433)) (node (lf 12544308438262509879316) (lf 1035953272043389028) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 958547) (lf 1071933684510752780) (lf 958547) (lf 958547))) (node (node (lf 29138736029715) (lf 16107724944) (lf 29138736029715) (lf 29138736029715)) (node (lf 16443154581) (lf 7084261378811794538524) (lf 16443154581) (lf 16443154581)) (node (lf 9298167940976811278492) (lf 135799618797588) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 1153058410315186360) (lf 8707854076080038838292) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 10404368998033204142098) (lf 963877534184423468) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 8389140509) (lf 9371954881531346681884) (lf 8389140509) (lf 8389140509)) (node (lf 15638241507) (lf 140746078863411) (lf 15638241507) (lf 15638241507)) (node (lf 141304359002337) (lf 1153009474127577120) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 122608365592731) (lf 1135023667417153620) (lf 122608365592731) (lf 122608365592731)) (node (lf 12027664488512300269574) (lf 9298023798844391161900) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 8255283307) (lf 1044909887320539144) (lf 8255283307) (lf 8255283307)) (node (lf 3522851) (lf 1062957271447371844) (lf 3522851) (lf 3522851)))) (node (node (node (lf 110510650499207) (lf 3195245) (lf 8781695135152958406748) (lf 110510650499207)) (node (lf 12550791341) (lf 1135012668878323776) (lf 12550791341) (lf 12550791341)) (node (lf 1761367) (lf 1135039062526099552) (lf 1761367) (lf 1761367)) (node (lf 2056403) (lf 8781713105571002810380) (lf 2056403) (lf 2056403))) (node (node (lf 99516339658901) (lf 1135014318682636312) (lf 99516339658901) (lf 99516339658901)) (node (lf 1564823) (lf 900814493943431196) (lf 1564823) (lf 1564823)) (node (lf 140202833862871) (lf 1112518860668239898) (lf 140202833862871) (lf 140202833862871)) (node (lf 70926889492573) (lf 999883785980215322) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 15944730714125) (lf 1135014320159031342) (lf 15944730714125) (lf 15944730714125)) (node (lf 8523341883) (lf 8264916051025648255006) (lf 8523341883) (lf 8523341883)) (node (lf 57731273482311) (lf 16577708126) (lf 57731273482311) (lf 57731273482311)) (node (lf 141303956119745) (lf 9445723845626832846880) (lf 141303956119745) (lf 141303956119745))) (node (node (lf 10625756967207516225560) (lf 1135032463510175844) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 1679555) (lf 1144046258291195948) (lf 1679555) (lf 1679555)) (node (lf 1639370194860933164) (lf 81373255860236) (lf 1639370194860933164) (lf 1639370194860933164)) (node (lf 3424567) (lf 8707908145663846449220) (lf 3424567) (lf 3424567)))) (node (node (node (lf 147337511141389) (lf 3424633) (lf 147337511141389) (lf 147337511141389)) (node (lf 1433647) (lf 1117015862554853472) (lf 1433647) (lf 1433647)) (node (lf 14967087323) (lf 12013600776) (lf 14967087323) (lf 14967087323)) (node (lf 7852433461) (lf 9932505108) (lf 7852433461) (lf 7852433461))) (node (node (lf 14429659287) (lf 878296495940796446) (lf 14429659287) (lf 14429659287)) (node (lf 8120639513) (lf 900822190524940316) (lf 8120639513) (lf 8120639513)) (node (lf 70925010329633) (lf 2023472) (lf 70925010329633) (lf 70925010329633)) (node (lf 1139548161054703836) (lf 1062934181703106586) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 88521223397525) (lf 1008913531397734458) (lf 88521223397525) (lf 88521223397525)) (node (lf 4362543153) (lf 1144024267119116318) (lf 4362543153) (lf 4362543153)) (node (lf 66527500755045) (lf 8559919828922833928200) (lf 66527500755045) (lf 66527500755045)) (node (lf 3178761) (lf 120952453644336) (lf 3178761) (lf 3178761))) (node (node (lf 123708011454621) (lf 711654512695427100) (lf 123708011454621) (lf 123708011454621)) (node (lf 1062970472097415308) (lf 1080987067951611956) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 9298226494919463764140) (lf 7231844329804901122060) (lf 9298226494919463764140) (lf 9298226494919463764140)) (node (lf 3178821) (lf 999920069864292422) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 1204359) (lf 3408215) (lf 1044956066809086032) (lf 1204359)) (node (lf 1368103) (lf 109962438246440) (lf 1368103) (lf 1368103)) (node (lf 14430150867) (lf 1117024661869101120) (lf 14430150867) (lf 14430150867)) (node (lf 9372026984762097385646) (lf 9395814412) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 10738606216) (lf 107213927612460) (lf 10738606216) (lf 10738606216)) (node (lf 434227) (lf 8486313005409049673752) (lf 434227) (lf 434227)) (node (lf 139103053766869) (lf 1044912087350706188) (lf 139103053766869) (lf 139103053766869)) (node (lf 2039929) (lf 9932767252) (lf 2039929) (lf 2039929))) (node (node (lf 101715631349909) (lf 954870334661230632) (lf 101715631349909) (lf 101715631349909)) (node (lf 8389140539) (lf 1144024266984898588) (lf 8389140539) (lf 8389140539)) (node (lf 6913024035) (lf 16576544838) (lf 6913024035) (lf 6913024035)) (node (lf 70927023841401) (lf 8781695098869074690074) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 6375612447) (lf 123158725681248) (lf 6375612447) (lf 6375612447)) (node (lf 55531042021381) (lf 1080987067146305576) (lf 55531042021381) (lf 55531042021381)) (node (lf 136905372803273) (lf 9127198728) (lf 136905372803273) (lf 136905372803273)) (node (lf 3490073) (lf 1062977062656868400) (lf 3490073) (lf 3490073)))) (node (node (node (lf 10134560903) (lf 3375461) (lf 127558247841886) (lf 10134560903)) (node (lf 57728185999369) (lf 109963646206010) (lf 57728185999369) (lf 57728185999369)) (node (lf 121510330785941) (lf 131956832010342) (lf 121510330785941) (lf 121510330785941)) (node (lf 811091) (lf 127552744914956) (lf 811091) (lf 811091))) (node (node (lf 46731190542357) (lf 878287699444989976) (lf 46731190542357) (lf 46731190542357)) (node (lf 516119) (lf 1080950782456741916) (lf 516119) (lf 516119)) (node (lf 53332690034775) (lf 1071955127537877012) (lf 53332690034775) (lf 53332690034775)) (node (lf 8389615707) (lf 8707908119275567382548) (lf 8389615707) (lf 8389615707))) (node (node (lf 102814874558611) (lf 131954482970668) (lf 102814874558611) (lf 102814874558611)) (node (lf 8388976669) (lf 9371972895929856196636) (lf 8388976669) (lf 8388976669)) (node (lf 134706081112293) (lf 1466448) (lf 134706081112293) (lf 134706081112293)) (node (lf 141304358969537) (lf 1044923081460154400) (lf 141304358969537) (lf 141304358969537))) (node (node (lf 999903581619609754) (lf 1135024766928781398) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 128106595131529) (lf 1144024268058640428) (lf 128106595131529) (lf 128106595131529)) (node (lf 16846266603) (lf 120955406614536) (lf 16846266603) (lf 16846266603)) (node (lf 3440943) (lf 122058944790596) (lf 3440943) (lf 3440943)))) (node (node (node (lf 92919001391241) (lf 3342701) (lf 8781695136252470034526) (lf 92919001391241)) (node (lf 128655344124076) (lf 126457260146790) (lf 128655344124076) (lf 128655344124076)) (node (lf 122609976631447) (lf 9372081019704308629600) (lf 122609976631447) (lf 122609976631447)) (node (lf 1728691) (lf 693635711844433940) (lf 1728691) (lf 1728691))) (node (node (lf 810733705035423890) (lf 878300893853155356) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 2023575) (lf 1080958479038251036) (lf 2023575) (lf 2023575)) (node (lf 9371954918371161194702) (lf 135800424103968) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 114852675792889672658419804) (lf 882790194729222170) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 51129237069837) (lf 954870335466537012) (lf 51129237069837) (lf 51129237069837)) (node (lf 12953575611) (lf 6862999530218191224862) (lf 12953575611) (lf 12953575611)) (node (lf 61029808136231) (lf 15973376110) (lf 61029808136231) (lf 61029808136231)) (node (lf 9482770506747171569856) (lf 8707908125872637149216) (lf 9482770506747171569856) (lf 9482770506747171569856))) (node (node (lf 106113677910173) (lf 1135033563021803622) (lf 106113677910173) (lf 106113677910173)) (node (lf 1794255) (lf 8486313017503677579310) (lf 1794255) (lf 1794255)) (node (lf 139104396091621) (lf 5903651734897633214476) (lf 139104396091621) (lf 139104396091621)) (node (lf 3359035) (lf 120952453726278) (lf 3359035) (lf 3359035)))) (node (node (node (lf 112711552868493) (lf 3539321) (lf 112711552868493) (lf 112711552868493)) (node (lf 7449485359) (lf 1135032460087623780) (lf 7449485359) (lf 7449485359)) (node (lf 14967070931) (lf 806229005090111500) (lf 14967070931) (lf 14967070931)) (node (lf 16712114357) (lf 1062930883168043028) (lf 16712114357) (lf 16712114357))) (node (node (lf 14429708439) (lf 878307491057238046) (lf 14429708439) (lf 14429708439)) (node (lf 16711622837) (lf 1080966175619760156) (lf 16711622837) (lf 16711622837)) (node (lf 70925010214945) (lf 135804584968240) (lf 70925010214945) (lf 70925010214945)) (node (lf 115457138711704186634747966) (lf 999883785980477466) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 121506572230805) (lf 1116999922454822970) (lf 121506572230805) (lf 121506572230805)) (node (lf 70922862469153) (lf 1080958479843557416) (lf 70922862469153) (lf 70922862469153)) (node (lf 1621361843598295080) (lf 7231790284410349322248) (lf 1621361843598295080) (lf 1621361843598295080)) (node (lf 3178765) (lf 655408) (lf 3178765) (lf 3178765))) (node (node (lf 123708011454609) (lf 954848892573876252) (lf 123708011454609) (lf 123708011454609)) (node (lf 663631) (lf 1008916280176803898) (lf 663631) (lf 663631)) (node (lf 69826438291503) (lf 76970511958028) (lf 69826438291503) (lf 69826438291503)) (node (lf 3342661) (lf 1153042459476590662) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 872488965) (lf 3539287) (lf 1044957166320730192) (lf 872488965)) (node (lf 6912598055) (lf 810742500590780460) (lf 6912598055) (lf 6912598055)) (node (lf 14430134419) (lf 9372062987713613070400) (lf 14430134419) (lf 14430134419)) (node (lf 141303419363561) (lf 1062926485121712140) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 10134659219) (lf 107215269789760) (lf 10134659219) (lf 10134659219)) (node (lf 1482931) (lf 8486340027006813945880) (lf 1482931) (lf 1482931)) (node (lf 139103322218709) (lf 806229005626982420) (lf 139103322218709) (lf 139103322218709)) (node (lf 13872496543863466164280) (lf 1071938082557263892) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 720660063086346376) (lf 1116999921246863400) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 3959791645) (lf 9298113862040845713436) (lf 3959791645) (lf 3959791645)) (node (lf 59930162520133) (lf 2023494) (lf 59930162520133) (lf 59930162520133)) (node (lf 70927023808577) (lf 10737811488) (lf 70927023808577) (lf 70927023808577))) (node (node (lf 6375858207) (lf 136352865214584) (lf 6375858207) (lf 6375858207)) (node (lf 11953940565910645915652) (lf 9372080988917983051816) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 9150666052579048063176) (lf 882780298453483528) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3277083) (lf 990899676335620164) (lf 3277083) (lf 3277083)))) (node (node (node (lf 22541666164743) (lf 3359079) (lf 130857453863016) (lf 22541666164743)) (node (lf 11342766217) (lf 1116994971833925690) (lf 11342766217) (lf 11342766217)) (node (lf 134705007206549) (lf 139654084493438) (lf 134705007206549) (lf 134705007206549)) (node (lf 2023669) (lf 8191345237617185357836) (lf 2023669) (lf 2023669))) (node (node (lf 46732801187861) (lf 878304192119652376) (lf 46732801187861) (lf 46732801187861)) (node (lf 1564857) (lf 6420223628153316507676) (lf 1564857) (lf 1564857)) (node (lf 69825498701903) (lf 1112496870435356698) (lf 69825498701903) (lf 69825498701903)) (node (lf 17114833147) (lf 7231844337501482516506) (lf 17114833147) (lf 17114833147))) (node (node (lf 981886983952629915) (lf 878300895061114926) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 11658900732827557789724) (lf 1135039057962696732) (lf 11658900732827557789724) (lf 11658900732827557789724)) (node (lf 16443580645) (lf 120954265763920) (lf 16443580645) (lf 16443580645)) (node (lf 141304224751857) (lf 122056528871456) (lf 141304224751857) (lf 141304224751857))) (node (node (lf 18144022470681) (lf 131956428505155) (lf 18144022470681) (lf 18144022470681)) (node (lf 127556839309448) (lf 8265105209906579554348) (lf 127556839309448) (lf 127556839309448)) (node (lf 1958123) (lf 8707854069482969071624) (lf 1958123) (lf 1958123)) (node (lf 3211569) (lf 140750642741316) (lf 3211569) (lf 3211569)))) (node (node (node (lf 756688309946753158) (lf 3309935) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 3288702989) (lf 139651399680126) (lf 3288702989) (lf 3288702989)) (node (lf 135254830145686) (lf 1144052859924365436) (lf 135254830145686) (lf 135254830145686)) (node (lf 8121131109) (lf 8781343814799604269076) (lf 8121131109) (lf 8121131109))) (node (node (lf 954862087519273109) (lf 109964250284060) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 3825639465) (lf 6862999529118679597084) (lf 3825639465) (lf 3825639465)) (node (lf 9371954918370892693662) (lf 1112516662047604768) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 141304224719085) (lf 8560172040397571784730) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 51129505521685) (lf 131954483036212) (lf 51129505521685) (lf 51129505521685)) (node (lf 12819325103) (lf 1080962877219045406) (lf 12819325103) (lf 12819325103)) (node (lf 131407277777063) (lf 1112519964609069148) (lf 131407277777063) (lf 131407277777063)) (node (lf 3162371) (lf 13153894448) (lf 3162371) (lf 3162371))) (node (node (lf 106113677910161) (lf 139654084452478) (lf 106113677910161) (lf 106113677910161)) (node (lf 1925339) (lf 8486340042399976734772) (lf 1925339) (lf 1925339)) (node (lf 132507057627309) (lf 693631313797922828) (lf 132507057627309) (lf 132507057627309)) (node (lf 3277117) (lf 130849266335814) (lf 3277117) (lf 3277117)))) (node (node (node (lf 918828892453732493) (lf 3416479) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 16040583343) (lf 1135043455203901560) (lf 16040583343) (lf 16040583343)) (node (lf 16846119067) (lf 882803942651101196) (lf 16846119067) (lf 16846119067)) (node (lf 16443547861) (lf 107762072190996) (lf 16443547861) (lf 16443547861))) (node (node (lf 13745439023113) (lf 1008913529518686238) (lf 13745439023113) (lf 13745439023113)) (node (lf 12416524441) (lf 900825489059872796) (lf 12416524441) (lf 12416524441)) (node (lf 141302345490653) (lf 135802840023108) (lf 141302345490653) (lf 141302345490653)) (node (lf 141304358985951) (lf 120956614574106) (lf 141304358985951) (lf 141304358985951))) (node (node (lf 121506840682637) (lf 954870336271843392) (lf 121506840682637) (lf 121506840682637)) (node (lf 106115624272032) (lf 8486313014205142695976) (lf 106115624272032) (lf 106115624272032)) (node (lf 128108608659625) (lf 8707529810309797806088) (lf 128108608659625) (lf 128108608659625)) (node (lf 3293453) (lf 14764703792) (lf 3293453) (lf 3293453))) (node (node (lf 8265006124671624741008) (lf 1116978479159509020) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 7449862223) (lf 1080989267377553466) (lf 7449862223) (lf 7449862223)) (node (lf 140203907735787) (lf 1044912086343614476) (lf 140203907735787) (lf 140203907735787)) (node (lf 3195211) (lf 1062977062656868422) (lf 3195211) (lf 3195211))))) (node (node (node (node (lf 4630618117) (lf 3277149) (lf 1153049056546455632) (lf 4630618117)) (node (lf 15503581351) (lf 131952939237420) (lf 15503581351) (lf 15503581351)) (node (lf 64327672045637) (lf 131956429357152) (lf 64327672045637) (lf 64327672045637)) (node (lf 140753663541484) (lf 990868890010124300) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 14161207443) (lf 123158389719136) (lf 14161207443) (lf 14161207443)) (node (lf 3825639445) (lf 1080987066072563736) (lf 3825639445) (lf 3825639445)) (node (lf 139103053717661) (lf 882803943187972116) (lf 139103053717661) (lf 139103053717661)) (node (lf 1153058410315284712) (lf 127553281785876) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 828750302635262088) (lf 878304193461829676) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 4362510365) (lf 8412724189696705167388) (lf 4362510365) (lf 4362510365)) (node (lf 107598678076773038304280644) (lf 122057803939910) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 70926889394241) (lf 882793493264105504) (lf 70926889394241) (lf 70926889394241))) (node (node (lf 122606352326811) (lf 1026937276360065108) (lf 122606352326811) (lf 122606352326811)) (node (lf 1026932878649893058) (lf 9297969755648862617644) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 9150666052578913616040) (lf 8191237149027105013768) (lf 9150666052578913616040) (lf 9150666052578913616040)) (node (lf 3277089) (lf 13153992772) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1188972293469052934) (lf 3539303) (lf 8707863122861712195676) (lf 1188972293469052934)) (node (lf 15637881001) (lf 954868683783176256) (lf 15637881001) (lf 15637881001)) (node (lf 1098999269653364884) (lf 1135039061720793172) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 2007219) (lf 8560289126291302236172) (lf 2007219) (lf 2007219))) (node (node (lf 99516071190675) (lf 1008913529116033048) (lf 99516071190675) (lf 99516071190675)) (node (lf 1564851) (lf 9150341751067296202780) (lf 1564851) (lf 1564851)) (node (lf 52232909938719) (lf 12013748250) (lf 52232909938719) (lf 52232909938719)) (node (lf 17114816699) (lf 882790193923751962) (lf 17114816699) (lf 17114816699))) (node (node (lf 18143888236565) (lf 1008913530592428078) (lf 18143888236565) (lf 18143888236565)) (node (lf 4362592303) (lf 9372080982320913285148) (lf 4362592303) (lf 4362592303)) (node (lf 15906676933) (lf 140754065293392) (lf 15906676933) (lf 15906676933)) (node (lf 141304224686273) (lf 140748226822176) (lf 141304224686273) (lf 141304224686273))) (node (node (lf 53328528777241) (lf 1144037463741677664) (lf 53328528777241) (lf 53328528777241)) (node (lf 876623) (lf 9298167914032467279916) (lf 876623) (lf 876623)) (node (lf 68726792478821) (lf 5903624713299868942348) (lf 68726792478821) (lf 68726792478821)) (node (lf 3424565) (lf 8781641078763290329156) (lf 3424565) (lf 3424565)))) (node (node (node (lf 900812294652559497) (lf 3391859) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 1417357) (lf 131955757809750) (lf 1417357) (lf 1417357)) (node (lf 8255152219) (lf 1112473779482869768) (lf 8255152219) (lf 8255152219)) (node (lf 8389566549) (lf 8117288049742616723476) (lf 8389566549) (lf 8389566549))) (node (node (lf 5838725143) (lf 131954482839580) (lf 5838725143) (lf 5838725143)) (node (lf 4362543129) (lf 8486313007608072929308) (lf 4362543129) (lf 4362543129)) (node (lf 70925010329693) (lf 16576462896) (lf 70925010329693) (lf 70925010329693)) (node (lf 9445872513900345131228) (lf 84667764621338) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 1946329101) (lf 878307492936286266) (lf 1946329101) (lf 1946329101)) (node (lf 17114325167) (lf 1080966175753977886) (lf 17114325167) (lf 17114325167)) (node (lf 1108013067185963174) (lf 5682227753418909384712) (lf 1108013067185963174) (lf 1108013067185963174)) (node (lf 3326211) (lf 1062957271447273520) (lf 3326211) (lf 3326211))) (node (node (lf 106113677893785) (lf 711652313672171544) (lf 106113677893785) (lf 106113677893785)) (node (lf 13758931085) (lf 7896071253637961613364) (lf 13758931085) (lf 13758931085)) (node (lf 9298240007368016167116) (lf 8559982881516640485388) (lf 9298240007368016167116) (lf 9298240007368016167116)) (node (lf 3375425) (lf 15570108486) (lf 3375425) (lf 3375425)))) (node (node (node (lf 148439304617990) (lf 3441023) (lf 148439304617990) (lf 148439304617990)) (node (lf 35737416622121) (lf 6862891440528599253016) (lf 35737416622121) (lf 35737416622121)) (node (lf 68725987057693) (lf 9395658764) (lf 68725987057693) (lf 68725987057693)) (node (lf 991351) (lf 8707745989688981749780) (lf 991351) (lf 991351))) (node (node (lf 10330428900450345598996) (lf 1116999920575774750) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 11585104751532957909018) (lf 9371810766343270563868) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 140752589668572) (lf 16577495108) (lf 140752589668572) (lf 140752589668572)) (node (lf 140204578824415) (lf 140747824168986) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 990879889489084556) (lf 1035935129564659776) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 140750441873568) (lf 8265006128515753967656) (lf 140750441873568) (lf 140750441873568)) (node (lf 136904835915977) (lf 7231817306008113594376) (lf 136904835915977) (lf 136904835915977)) (node (lf 3244303) (lf 15972810800) (lf 3244303) (lf 3244303))) (node (node (lf 15369347241) (lf 954849992085504030) (lf 15369347241) (lf 15369347241)) (node (lf 15973728463) (lf 131954818678848) (lf 15973728463) (lf 15973728463)) (node (lf 140203907735759) (lf 882782498147827724) (lf 140203907735759) (lf 140203907735759)) (node (lf 3244369) (lf 1153051255569743942) (lf 3244369) (lf 3244369)))))) (node (node (node (node (node (lf 155655) (lf 3391829) (lf 15972810832) (lf 155655)) (node (lf 15302230184) (lf 1134993977180651550) (lf 15302230184) (lf 15302230184)) (node (lf 22549364817) (lf 9150593972437638709312) (lf 22549364817) (lf 22549364817)) (node (lf 9372026984762366017710) (lf 8707745985290935238668) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 87970662154376) (lf 107212853870620) (lf 87970662154376) (lf 87970662154376)) (node (lf 1369129474381430824) (lf 1080958478769815576) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 12839492372788973043740) (lf 1112510063635562508) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 2089207) (lf 1044916484390305812) (lf 2089207) (lf 2089207))) (node (node (lf 84122774184073) (lf 878304193193394216) (lf 84122774184073) (lf 84122774184073)) (node (lf 4362559541) (lf 131954818383900) (lf 4362559541) (lf 4362559541)) (node (lf 6913040483) (lf 1071964475467087940) (lf 6913040483) (lf 6913040483)) (node (lf 9445881518900173848766) (lf 8560289133987883630618) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 52229017165851) (lf 1144021520621748288) (lf 52229017165851) (lf 52229017165851)) (node (lf 1728707) (lf 131954818482216) (lf 1728707) (lf 1728707)) (node (lf 136904835899593) (lf 8781343808202534502408) (lf 136904835899593) (lf 136904835899593)) (node (lf 3277077) (lf 1071977664975962160) (lf 3277077) (lf 3277077)))) (node (node (node (lf 188423) (lf 3490145) (lf 129757136912476) (lf 188423)) (node (lf 57727112241161) (lf 109963243552820) (lf 57727112241161) (lf 57727112241161)) (node (lf 12544308434414017740820) (lf 131956697792612) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 958515) (lf 1152998479011381260) (lf 958515) (lf 958515))) (node (node (lf 46730922074131) (lf 136352529252472) (lf 46730922074131) (lf 46730922074131)) (node (lf 1098979476296319124) (lf 7895918118056491204636) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 9298154428528259072156) (lf 12013699092) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 2056315) (lf 8781641052375011262484) (lf 2056315) (lf 2056315))) (node (node (lf 10404369013426501156891) (lf 1008913530458210348) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 3557138461) (lf 1080989265364287516) (lf 3557138461) (lf 3557138461)) (node (lf 130307497681093) (lf 140746079264838) (lf 130307497681093) (lf 130307497681093)) (node (lf 141304359002305) (lf 10738073632) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 855771900802187414) (lf 1144030866671910996) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 12027736546106338197510) (lf 9371810775139363586092) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 13355992209000642732130) (lf 1152996279988043784) (lf 13355992209000642732130) (lf 13355992209000642732130)) (node (lf 3375401) (lf 1071964470836330564) (lf 3375401) (lf 3375401)))) (node (node (node (lf 92919001325703) (lf 3244397) (lf 9445777921807710224476) (lf 92919001325703)) (node (lf 15772115117) (lf 1144019868133081152) (lf 15772115117) (lf 15772115117)) (node (lf 52232641470535) (lf 1144046261780856928) (lf 52232641470535) (lf 52232641470535)) (node (lf 2056371) (lf 693635709696950292) (lf 2056371) (lf 2056371))) (node (node (lf 117108525703317) (lf 878288799225069596) (lf 117108525703317) (lf 117108525703317)) (node (lf 2023615) (lf 7822194192156302082076) (lf 2023615) (lf 2023615)) (node (lf 140202833862815) (lf 135800423841824) (lf 140202833862815) (lf 140202833862815)) (node (lf 8658067565) (lf 1044919782925008922) (lf 8658067565) (lf 8658067565))) (node (node (lf 1946378261) (lf 878304193998700596) (lf 1946378261) (lf 1946378261)) (node (lf 4228243487) (lf 1080958479172468766) (lf 4228243487) (lf 4228243487)) (node (lf 61029942616135) (lf 15570108467) (lf 61029942616135) (lf 61029942616135)) (node (lf 141303419248833) (lf 8560289137286418513952) (lf 141303419248833) (lf 141303419248833))) (node (node (lf 10625756967207516209176) (lf 1144039662764933220) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 1794253) (lf 9298276000423524368428) (lf 1794253) (lf 1794253)) (node (lf 1639378441399517228) (lf 8117234002149041668108) (lf 1639378441399517228) (lf 1639378441399517228)) (node (lf 3473719) (lf 8781695121958818873412) (lf 3473719) (lf 3473719)))) (node (node (node (lf 1206988891270258692) (lf 3449251) (lf 1206988891270258692) (lf 1206988891270258692)) (node (lf 3288719399) (lf 1135030261064368224) (lf 3288719399) (lf 3288719399)) (node (lf 14832853203) (lf 999897532694511624) (lf 14832853203) (lf 14832853203)) (node (lf 16980582645) (lf 990873288056373268) (lf 16980582645) (lf 16980582645))) (node (node (lf 10671546515) (lf 878297595452440606) (lf 10671546515) (lf 10671546515)) (node (lf 12953526453) (lf 8264979100320919928860) (lf 12953526453) (lf 12953526453)) (node (lf 70925010313297) (lf 120952453488688) (lf 70925010313297) (lf 70925010313297)) (node (lf 1153060609204256988) (lf 1153006175592693786) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 88521223397517) (lf 1026927929907249210) (lf 88521223397517) (lf 88521223397517)) (node (lf 4362477601) (lf 1080987066475216926) (lf 4362477601) (lf 4362477601)) (node (lf 57731273498665) (lf 8707493781512778776584) (lf 57731273498665) (lf 57731273498665)) (node (lf 3211529) (lf 122052099489840) (lf 3211529) (lf 3211529))) (node (node (lf 106113677861009) (lf 756690508969213980) (lf 106113677861009) (lf 106113677861009)) (node (lf 5436465223) (lf 1080989266974900276) (lf 5436465223) (lf 5436465223)) (node (lf 9298240007367613317292) (lf 87970325725196) (lf 9298240007367613317292) (lf 9298240007367613317292)) (node (lf 3195205) (lf 1044956066809086022) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 1597575) (lf 3424599) (lf 1062970465587003472) (lf 1597575)) (node (lf 3154452519) (lf 1008898685172187176) (lf 3154452519) (lf 3154452519)) (node (lf 14698586323) (lf 1135039060378615872) (lf 14698586323) (lf 14698586323)) (node (lf 9372022478413690945710) (lf 990868890010042380) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 87970662154376) (lf 107214061830190) (lf 87970662154376) (lf 87970662154376)) (node (lf 483379) (lf 9297969744653746339864) (lf 483379) (lf 483379)) (node (lf 121510733455517) (lf 1112516660705427468) (lf 121510733455517) (lf 121510733455517)) (node (lf 13872528070710259515496) (lf 990873288056635412) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 101715094446217) (lf 1026927928699289640) (lf 101715094446217) (lf 101715094446217)) (node (lf 3959857197) (lf 8412670146501176623132) (lf 3959857197) (lf 3959857197)) (node (lf 15504023779) (lf 573491) (lf 15504023779) (lf 15504023779)) (node (lf 70927023841377) (lf 8781713113267584204826) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 52228882915351) (lf 125357748936804) (lf 52228882915351) (lf 52228882915351)) (node (lf 1459221260487139394) (lf 9298167911833444024360) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 136905372803241) (lf 990866690986606600) (lf 136905372803241) (lf 136905372803241)) (node (lf 3522841) (lf 1071984262045827120) (lf 3522841) (lf 3522841)))) (node (node (node (lf 11208302727) (lf 3391845) (lf 129757271130206) (lf 11208302727)) (node (lf 10920940896786848227366) (lf 954865385248292922) (lf 10920940896786848227366) (lf 10920940896786848227366)) (node (lf 117112149942421) (lf 1117019164847833190) (lf 117112149942421) (lf 117112149942421)) (node (lf 811059) (lf 129751768203276) (lf 811059) (lf 811059))) (node (node (lf 29138736029701) (lf 878288798956634136) (lf 29138736029701) (lf 29138736029701)) (node (lf 319511) (lf 9150296715071022415900) (lf 319511) (lf 319511)) (node (lf 69825498701915) (lf 1153057304226037780) (lf 69825498701915) (lf 69825498701915)) (node (lf 8389615675) (lf 8781695095570539806740) (lf 8389615675) (lf 8389615675))) (node (node (lf 120409073885339) (lf 1116999921515298860) (lf 120409073885339) (lf 120409073885339)) (node (lf 11658630516849915559964) (lf 1080990364875931676) (lf 11658630516849915559964) (lf 11658630516849915559964)) (node (lf 130307766132933) (lf 974928) (lf 130307766132933) (lf 130307766132933)) (node (lf 141304358904033) (lf 1071944679627030560) (lf 141304358904033) (lf 141304358904033))) (node (node (lf 999903581619609750) (lf 1144031966183538774) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 15570903236) (lf 8265096202707324796972) (lf 15570903236) (lf 15570903236)) (node (lf 1941739) (lf 129751499767816) (lf 1941739) (lf 1941739)) (node (lf 3457327) (lf 127556503011396) (lf 3457327) (lf 3457327)))) (node (node (node (lf 110511187435657) (lf 3162479) (lf 9445777922907221852254) (lf 110511187435657)) (node (lf 15704998060) (lf 16107765904) (lf 15704998060) (lf 15704998060)) (node (lf 135254830145746) (lf 1135039062794535012) (lf 135254830145746) (lf 135254830145746)) (node (lf 9224480056518695862450) (lf 84672327663636) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 954848893111279762) (lf 837755297094647836) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 9076653869361316282518) (lf 9297933718055750565916) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 8265145767599913156766) (lf 12013797408) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 141304224768237) (lf 107762474844186) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 6241361947) (lf 1008913530995081268) (lf 6241361947) (lf 6241361947)) (node (lf 12953575599) (lf 7084360459103108497438) (lf 12953575599) (lf 12953575599)) (node (lf 108203214782563847118798886) (lf 1112511168515915868) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 9482770506746634698944) (lf 9445804910420125663264) (lf 9482770506746634698944) (lf 9482770506746634698944))) (node (node (lf 88521357598865) (lf 1144040762276560998) (lf 88521357598865) (lf 88521357598865)) (node (lf 1925327) (lf 1144024268192858158) (lf 1925327) (lf 1925327)) (node (lf 132507057823949) (lf 693631311650439180) (lf 132507057823949) (lf 132507057823949)) (node (lf 3391803) (lf 122052099571782) (lf 3391803) (lf 3391803)))) (node (node (node (lf 94568470151309) (lf 3187075) (lf 94568470151309) (lf 94568470151309)) (node (lf 7449600047) (lf 136355549151352) (lf 7449600047) (lf 7449600047)) (node (lf 16846151899) (lf 1112473779751305228) (lf 16846151899) (lf 16846151899)) (node (lf 16980549861) (lf 1071938082557001748) (lf 16980549861) (lf 16980549861))) (node (node (lf 14429642887) (lf 109964250300446) (lf 14429642887) (lf 14429642887)) (node (lf 12953526441) (lf 9150422815860589019164) (lf 12953526441) (lf 12953526441)) (node (lf 12987084341976450695200) (lf 135805256138800) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 115457138711704186634616894) (lf 1044919782925271066) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 121506572230797) (lf 1135014320964337722) (lf 121506572230797) (lf 121506572230797)) (node (lf 96718788228421268019740704) (lf 6641611585233067819048) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 132506789404901) (lf 81372987424776) (lf 132506789404901) (lf 132506789404901)) (node (lf 3195149) (lf 120952453726256) (lf 3195149) (lf 3195149))) (node (node (lf 8264866511433774596240) (lf 1008892088102420508) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 6375989319) (lf 131954818629690) (lf 6375989319) (lf 6375989319)) (node (lf 13503584176538450182222) (lf 9395634188) (lf 13503584176538450182222) (lf 13503584176538450182222)) (node (lf 3162439) (lf 1044957166320730182) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 1409359877) (lf 3178845) (lf 1071978764487606352) (lf 1409359877)) (node (lf 11745435815) (lf 837764098355052588) (lf 11745435815) (lf 11745435815)) (node (lf 8043744303020015894674) (lf 9372081002112122585152) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 141303419347177) (lf 1071933684510670860) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 10403094675) (lf 13423370384) (lf 10403094675) (lf 10403094675)) (node (lf 1532083) (lf 9297996766251510611992) (lf 1532083) (lf 1532083)) (node (lf 123709890928797) (lf 1112473780288176148) (lf 123709890928797) (lf 123709890928797)) (node (lf 13872528070710259417144) (lf 1153002877057892372) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 828750302635278484) (lf 1135014319756378152) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 8389091373) (lf 8265105201110486532124) (lf 8389091373) (lf 8389091373)) (node (lf 64328745951333) (lf 120952453644339) (lf 64328745951333) (lf 64328745951333)) (node (lf 70927023611969) (lf 990879885126139936) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 86441664369572614550798358) (lf 138551888470140) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 125907840344261) (lf 6862999537914772619308) (lf 125907840344261) (lf 125907840344261)) (node (lf 9150666052579048063144) (lf 882780299124572168) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3440927) (lf 1044942872669372484) (lf 3440927) (lf 3440927)))) (node (node (node (lf 22541666164741) (lf 3408231) (lf 130857722298476) (lf 22541666164741)) (node (lf 15637749927) (lf 1135009370343440442) (lf 15637749927) (lf 15637749927)) (node (lf 134704470204565) (lf 1144050658216755320) (lf 134704470204565) (lf 134704470204565)) (node (lf 2056437) (lf 8707854071681992327180) (lf 2056437) (lf 2056437))) (node (node (lf 83417800140907063963435012) (lf 878307490654584856) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1515687) (lf 6862945485923151052828) (lf 1515687) (lf 1515687)) (node (lf 53332689936415) (lf 98416626024474) (lf 53332689936415) (lf 53332689936415)) (node (lf 16980599019) (lf 87971265249306) (lf 16980599019) (lf 16980599019))) (node (node (lf 981886983818403986) (lf 878307492130979886) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 11658900736126092673052) (lf 1144046257217454108) (lf 11658900736126092673052) (lf 11658900736126092673052)) (node (lf 15638241477) (lf 135804584968272) (lf 15638241477) (lf 15638241477)) (node (lf 141304224751841) (lf 127554087092256) (lf 141304224751841) (lf 141304224751841))) (node (node (lf 35736342749209) (lf 131956429316192) (lf 35736342749209) (lf 35736342749209)) (node (lf 15570903176) (lf 1080981569856520236) (lf 15570903176) (lf 15570903176)) (node (lf 1925347) (lf 8781641045777941495816) (lf 1925347) (lf 1925347)) (node (lf 3309873) (lf 8191345268403510935620) (lf 3309873) (lf 3309873)))) (node (node (node (lf 900803498022609030) (lf 3342703) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 7315267629) (lf 131955623592020) (lf 7315267629) (lf 7315267629)) (node (lf 1794139) (lf 806221308240166920) (lf 1794139) (lf 1794139)) (node (lf 8121131093) (lf 7231844334202947633172) (lf 8121131093) (lf 8121131093))) (node (node (lf 1237015) (lf 954870333855924252) (lf 1237015) (lf 1237015)) (node (lf 3825639449) (lf 7084360458003596869660) (lf 3825639449) (lf 3825639449)) (node (lf 9371950412022486253726) (lf 107764152565808) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 141304224719069) (lf 8707745992987516633114) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 2214830093) (lf 1116999922052169780) (lf 2214830093) (lf 2214830093)) (node (lf 12819325087) (lf 9297969747952281223198) (lf 12819325087) (lf 12819325087)) (node (lf 131407143526567) (lf 1153057309057876060) (lf 131407143526567) (lf 131407143526567)) (node (lf 3195139) (lf 990899676335603760) (lf 3195139) (lf 3195139))) (node (node (lf 123705863954577) (lf 1135043458626453624) (lf 123705863954577) (lf 123705863954577)) (node (lf 1053962173398220994) (lf 9150422829054728552500) (lf 1053962173398220994) (lf 1053962173398220994)) (node (lf 139104127590605) (lf 84671790792716) (lf 139104127590605) (lf 139104127590605)) (node (lf 3309885) (lf 140746078945350) (lf 3309885) (lf 3309885)))) (node (node (node (lf 112161730035853) (lf 3359103) (lf 112161730035853) (lf 112161730035853)) (node (lf 130854635823270) (lf 1144050654458658936) (lf 130854635823270) (lf 130854635823270)) (node (lf 1810525) (lf 76970511982604) (lf 1810525) (lf 1810525)) (node (lf 16443547829) (lf 8117450179329202356244) (lf 16443547829) (lf 16443547829))) (node (node (lf 18143619751945) (lf 1026927928028200990) (lf 18143619751945) (lf 18143619751945)) (node (lf 16711622825) (lf 7822284264148849655836) (lf 16711622825) (lf 16711622825)) (node (lf 123710025212065) (lf 13153894451) (lf 123710025212065) (lf 123710025212065)) (node (lf 141304358887647) (lf 122056126218266) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 121506572181645) (lf 963877535526600768) (lf 121506572181645) (lf 121506572181645)) (node (lf 140750441922744) (lf 8264979106917989695528) (lf 140750441922744) (lf 140750441922744)) (node (lf 136905372803303) (lf 8781316786604770230280) (lf 136905372803303) (lf 136905372803303)) (node (lf 3326221) (lf 14898937904) (lf 3326221) (lf 3326221))) (node (node (lf 8265006124671490523280) (lf 1134992877669023772) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 778319) (lf 9150620990736868098106) (lf 778319) (lf 778319)) (node (lf 140203907735783) (lf 1062926485121531916) (lf 140203907735783) (lf 140203907735783)) (node (lf 3342667) (lf 1071984262045827142) (lf 3342667) (lf 3342667))))) (node (node (node (node (lf 4630683653) (lf 3342685) (lf 1071986461069115472) (lf 4630683653)) (node (lf 15503515783) (lf 109962840899630) (lf 15503515783) (lf 15503515783)) (node (lf 51132995510293) (lf 1117015866312949856) (lf 51132995510293) (lf 51132995510293)) (node (lf 140753663541480) (lf 999876089399083020) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 14161240211) (lf 125357412974692) (lf 14161240211) (lf 14161240211)) (node (lf 11363716797751741530132) (lf 6346391615862070296604) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 9298167940976811344076) (lf 1112496870032703508) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 9445854497302812360888) (lf 129752305074196) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 1269787) (lf 878307491996762156) (lf 1269787) (lf 1269787)) (node (lf 8389140533) (lf 1080987066340999196) (lf 8389140533) (lf 8389140533)) (node (lf 13134604257418583777378) (lf 135804584968262) (lf 13134604257418583777378) (lf 13134604257418583777378)) (node (lf 70926620958785) (lf 107762877497376) (lf 70926620958785) (lf 70926620958785))) (node (node (lf 122606352326807) (lf 1035944475614822484) (lf 122606352326807) (lf 122606352326807)) (node (lf 1026937276696404162) (lf 7084387488397454164012) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 1925227) (lf 8707745983091911983112) (lf 1925227) (lf 1925227)) (node (lf 3326241) (lf 990899676335702084) (lf 3326241) (lf 3326241)))) (node (node (node (lf 1188972293469052932) (lf 3309929) (lf 8781650099156684619868) (lf 1188972293469052932)) (node (lf 15637749897) (lf 1008911879311720512) (lf 15637749897) (lf 15637749897)) (node (lf 1098995421161226388) (lf 1080987070233313366) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 2056439) (lf 8707863078881247084556) (lf 2056439) (lf 2056439))) (node (node (lf 117108257235091) (lf 1026927927625547800) (lf 117108257235091) (lf 117108257235091)) (node (lf 1466535) (lf 6641602571436743295004) (lf 1466535) (lf 1466535)) (node (lf 69825364451359) (lf 16577151002) (lf 69825364451359) (lf 69825364451359)) (node (lf 16846119099) (lf 84667764441114) (lf 16846119099) (lf 16846119099))) (node (node (lf 18143888236557) (lf 1026927929101942830) (lf 18143888236557) (lf 18143888236557)) (node (lf 4362592287) (lf 1080956280149180446) (lf 4362592287) (lf 4362592287)) (node (lf 16443547845) (lf 16577691740) (lf 16443547845) (lf 16443547845)) (node (lf 141304224555201) (lf 8191345248612301635616) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 53330676293661) (lf 1035953271707844708) (lf 53330676293661) (lf 53330676293661)) (node (lf 876635) (lf 9371954890327439704108) (lf 876635) (lf 876635)) (node (lf 68726792478765) (lf 666609713886167052) (lf 68726792478765) (lf 68726792478765)) (node (lf 3473717) (lf 8560289157077627813956) (lf 3473717) (lf 3473717)))) (node (node (node (lf 1155085) (lf 3252619) (lf 1155085) (lf 1155085)) (node (lf 1941677) (lf 1144031962760986710) (lf 1941677) (lf 1941677)) (node (lf 6241869851) (lf 98415417884680) (lf 6241869851) (lf 6241869851)) (node (lf 8389566517) (lf 882786895388868628) (lf 8389566517) (lf 8389566517))) (node (node (lf 10268893331) (lf 1116999920441557020) (lf 10268893331) (lf 10268893331)) (node (lf 8120705081) (lf 1080962877084827676) (lf 8120705081) (lf 8120705081)) (node (lf 53332690051105) (lf 12013142064) (lf 53332690051105) (lf 53332690051105)) (node (lf 1153060609606975724) (lf 10335338522) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 51129237020685) (lf 109964250529850) (lf 51129237020685) (lf 51129237020685)) (node (lf 17114325151) (lf 9297996769550045495326) (lf 17114325151) (lf 17114325151)) (node (lf 1108016365787996326) (lf 76974940848136) (lf 1108016365787996326) (lf 1108016365787996326)) (node (lf 3514795) (lf 1071964470836232240) (lf 3514795) (lf 3514795))) (node (node (lf 123705863938201) (lf 864774701003046936) (lf 123705863938201) (lf 123705863938201)) (node (lf 15906611405) (lf 9298023803242437673012) (lf 15906611405) (lf 15906611405)) (node (lf 9298240007368016167084) (lf 8707556834106585333772) (lf 9298240007368016167084) (lf 9298240007368016167084)) (node (lf 3440961) (lf 15838576710) (lf 3440961) (lf 3440961)))) (node (node (node (lf 148439304618014) (lf 3473791) (lf 148439304618014) (lf 148439304618014)) (node (lf 35737416605737) (lf 7084252369413516525592) (lf 35737416605737) (lf 35737416605737)) (node (lf 68725718556701) (lf 12013633548) (lf 68725718556701) (lf 68725718556701)) (node (lf 1040503) (lf 8781532965983954173972) (lf 1040503) (lf 1040503))) (node (node (lf 10330428896601853558792) (lf 1135014319085289502) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 12819325083) (lf 954873082634993692) (lf 12819325083) (lf 12819325083)) (node (lf 123709958095008) (lf 1112510067393658948) (lf 123709958095008) (lf 123709958095008)) (node (lf 140203773386943) (lf 8191345245313766752282) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 990878240020267148) (lf 131954280783936) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1597507) (lf 9150449844055423057960) (lf 1597507) (lf 1597507)) (node (lf 136904835915945) (lf 84671522357256) (lf 136904835915945) (lf 136904835915945)) (node (lf 3260687) (lf 17180917808) (lf 3260687) (lf 3260687))) (node (node (lf 15369412777) (lf 963857191340261406) (lf 15369412777) (lf 15369412777)) (node (lf 184724396580942) (lf 1117002671636545600) (lf 184724396580942) (lf 184724396580942)) (node (lf 140203907735727) (lf 107761535320076) (lf 140203907735727) (lf 140203907735727)) (node (lf 3260753) (lf 14764703824) (lf 3260753) (lf 3260753)))))) (node (node (node (node (node (lf 548871) (lf 3473749) (lf 17180917840) (lf 548871)) (node (lf 15302295720) (lf 1144001176435408926) (lf 15302295720) (lf 15302295720)) (node (lf 5839167571) (lf 9298167925027583557696) (lf 5839167571) (lf 5839167571)) (node (lf 8855513644349823500462) (lf 8781532961585907662860) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 9731932296) (lf 107212988088350) (lf 9731932296) (lf 9731932296)) (node (lf 1369129474381414440) (lf 6862999526919656341528) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 12839492374438441811996) (lf 999897532962947084) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 2023655) (lf 1071938082557181972) (lf 2023655) (lf 2023655))) (node (node (lf 88520954929289) (lf 878307491728326696) (lf 88520954929289) (lf 88520954929289)) (node (lf 4362559533) (lf 1117002669220626460) (lf 4362559533) (lf 4362559533)) (node (lf 6778806307) (lf 1112519962998456388) (lf 6778806307) (lf 6778806307)) (node (lf 9408965512754617893054) (lf 8707863086577828479002) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 2214846487) (lf 116561655914580) (lf 2214846487) (lf 2214846487)) (node (lf 1859779) (lf 1117002670025932840) (lf 1859779) (lf 1859779)) (node (lf 136904835899561) (lf 8707583853505326350344) (lf 136904835899561) (lf 136904835899561)) (node (lf 3375385) (lf 1044957166320730160) (lf 3375385) (lf 3375385)))) (node (node (node (lf 319495) (lf 3514795) (lf 130856648556636) (lf 319495)) (node (lf 31339370061833) (lf 131953476108340) (lf 31339370061833) (lf 31339370061833)) (node (lf 12544308438262509764628) (lf 1117018065336205412) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 1007715) (lf 120955675049996) (lf 1007715) (lf 1007715))) (node (node (lf 46731190509587) (lf 138551552508028) (lf 46731190509587) (lf 46731190509587)) (node (lf 516153) (lf 8264852999531353325596) (lf 516153) (lf 516153)) (node (lf 9298167940976408625308) (lf 16577101844) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 8523849851) (lf 8707863083279293595668) (lf 8523849851) (lf 8523849851))) (node (node (lf 10404369013426366930962) (lf 1035935128222482476) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 8389042221) (lf 9150611967044938924060) (lf 8389042221) (lf 8389042221)) (node (lf 15906676963) (lf 140754065293382) (lf 15906676963) (lf 15906676963)) (node (lf 141304358969585) (lf 990879885126402080) (lf 141304358969585) (lf 141304358969585))) (node (node (lf 999887088878043286) (lf 1008923977362178134) (lf 999887088878043286) (lf 999887088878043286)) (node (lf 12027736550504384708614) (lf 1008916279237279788) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16040960235) (lf 9127460872) (lf 16040960235) (lf 16040960235)) (node (lf 3457321) (lf 1153029265336959044) (lf 3457321) (lf 3457321)))) (node (node (node (lf 110511187370119) (lf 3260781) (lf 8781713149551467921500) (lf 110511187370119)) (node (lf 12483674284) (lf 123158725263456) (lf 12483674284) (lf 12483674284)) (node (lf 52232641372183) (lf 9298276029010826690656) (lf 52232641372183) (lf 52232641372183)) (node (lf 1859795) (lf 7231817312605183361044) (lf 1859795) (lf 1859795))) (node (node (lf 117110136316053) (lf 878294296783290396) (lf 117110136316053) (lf 117110136316053)) (node (lf 1368215) (lf 7895981168451274506268) (lf 1368215) (lf 1368215)) (node (lf 140202699579599) (lf 135800424022048) (lf 140202699579599) (lf 140202699579599)) (node (lf 8658067549) (lf 1062934181702926362) (lf 8658067549) (lf 8658067549))) (node (node (lf 51129237069845) (lf 878307492533633076) (lf 51129237069845) (lf 51129237069845)) (node (lf 8523341871) (lf 9371720695450234617886) (lf 8523341871) (lf 8523341871)) (node (lf 57731273252903) (lf 16577790056) (lf 57731273252903) (lf 57731273252903)) (node (lf 9482770506747171700960) (lf 8781650066171335786528) (lf 9482770506747171700960) (lf 9482770506747171700960))) (node (node (lf 88521357631641) (lf 131956831969382) (lf 88521357631641) (lf 88521357631641)) (node (lf 1925325) (lf 9372062976718496792620) (lf 1925325) (lf 1925325)) (node (lf 1639378441399468076) (lf 8191020978444014092300) (lf 1639378441399468076) (lf 1639378441399468076)) (node (lf 3506487) (lf 8781713136357328388164) (lf 3506487) (lf 3506487)))) (node (node (node (lf 95118293082253) (lf 3473785) (lf 95118293082253) (lf 95118293082253)) (node (lf 4228259887) (lf 1144037460319125600) (lf 4228259887) (lf 4228259887)) (node (lf 16846135515) (lf 1071955126732570632) (lf 16846135515) (lf 16846135515)) (node (lf 16712114405) (lf 999880487445331988) (lf 16712114405) (lf 16712114405))) (node (node (lf 14429642899) (lf 878300893987373086) (lf 14429642899) (lf 14429642899)) (node (lf 12416622761) (lf 8412553052910864777244) (lf 12416622761) (lf 12416622761)) (node (lf 53332555735073) (lf 120954265763888) (lf 53332555735073) (lf 53332555735073)) (node (lf 2089087) (lf 10335420442) (lf 2089087) (lf 2089087))) (node (node (lf 121506840682651) (lf 1035935129162006586) (lf 121506840682651) (lf 121506840682651)) (node (lf 8657575985) (lf 9298185920734395400222) (lf 8657575985) (lf 8657575985)) (node (lf 66527500754985) (lf 5682263782215928414216) (lf 66527500754985) (lf 66527500754985)) (node (lf 3227913) (lf 127550328717360) (lf 3227913) (lf 3227913))) (node (node (lf 123705863905425) (lf 837755302262030364) (lf 123705863905425) (lf 123705863905425)) (node (lf 6376005711) (lf 9150620987438333214772) (lf 6376005711) (lf 6376005711)) (node (lf 1957999) (lf 8117288045344570212364) (lf 1957999) (lf 1957999)) (node (lf 3227973) (lf 1062970465587003462) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 1597587) (lf 3473751) (lf 1071977664975962192) (lf 1597587)) (node (lf 6912548903) (lf 131952670801960) (lf 6912548903) (lf 6912548903)) (node (lf 14295916691) (lf 1144046259633373248) (lf 14295916691) (lf 14295916691)) (node (lf 132507192107241) (lf 999876089399001100) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1204243) (lf 107214464483380) (lf 1204243) (lf 1204243)) (node (lf 417827) (lf 9371756720948718764056) (lf 417827) (lf 417827)) (node (lf 139103053766813) (lf 1071955127001006092) (lf 139103053766813) (lf 139103053766813)) (node (lf 113643749955258445950943288) (lf 999880487445594132) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 101715631349897) (lf 1035935127954047016) (lf 101715631349897) (lf 101715631349897)) (node (lf 3959857181) (lf 1080980469271134236) (lf 3959857181) (lf 3959857181)) (node (lf 1053968771944571074) (lf 1466438) (lf 1053968771944571074) (lf 1053968771944571074)) (node (lf 70927023841345) (lf 882793492458635296) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 6375596059) (lf 126457260564582) (lf 6375596059) (lf 6375596059)) (node (lf 1459212463387459588) (lf 1135039058768003112) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 132506789159081) (lf 999873890375565320) (lf 132506789159081) (lf 132506789159081)) (node (lf 3162395) (lf 107757508804676) (lf 3162395) (lf 3162395)))) (node (node (node (lf 91269532549255) (lf 3457381) (lf 130856782774366) (lf 91269532549255)) (node (lf 10920940896786378440712) (lf 1008908580776837178) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 134705007206597) (lf 1144040762612105318) (lf 134705007206597) (lf 134705007206597)) (node (lf 679987) (lf 130851279847436) (lf 679987) (lf 679987))) (node (node (lf 46732801155093) (lf 878296495538143256) (lf 46732801155093) (lf 46732801155093)) (node (lf 93696104730989123072213014) (lf 9297870667660967264284) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 69825498701911) (lf 84665818284058) (lf 69825498701911) (lf 69825498701911)) (node (lf 8523833435) (lf 9445777882225291624468) (lf 8523833435) (lf 8523833435))) (node (node (lf 837756402579759250) (lf 1135014320024813612) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 11658900736126495391788) (lf 9298194926834138529820) (lf 11658900736126495391788) (lf 11658900736126495391788)) (node (lf 15906709733) (lf 2023504) (lf 15906709733) (lf 15906709733)) (node (lf 141304358904001) (lf 1153009474127659040) (lf 141304358904001) (lf 141304358904001))) (node (node (lf 999903581552459926) (lf 1026943873429831776) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 13490487432) (lf 1080980470344876076) (lf 13490487432) (lf 13490487432)) (node (lf 16040943843) (lf 130851011411976) (lf 16040943843) (lf 16040943843)) (node (lf 3522863) (lf 129755526299716) (lf 3522863) (lf 3522863)))) (node (node (node (lf 110512261177481) (lf 3211631) (lf 8781713150650979549278) (lf 110512261177481)) (node (lf 15704998062) (lf 136352864796792) (lf 15704998062) (lf 15704998062)) (node (lf 1108007568553951382) (lf 1135043461646352504) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 2007157) (lf 8117261028144852451348) (lf 2007157) (lf 2007157))) (node (node (lf 954862087250813074) (lf 878304192388087836) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 1515577) (lf 9371720694350722990108) (lf 1515577) (lf 1515577)) (node (lf 9371954918371161194654) (lf 16577200160) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 141304224768221) (lf 8117450182627737239578) (lf 141304224768221) (lf 141304224768221))) (node (node (lf 18143888187405) (lf 1026927929504596020) (lf 18143888187405) (lf 18143888187405)) (node (lf 12953575583) (lf 8412526032412612132894) (lf 12953575583) (lf 12953575583)) (node (lf 108203214755541699262988326) (lf 1112518865097424988) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 9482770504547611443392) (lf 107756837699632) (lf 9482770504547611443392) (lf 9482770504547611443392))) (node (node (lf 106113677910169) (lf 136355549569144) (lf 106113677910169) (lf 106113677910169)) (node (lf 1794243) (lf 7084387492795500675124) (lf 1794243) (lf 1794243)) (node (lf 132507057823917) (lf 7231817308207136849932) (lf 132507057823917) (lf 132507057823917)) (node (lf 3440955) (lf 127550328799302) (lf 3440955) (lf 3440955)))) (node (node (node (lf 112160656195725) (lf 3219847) (lf 112160656195725) (lf 112160656195725)) (node (lf 11142328850567662002214) (lf 138554572406908) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 14967070875) (lf 1112477078286237708) (lf 14967070875) (lf 14967070875)) (node (lf 16980549845) (lf 882786895523250196) (lf 16980549845) (lf 16980549845))) (node (node (lf 7895918115861830975622) (lf 954870333990141982) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 12953526425) (lf 9297996768450533867548) (lf 12953526425) (lf 12953526425)) (node (lf 12987084341976450596896) (lf 107756837699635) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 115457138711701987074490430) (lf 1071941381092147226) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 88521223348365) (lf 1144021520219095098) (lf 88521223348365) (lf 88521223348365)) (node (lf 141300197744801) (lf 6862999535715749363752) (lf 141300197744801) (lf 141300197744801)) (node (lf 136904835916005) (lf 8117233999950018412552) (lf 136904835916005) (lf 136904835916005)) (node (lf 3244301) (lf 122052099571760) (lf 3244301) (lf 3244301))) (node (node (lf 8265006124671624773784) (lf 1026906486611935260) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 7449731143) (lf 1144024268998164538) (lf 7449731143) (lf 7449731143)) (node (lf 13503516619794991923246) (lf 990868890009862156) (lf 13503516619794991923246) (lf 13503516619794991923246)) (node (lf 3227975) (lf 1071978764487606342) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 4630585349) (lf 3195229) (lf 1153043558988234832) (lf 4630585349)) (node (lf 15503532199) (lf 864785696119324716) (lf 15503532199) (lf 15503532199)) (node (lf 1744981) (lf 1144030867007455316) (lf 1744981) (lf 1744981)) (node (lf 1153054011731837160) (lf 1152998479011299340) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 14161191059) (lf 116561319952468) (lf 14161191059) (lf 14161191059)) (node (lf 1466515) (lf 7822284261949826400280) (lf 1466515) (lf 1466515)) (node (lf 123709890863261) (lf 81367283400724) (lf 123709890863261) (lf 123709890863261)) (node (lf 141303956283625) (lf 120956211920916) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 828746454143238280) (lf 1144021519011135528) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 8389091357) (lf 1080981568782778396) (lf 8389091357) (lf 8389091357)) (node (lf 59930430971973) (lf 120954265763910) (lf 59930430971973) (lf 59930430971973)) (node (lf 70926889590881) (lf 999887084515098656) (lf 70926889590881) (lf 70926889590881))) (node (node (lf 88521357615255) (lf 139651400097918) (lf 88521357615255) (lf 88521357615255)) (node (lf 125908377215173) (lf 7084360466799689891884) (lf 125908377215173) (lf 125908377215173)) (node (lf 8855486620552901755048) (lf 107761266884616) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3178785) (lf 1071964470836248644) (lf 3178785) (lf 3178785)))) (node (node (node (lf 1188963496369373188) (lf 3424615) (lf 140753327095916) (lf 1188963496369373188)) (node (lf 128104447402121) (lf 1144016569598197818) (lf 128104447402121) (lf 128104447402121)) (node (lf 1098999269653364932) (lf 1144052857240010876) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 2007267) (lf 8781641047976964751372) (lf 2007267) (lf 2007267))) (node (node (lf 83418980732527781374738436) (lf 109964250251288) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1515671) (lf 900812294920142876) (lf 1515671) (lf 1515671)) (node (lf 69825498701855) (lf 135800021368858) (lf 69825498701855) (lf 69825498701855)) (node (lf 16980598971) (lf 8117288053041151606810) (lf 16980598971) (lf 16980598971))) (node (node (lf 981886983952621714) (lf 109964250431534) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 1564735) (lf 9298275991627431346204) (lf 1564735) (lf 1564735)) (node (lf 134706081079493) (lf 135805658841168) (lf 134706081079493) (lf 134706081079493)) (node (lf 141304224751809) (lf 129753110380576) (lf 141304224751809) (lf 141304224751809))) (node (node (lf 53328528793625) (lf 1117015865977405536) (lf 53328528793625) (lf 53328528793625)) (node (lf 127556839309448) (lf 9371909854331165917228) (lf 127556839309448) (lf 127556839309448)) (node (lf 2056427) (lf 8707863076682223829000) (lf 2056427) (lf 2056427)) (node (lf 3326257) (lf 8560280149878373056580) (lf 3326257) (lf 3326257)))) (node (node (node (lf 900812294115631238) (lf 3482023) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 59926672416781) (lf 1135023663994601556) (lf 59926672416781) (lf 59926672416781)) (node (lf 6376104027) (lf 806225706286743560) (lf 6376104027) (lf 6376104027)) (node (lf 8121131061) (lf 720657309608706068) (lf 8121131061) (lf 8121131061))) (node (node (lf 2080579607) (lf 963877533110681628) (lf 2080579607) (lf 2080579607)) (node (lf 8120639541) (lf 900818891990007836) (lf 8120639541) (lf 8120639541)) (node (lf 1843297) (lf 135802839924784) (lf 1843297) (lf 1843297)) (node (lf 141304224653533) (lf 8781532969282489057306) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 51129505521677) (lf 1135014320561684532) (lf 51129505521677) (lf 51129505521677)) (node (lf 17114325179) (lf 7084387480700872769566) (lf 17114325179) (lf 17114325179)) (node (lf 1108016365787996386) (lf 1044957171353976926) (lf 1108016365787996386) (lf 1108016365787996386)) (node (lf 3252619) (lf 999906875724562480) (lf 3252619) (lf 3252619))) (node (node (lf 123708011454623) (lf 1144050657881211000) (lf 123708011454623) (lf 123708011454623)) (node (lf 14832738501) (lf 9297996781644673400884) (lf 14832738501) (lf 14832738501)) (node (lf 139104127590573) (lf 8117261023746805940236) (lf 139104127590573) (lf 139104127590573)) (node (lf 3326269) (lf 14764703814) (lf 3326269) (lf 3326269)))) (node (node (node (lf 148437157003270) (lf 3383707) (lf 148437157003270) (lf 148437157003270)) (node (lf 26941189365801) (lf 1144052853481914492) (lf 26941189365801) (lf 26941189365801)) (node (lf 68725987057749) (lf 76973800472588) (lf 68725987057749) (lf 68725987057749)) (node (lf 16443416757) (lf 8191237155624174780436) (lf 16443416757) (lf 16443416757))) (node (node (lf 31338296188937) (lf 1035935127282958366) (lf 31338296188937) (lf 31338296188937)) (node (lf 16711622809) (lf 7896071240443822080028) (lf 16711622809) (lf 16711622809)) (node (lf 141302345490593) (lf 13154803780) (lf 141302345490593) (lf 141302345490593)) (node (lf 141304358887615) (lf 127553684439066) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 720662262378037388) (lf 1008913531800387648) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 140750441922720) (lf 1080966176425066536) (lf 140750441922720) (lf 140750441922720)) (node (lf 132506789404873) (lf 9445399573259522048008) (lf 132506789404873) (lf 132506789404873)) (node (lf 3162383) (lf 15570108464) (lf 3162383) (lf 3162383))) (node (node (lf 1306097771362959395) (lf 1144000076923781148) (lf 1306097771362959395) (lf 1306097771362959395)) (node (lf 909391) (lf 9298276008120105762874) (lf 909391) (lf 909391)) (node (lf 132507192058063) (lf 1071933684510490636) (lf 132507192058063) (lf 132507192058063)) (node (lf 3178833) (lf 1153049056546455622) (lf 3178833) (lf 3178833))))) (node (node (node (node (lf 1105927) (lf 3318163) (lf 1153051255569743952) (lf 1105927)) (node (lf 1035923583082487942) (lf 131953073455150) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 12544308438262509879364) (lf 1135030264822464608) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 140753663525096) (lf 1044912086343876620) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 7748434236364146507923) (lf 126456924602470) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12416622741) (lf 6641539521041959993372) (lf 12416622741) (lf 12416622741)) (node (lf 8265136760400524181660) (lf 98416223371284) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 1153058410315284664) (lf 130851816718356) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 32437673631771) (lf 109964250415148) (lf 32437673631771) (lf 32437673631771)) (node (lf 4362444829) (lf 9150593952646429409308) (lf 4362444829) (lf 4362444829)) (node (lf 13134604255219359170628) (lf 127550328717363) (lf 13134604255219359170628) (lf 13134604255219359170628)) (node (lf 141304359002361) (lf 10737991712) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 122608365609119) (lf 131955624009812) (lf 122608365609119) (lf 122608365609119)) (node (lf 1026937276964839618) (lf 1080969475228434476) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 7449976939) (lf 8781532959386884407304) (lf 7449976939) (lf 7449976939)) (node (lf 3391779) (lf 999906875724660804) (lf 3391779) (lf 3391779)))) (node (node (node (lf 84122371432583) (lf 3441003) (lf 9445732885811436437596) (lf 84122371432583)) (node (lf 128105521160329) (lf 131954281414720) (lf 128105521160329) (lf 128105521160329)) (node (lf 9003002017000365523092) (lf 9150621006130030886998) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2023635) (lf 8781650055176219508748) (lf 2023635) (lf 2023635))) (node (node (lf 99516339626131) (lf 131954482806808) (lf 99516339626131) (lf 99516339626131)) (node (lf 1466519) (lf 6862963500321660567580) (lf 1466519) (lf 1466519)) (node (lf 69825364418591) (lf 1112510064575086618) (lf 69825364418591) (lf 69825364418591)) (node (lf 9372081034554964132026) (lf 10335158298) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 2214830107) (lf 131954482987054) (lf 2214830107) (lf 2214830107)) (node (lf 8523358271) (lf 7084324430306089467934) (lf 8523358271) (lf 8523358271)) (node (lf 9003074085041039229124) (lf 14898937907) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 141303956250849) (lf 8560280130087163756576) (lf 141303956250849) (lf 141303956250849))) (node (node (lf 53330676293657) (lf 131956697751652) (lf 53330676293657) (lf 53330676293657)) (node (lf 1486246157188972610) (lf 1117024660526923820) (lf 1486246157188972610) (lf 1486246157188972610)) (node (lf 68726792429613) (lf 7231790286609372577804) (lf 68726792429613) (lf 68726792429613)) (node (lf 3359031) (lf 8707863109667572662340) (lf 3359031) (lf 3359031)))) (node (node (node (lf 147336437276676) (lf 3375481) (lf 147336437276676) (lf 147336437276676)) (node (lf 15906218125) (lf 1026943870007279712) (lf 15906218125) (lf 15906218125)) (node (lf 6376087579) (lf 882803942382665736) (lf 6376087579) (lf 6376087579)) (node (lf 7852564565) (lf 81368558469140) (lf 7852564565) (lf 7852564565))) (node (node (lf 10671562903) (lf 1135014318951071772) (lf 10671562903) (lf 10671562903)) (node (lf 3825541145) (lf 9150395794262824747036) (lf 3825541145) (lf 3825541145)) (node (lf 70925010329681) (lf 417840) (lf 70925010329681) (lf 70925010329681)) (node (lf 1153060609606975708) (lf 990876586591436826) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 6241361941) (lf 954870335869190202) (lf 6241361941) (lf 6241361941)) (node (lf 1581121) (lf 1080969474288910366) (lf 1581121) (lf 1581121)) (node (lf 1108016365720846502) (lf 8117197971152999383048) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3547567) (lf 5369282608) (lf 3547567) (lf 3547567))) (node (node (lf 106113677893777) (lf 954846693550620696) (lf 106113677893777) (lf 106113677893777)) (node (lf 14832738445) (lf 9371810779537410097204) (lf 14832738445) (lf 14832738445)) (node (lf 8855504637150434525356) (lf 9445426597056309575692) (lf 8855504637150434525356) (lf 8855504637150434525356)) (node (lf 3522881) (lf 15972810822) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1216014783430770694) (lf 3506559) (lf 1216014783430770694) (lf 1216014783430770694)) (node (lf 11215908654132681343016) (lf 1080949682676662296) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 12839492374438441861204) (lf 9396215820) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 974951) (lf 81369229738004) (lf 974951) (lf 974951))) (node (node (lf 10330428900450345598984) (lf 1144021518340046878) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 16845889723) (lf 1008916278163537948) (lf 16845889723) (lf 16845889723)) (node (lf 1153045214564941984) (lf 1112511166905303108) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 9445881521099734106334) (lf 8560280126788628873242) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 990879889489035404) (lf 131954483134528) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 565315) (lf 9371810772940340330536) (lf 565315) (lf 565315)) (node (lf 136905372803301) (lf 8117261021547782684680) (lf 136905372803301) (lf 136905372803301)) (node (lf 3293455) (lf 999920069864292400) (lf 3293455) (lf 3293455))) (node (node (lf 15369412781) (lf 1008893187614048286) (lf 15369412781) (lf 15369412781)) (node (lf 184724396580942) (lf 1135017070146060352) (lf 184724396580942) (lf 184724396580942)) (node (lf 132507191861423) (lf 8117450174931155845132) (lf 132507191861423) (lf 132507191861423)) (node (lf 3293521) (lf 14898937936) (lf 3293521) (lf 3293521)))))))
set_option maxRecDepth 524288 in
private def p33234 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1a2422851ed8c9a47341c383d4a3d70d9414151e98b6e19328d0c3f12341479e12d90a6a3cb0d9c19851e384b6093241bc865106d1ede3ec87b6a3c307c40f682ef06e9211e42385c4a3bf08a483f51dd80ce280242dc85b0c61476e1c183ab229d476600d85170ead475e37d864c908746543fc42a1908621bc3fc403d8542193201dc03d000200ea8eac2c306e5474e217842923991e0e42e87829047218c411480d90ca20328e7c5b7239d47461c38010a39f16d4326479d8fb21e728e6c5b10b5e19328e5c365038147261728372a2af455c7e451c790b23f4c1f98fcc90b30fa41f38fee900b216440251c581e203328e1c2f9049947062378132a2cf13dc8b351bf8dfa13428dec6f50c1146ee46281d311a146e633286e2a1830f5c86051b7870e19328dac263236716cc8d8c25b049146be17c824ea35b05a404a80caa34b05948d2806ea3570bbc1b951a989b6120a8d3c2ed06e946961e28130a3470d7c14151a187d63f228cfc3d3049d467612d82468fa721443e9519b84aa094c70947758fb21dd28ccc25b00e9465e30986f10c111e6e428879aa32b21bc40b5193906e219443d4847908e423424151918b660f528c7c25b0401462e23186f523154636231918b89e613428c4c5b30491461e33786dca30b0564241518187060f6c8c0518389d610128c0c535073545fe04a86e4a2fb16cc127517b812a45e62378130a2ef004c03051758f6a1ffa8b9c3bb22c945c6344868509a945be1e283c122db1a2434284caa2d7004c01c479390a21e4a8b4c4e71e39459e37a84d0a2cb456c03051638d9209640b085c522c341a4031515f86de0dc4166515d852e00428add0690b89456681084e71e65455e1f38fd8a2ab1b042e251538ea217f43a547b5903e1ed2890c01b224145461f08074a29f0f5c2188398a29b00640a7805ea297083c829484989ce1012269c81f1091133e26983cb099d45261e683d3099917ee2fd85f307a9451e073844ea1b71a141ab90da8e071a1438151458d6e1b728a1c2f50481450614980c305d20a9289fc0370eef1ddc43687628feb1fd41df513d8fca1fe289dc01b00c244e61ff91378eea1f6440044418d0611023b3c85d0ecd1a8e34186a2a1fb105c24e4875a1fa21d289ac779226721bc421507d8d0641f2898c2f720f944be1a8872f06f144b615b82b3034921de43b8874a257117c0c78122a253078c1bb512783be0dda892d11f00c11f9643787e4a247048c3c7876aa243448402f44418b221102890c38f223f1dd43ec87eaa23b1fbc42e877a8f7721943dd47cb90ee1f2a88dc14b1c8d15e62bc9119842e156a86ac68321a9445e0c78fbca1ab0bd486a51158d06161c34e51138d064352855c28d0682047c33d82e301ae42aa888c68305ea19942c6869ca21f0d6c30350eb8cda43aa886c2ed22170d441ba5109818e127a883c67b0caa419c3498809a1fa202283ac22d055e41d43d250ab832a0abc8558794a20b057c6eb510390e62012880d0f501f943fe14982e50ce20a923dfc2af0d261efc87ec87710bd08c6170867b04611e9e42b87a6a1f71744370486390ca218a87cc66d0dbd43de07f90f58eba21a2879c5810c3d43c635986dc846308c434990ef8f4e215c43350ed85260b9415250eb8b961b720d5c7b910c1069e0d382c3035543a643787988fbf19c436f475f8ebe1f7a873c50d0a7d4396407883990ae20e2871c6830cd60bac34e485990e61e223b0c76110b218c2870d0cd0f0d437e3dc8788a1bb14342ad47b990e61ee286dc6bb0e0543663b087bf055d20ce43b8832a1af03ec15790750f0d157610d85f90ab94356332869ca1a71914166478b8d6619323aec75d0f15434614a86850d761932867c83310ee1e92866c8771011432e3598700a19316b412450c781ba045a3c2c8510f091b9623481308dc31b9431a86e096e30b7416b8b70a18b1a0c33390a0a1871a0c861509d8cde1b8a5bfc33b16fb0db415790750fb50dee341909c823718d4321843a8227046c15b811286ef0dec159837696f72dfc5bd871116f9430e17a86690d41313e6058c4f0e1e3142860c1710862127a85fc19b217b025409850bb82e601ba85cc73106a21c0a85bc2f3048120f60b7806e8eb31d6441e50b584c20f840384845908a1f9e42e87e6a1670bb412090b185820dd2857c3df02ea01ba856c2f10d4542ae43287c2a1531a0c22050a787b601c2220c2f50d4510e621c86390881429631a8643086d1eb642b87aca147085c2ae50a185ea1a8284fc2f70d45427617b86a0a137086c2868558a133199c34d5097850242563b6886f0f65424e1bf8517002e0e423abc0610ede1d5c3f38390a123145c2e1508f8ee24236428881a881b1034326508b84be177a844c1090195421e235864ca10b00a4841c26b00f5420623783d4a0ff008c01c507d8cca1a7a83dc2ef06f141e62248631101641de439885a8fdb21b43f6507590ee1efa839c02900f541961ae86b320c941c63b5906f90da1dda836c10705991e3e436878ea0d71e444378778a0d3212440f8772904b209c4125067880e1122832c685098a1c8c38150638d0e085c166506186ae1aec181505f87b60e6a82ec33d03720db282dc2ef03ca046282cc6850c02415e10d855ea0ab038c2274c3f8cfe1a0461f50538a0a1532346c67b0d19) (ReplayFast.packedGroup 6 0x1de43b68060a56f0f7495b52c18122050c89552bf8402081429c82a4a57b0e9413185410c0d4aee905864d0b560f5295cc38307b20f5295bc5df0bc61b5c30e52b588e60c0409a52b387ea4762948c3d925214a761fa929ca5630bac34f52afa4e201ea956d06f24e241ca955c3a5223a41ca954c25d04094a9e233846923e14a96238864ca54320d43f7851ca40f1b64368920b240e19328efd2a123bd4a8e904805ea54348248bb529f82ba1074890529d831e01e294dc25d0bbd4a661f0808104be01c2935c25d24d54a5e3b68064a52b1b4c326529387ba1b5c2ed52918a764812947c41d071d4a363bc876d00c54a2e17382a4a5130b9c33b82a4a50f14ec1cf5285a0e20192383c3570d761c1a941c50d0ab14a0638f86dea4ff0f041e685dea4fb20e43d1525187ee494293dc5a70c1e177a935c3d90a760e7c2d6926d04120814173926aa4f31174093527788ae1202836c10f20d949d63ba805ea4e71fb43f1527184c64312937c35323e149b61ec85370bc619bc1cf526b81920a92934c66f0dbd499e11e8052a4cb1bd426552638d7a0c0a074c2cd01cb03940748010a4c341bc03c525f8f261df403c525d8d86171a8a5c513229516ee2dd8484a4b7002c02a508187f2420292cc6c30b89470e124826300f61de43c891c3246d1d963b28390a4af485c029525584b601b2929c3db00dd49460109082a49f1fcc41a524d82c642f2925c64308a149263b58062a48f1834267854108860ea2092c45d02494916216864ca487057400c8064a48317141de8482a38f058c8e3523f8a5214f4326523d88de215a91dc1910f9148e620e8392a46f11740488126a46b15141d2523387ae10c41cf5231804201e2917c25722ed042e081810b0599148e29191f78aa2143a8ecc02100f5471e04a80cca37f119423385290c99465e166918b8aa6087a8b3c061000201ea58bcb1d09622c5a8a5c1f70f45448e1359072a157063c8959075800a01e2833c59f04d617c2829c0210ed621ce837807a90e30f5c902486f802641d2436c63d23ed1d5e00d875690cb0064891485d87ca100242dc37f23b106ce0d990aa90b316c48cb485787f2459a426c3f9237d20fe33f914a905f19fc829454f8cfe153a2a6c67f0a990e3e1bf838e87270dfc1c9438d86fe0e321c8c37f07210bee14682fa88931a04224482d8d02419a348c67b0d211a5633d86948d1f19ec34746938cf61a4a376c67d0dd91bbe33e86ee8dd319f437446eb8cfa1baa1d4c38107510e861c083a0874f0e041d343a587020e92413c56318610a76145829c87470e041d147e1a38e0f9442c47d987f2462a3cfc7e10f3d1ebe3f087ae8f531f843d4478d8fc21e323d0c8650f411d6e3ec875a8faf1f643eb47818fb21e021dfc86f077d002643780089023209c40841f790ae07da40fc857105d1fce439885a8eab21cc3aa47f190e621c23f7c87310591f3643987cc8fab207c3ea47c790ba1fba3e1c86d0f851d4e43687528f8b21b442645a5907e16921dfc7f3077d1f0e3f883be855f1f1c15747a38f8a0aba3d0c7c3055d07de3d081f68f3f1e8c0fb47558f3e07da004c75500111d6e3ad80088ea71d4c004507387e241ca898c6832261446634391188af31a1c2bc51478826451a865c6852195445617a91148abb1a1c2ae50dd8d0e4372886c72f221942e634290b896e30b845b8509f8d06427a84cc683213142b634190aca1431a0c850509b8d0e426a851c68721451bfe34286fe8e0f1a1438347018d0a1c0220ac38508291a8634186a08d3b1a0c34e469b8d061a6a1ccc38307311c163428704813f0a5c04f469f8d061a7a152c2930549156e343855aa0af1a1c82b455f8d0e157a2abc6870aad156634385588a1f0e1c287439f87060e7a1cec383073941563449054889b1a24226444f8d12113a229c68908a548a61c19228a29f0e0c8a751118e664442862c25d2191161e2c390c4987f19ec61f505f8706417a891c1430122448c032522d859a042c915c29f01951d963f28764a4530f5c217853d073d482e233920aa44f0884912c5110409488e180864ca4430f041e5849e90a7207c429521f87ae0e6e1c183b50735487635b824ca4371d943bc803700f203c40c081eca42f00ac90b5219810242ea90bc02d059941d68b5803705be41d290ac2af0f8621943d5826ea4270fe423184f50999433e867822ca1770f7c85d520f8036483a3b4c7d90ed1483e9078400a423059c372520f8ff21db402f50778d92120a3e0c02322d518c6157863120ee1f02906c66d0dc5482e232864ca38f471c1f683ef202908fe11f82cc8f930abc3f087c8a3731d348dc874e8f2321bc3c850e98b6a093a0e2c1c5102f43a440b52098eca1db6437876ca40f0e141ea520587060e6a8efc01323bd480e3049201849e418614a906090a325dc4c287111301206e40d88510fd147fe2fe917ca3fb098c8be4efd9dfa38cc0a68dd89dfb05240b08efc97271ae43814b918d9217125c6cb91171a1c445c951efa12a0a0a75bc34f23de06b2181c29506aa0c0a6ebc373056e06a26e5cdcb02aa04fc0ac8dd69b973adc0b0814d1b953ade6f381491d6d47ee3639024908f0eec1dc86c9108d47e61ac835522f947de32085b10ab618328faca45147a1c4452051f389d2120a8f8c295060547be15b837288a3)) (q (ReplayFast.packedGroup 6 0x44ae1e782bf005e45727abc2831ddb46843da93429dc741ac7ab4ee19dc24e047764eab87a60f2c39587410c05313634381ef06e211a4233938f27aa31349058ee31d5632ea771c293052e032a755c4630d0e482c65281451d553b46048906a9d570a4c54f818f1a81391e0c78145153d31368be8cb50aa21a825f9cec716b63b8a54fcaaf153e0c445504b619d562f948244b1788d22c5c5b04bed9d22404c5f2c09116d305148354b6196a63b147708b5ba7ae0a0a5a9cbed160a047c5b04b1788d2118c1e98b5b16d22d4c5f285171da2478c58b815b1b9d2f966268bf306222f925b4d3d91c8d2d6e231912b16a6063c9ec8e7696a72da45a9831116b54f6628b8c24a25705145998add06222baa835d2cf1a3741ac8954cb58c0217e43a34c9fa0e6327c68d92c119694f560f7837106de122c39d83d307961c94301860904e21b5c9ec846908ce4e3c0f6835f0daa098c9ea805d0d0e11a4231845507a60f1404393c524160b3490b85510a1a03bc126839f012609441d693e327ce40ac77b92d71d354f9e42d8ecd02922c129f1d02d1d3a4b5c77c53c59a9233846a08cbb04b2063c9e253e1a332021a9eed21700b14f660f78737091607b41af846908ce4e3c36a873b07a60f2c39286030c12098c138836f06e20f149f193d927ba4f829ecd3d927cb094412653e38d0e0f14286920b233231f29f0c3c527c2466471553e18d0e0f142cd8551241631f490c839f075d4f761e983c527ba46649efc23d010d4f768f18e2aa7b31a1c2b0855b21ba1924126839f27ba485c1d6805903f24f629eec561076609049edcb85184a15a461853d9a5ba081c1108e0b1bda09fc9ebc7b120de41ca9eac46508c611329e9c59f07d21f0a9e8c2570b894f3e0c084cca79b41d4091448182ba4ebc8478480a7974d343fc87e5251d4f2622b83e7077d4f1e3b7876d0fce1fe41c783ff082e135c25044a780520e92250c4a1078a129a9e2c2830f661ec43b6906f00c2000403b53c38d6e04a29b0c01b26c14f063ba8854a2b7456c03253bf80520e8a9dec46f033613329ddd23701720c4424253b98d9212129dbc5ad04991f5e3eb881ca76b0e3c9d9c81b09014ec61f0806e90df004c01091d900f245ac01b834501ae09dc106886ea75f00640ae805ea75b008c1d153aba27a0e3a9d4c14b274f006c02f53a5841e159411753a3840208142bf90e2a743164485045e58ca61a322eec5dd078e1792277c0ff09de20a63c68828a73f035c0db80fea73b07340d6539b8b9a16041ca853ea7330d1c37553978ac620ba9cac38307ae0f529c9c58721860e723abc37f0ead4e4632b8692a71f0d2c8f8538d8d4e1baa616c72106b617f48654c278caa03ec87a869098471adc8f8835321892e1e31a86390986113c1618702970718cc31f843c860702bc07d412982520c0a5c0cc23170e2e0c2b18b809847309c2b485671845309e6168565184d4e2e1f5840126aa01ea9c4c5a70bc14e1e3598702a353115c8d4538588c60fe41ea538387d210029c0c85d26ff4d54839537d80464dee91a9379a69221729bbc4e507f94dd6927854ca6e71f0c42085c4a6e320dc406854d0c5611228e2c76723891ef63d387bc86ab0d5485e462f8c5e11229b7c3d30bbd4db60b38469093d4dae1319072a6d30f4c24f526189e649829b3c17500e94b8e00a92e2a48b10d4922536588de4d8e0b490bca6c3055c02f535f8ed20ffa932c6f50a064522930c3f924c91d8e9308762a17f058c85f45ab8d0616522d4c5ab0b5210bc9aec4290c994d6e93087f6a6b3139c0c1935787d64d441ff53558f0220029a9c7c30fed4d463fb906f24614d3e0c18078a69b139c1ff47698ed2200283fd07f07494a8e011801325454d2e36b849ca43f14ec90f53498f8e1fea9a3c843090d4d1626993438ffe10029a0c85d267f44dc030533d88ba0efa99dc01900c141fe2b2907ea6734b2c3265337850201f499ad06f0f614cce27984a2a66341bc98f532f80160162996c46f03594cae0ff80d2a65308e4119801101260b32993c6b723e14c963b48038a6471f941c8530d88da4c32990c7c910d54c7e01483f100f1471600b838f006e105c8e252d587564b5298ec26b00f9420e1fb9082a6370f7c0b6806ea6331074947881b24ed4c5e16b868ea5fb024497e53158d760d5c380531388d206b41aac35502694a3e00e928ea623102c21d530f8f022072986c5b707a94c2e1ed9198a61314d4103530787ba177a982c4550f854c0e2cf85c2847f08dc11f463185d20a92223c4470c614c062098450a4ef137493b52ff82d6025409a52fd830a117c09152a3829e4a8c97152fb874a0e9c1f68448a5f30f14239847125ef48fc1cf523587de48d2403c81f100d202e20384490846440c40551cda39a420297ac6f50a051eb607b87c910251e6e3d6826e8efb1e6c3be52f387ea062c03c52f180520fc40c1813d25df01e4838805ea5db169c84052eb8a7648ca974c2e902314b9e0108036a5cb4b1402f52e381ea00da970c5b321014b7e124824d042a0d4c13a52dd810201ba96dc3e104be01d291cd11f24714b663c28770a56319ac95852d7831e219296ac3d90a5a4812969d2c320e54b461288204a59f0fd40c7807ca59b025400852cb819619dc06652c98d6e0c0a963c4f909454b1688f8390a587) (ReplayFast.packedGroup 6 0x19ac3fe4ed18f1e41bc1fa90aa8ffb3b446f647938f261ff2768ced11dc709441044ed19eea398c96b8ebe9d571db46c7c7f9080133ae65e808f0c7618cc1e9846908ce21cc0b88173091e123409c84630cf2338c8be826304e6454c66181df06e248a41268ceb04a207e49d392570ed641bc75583eb23b2363c5a78d789d573dbc5a78ebc997b32ec047846908ce21cc0b88173091e04e4231866719c645f41318cc3197a3dbc75e8f7104b22d3a65ec46308d2119c439817102e6123c04786671976338c8be8263198604e465e80191b7b017c6a0c76d0ff24d0a671d061271e1d2a65ecdbd1cd6144412c92290eae397265dc08f10e6123c29c8ce898e3145c1c848658c224e22047c3d308d221cc0b8817308c63b8c432808f16ff09741264b4fa59e41ac3bc8003252d219622a8cbd19c632046538d43031e094c432408f9dc645f4439817307a609346a0851104a209cc13183cf08d2119c0b8848f027211945bf81df010e454c6588b4f247e023c15b809f0022007c63891a11976000c03d938b0ef24c8c6fd4c7180c61dac83791a100f5023e234846308aa0f3c90b8011011e32ec8d080630ed61db483787f920e610046384dd180364b9265dc46908c632ec8358dd32702374265dce1d2702383a658c46908c60f4c2918535241632ec7688c9f993e006c00c8c9a96ff0f4c234887302e205cc771917d16fe098c09c846303e60d7c65885231d56482a658c3d308d2119c439817102e63b8c126917d1a822dfc0f9835f03f609441398263027211942318cb1247e11a42318eaba78a3f32658c3710a22115429f86490a1a3aac92b8cb0a287039c0084cb187623c2465887571c553c265258a0b0ace293a6a0cee322fa21cc0b983d3049a123c0b88fbd1e1235041034fcd98d63b466348ed1190d327e032876b20de1e3c64f4d4184a211a4231845507a6350413885230a1e450c65a4f099dc645f4439848f02e23ef478482069f7b43b415282eb22a53c2611e83d310e605c40b98ee3049a09448be848f1e12143c8508cb49e1311a423184551a83482c65d8ca518fa4b5c6a04ee388d2119c439848f20c247c49c7874d0e960acc30986a09c8f0f4c1e586870d0a1832439c46910e6498c5bfc46908c60f3c5bb80e5035d208643b882096ef0d648be4b6784f608345bf4b5387d601f25a7c2b10d4101fe01483f100fd2ca61e29198962f1d2c8ff875090e7118c9ea84a1082e21cc219842f0ce619dc6748b170c262d4c5bb8b291d3a3a647398517031e2aa45b38329169d2ca60f784a1082e2d4c5bb846908ce4e3c2318b291c8e3eaa594c145153e3b8c28b8b2915b20c445734ee3831e40b274dc7e70ff64d0a5bbc46908c62ddc77a4d57a27a10025bbc4691c9a11a477c8ecd1dce145c1fa801d080244f41c94b5383de11a4233938f08c640ac5a98ef696c3100400e93aa96a72d4c0a28e9a96a7063c54f4b17a7aa1284439866903de11a4233938f0e8e2c5c300917c962f0f148cc83d30796181c13893d5094221cc33986770cd210bc219863b0c6607bc2348467271e0dbc1b8835f03da2d4c9ef8b170482081a5a9d3d510e61284339866903da4f7c6ab81ef08d2119c9c783d306e24f5443984a1086619cc33b8ce9049a09441e5860704e2098c1af81ed08c62d845a98bf304822ddc1148db71b06391c6b94bf3809e081a5a9c3d30796181c131846916a62fca6abc1ef08d2119c9c783d327aa21cc2508433085e093412883cb0c0e098c20b84631986325472e8ebb01224f9a58bc3d3049a09441e5860704e20b3413183cf242e004410380e7009e2c5a675cebb1dc6024472e4b6196c23c22674c3d3078a18442ed4873a7aa0f14439861104ba4e225c7c657262d2cb62b38b2c96ef2e3c55c831716ed330e6e68dbd01224f62658ced31c063ef496b8e78992b006c892838e98e33b6c7048e7f25ae3f32626c3d307962e0634386850c0521ce9ea81ef08d2119c9c781ed08c60f4c1e283cf079631347558d570c261cbc306826304e221cc67492dd049a09446388011019601040158043052607fc8af8b811a8d31c61af808f052e024c8af8c95196231c4675814920d5325614187b30eda2d6c65b93d718f121ce25081ef08d2119c9c7835f03da0f144398cc3192a4f827c3c021007132561e292dd08ca119c231845507a63e1c64a8c9999320a0c3d987b10eda41bc9eb92cf19114f5e0a48062993333ac64c92d718e13e1e1e993e49ddb3bb41418f871cd24b5c6f9534387d61002674c3c527c1330e232846708d20f4c1e28c5b192b482c287923f0879316e6588c951986316c12a92dd050631b465cc7b30eda4cea62dcc5b19722da6010938a90e707bc2348467271e0d7c231845507a60f141e7824d233209448ae801f19764d0c048887316d2321a439c87310ca063c6744d5783de313475593d5094211a4233938f06e207b423283d3078a0f2c3a386070d0a09c412691e327ae143c90582970526032c6ab93dfa7be16526abc293087a081c9028cc1809e0902654ccc11aae2f9465453d783de3aac1b8836f0e8e1a14128846706be11940ff93d7059a48fc9f5809301954fae250846508794fa63da8282a7cf39740a18ee2a7b337c45b48dbca7af0f4c1e5860704c60f3c8ae801f19c221ce8d0828310e61ec29a1d38b1941))) (q (q (ReplayFast.packedGroup 6 0x19ac8a047638ec600da9f9c095249a11c437293f1a59610dc0664bfd8e2a2ff29f7c77f10a617c29f6c50d0aad4fae1f5802108024f9e3b48038a7cb10043b4916a86631b1c19853e38ef21db49d74077830607043cc87970f2241bc03e80770772001409153e18132065c09853df846608029ecd08f00c54f5629c85270c994f3e89c93aea78b13641f38402a6df0f149b753bf85ae0a723e4c28d06821f229d5c20f26bf14142a7507f802e1fe43fb87fb0fca1fb43b3907f07214d2e1f48402a64742d40f092daa2e70fc48b9532190f61bb298bcd5718e14b9629783e104c249ea95ec02920de1fb495e807aa5af0d94143529788ba0504091527582b21374931c45720ed47e600b838ea3ef0eac90251a38a0a145c2d1924f105d45ce3f6906f00524efc03c8443279d454e01183a48a6f095c03045258a4a14dc905849ca27f095c8b950c7871e206c23f509b8a5e17722b6c56d2135207624192751039109e04e84148843118c279934a8607109c311842085530b54181410181b620b207cc101055203e2374c6a70dd142ae16b8690a0d70264815d1f903593ef60098cb49e130f6c1cc4eed8032017c771d13710b90bce02582f302213b86768876a9a8f0734266484d909a157a675c04d03b2044a671c02107d61dac3b7906f0ece01ec03c803917ca035c1a2820d05be435a65dc1491da132d601083eb19534d7c01b4abf845a2a2687786928847101c21147bd8f7a0a7253ecabf14fa02ac5444bd9a272017a544c0a917b129f65448a7c952f15a411187be95132a240598a96993304f49d34c8781c61142632c2c3056604625f6c693179f1fbc4304b9d83560a725cad34908012dde19c932094470c1c5114b2987ae0e7a58bc3f1277d2afe53e8ad5015e2bd255ec3eb07fd27a60c792308ffb096c03847658caa1a422aac4930cde1b6a247c4c506ba1c12246c67b05c6035c3d04313879e00b4008410b944e28fc1828a30820f0c7c1928313179d02f605e80e1157a0c1456040e1817a0c241878b96817b2afc5ca831b1739023e1e987fd017a1b5404786130a46321a047c0bd0daa123c07087fd011e119c23483d30796041c0f2837106de1c9439d938f189a180c304920b0aaa32ec08583b1054a27a4512830f1455041e04780bd091a1d94247846508d207c40838086891b11a4231926316ee1232083c109020e00fc04f8f708ecb02f42478b28891b037c0d7448b802e1d945f240bd878a31942469199011e02f4234846719c62c5c0f28c6501c21ff48be8bed0916313465d8c5b875e29325f6c0c70cee3ef2245c613017a11a42338ce322fa32d40478b1703ca0dbc1af8c6501c21ff48be8271091604245c1906c891745f413890b7076e3c24231917d04e21194234845517da10f4339848a97db351c085448ba2fa098c7708bed1dc63bb2070cc990862122c62d80bd011e32a48a9837101c2045a654cc99017a122c233846919511ebe3d7883a9953338c8be4c9998ca0f1424791991931327e8be90610c1903861e780dd81c203740084c998ffa123c62d846508ce11a423183c5073e48fc16582c5189a1cec04381af03e1321e626920a98b7023c2328469078a0424083809f18b60e640238f7098cb02f4047846708d2128467181db162d316e2348465011e0424083809f021e1ff405e848d091631943a3861118b531961e786850dee485c0084c5b817a023c08483c524321ff4233846908c611541e98ce322fa098c65d915306be09341288c9918b51ff605e808f08d2118c1e283cf052e0a4c14a917d04c61ff46318c65002200fc0238045073248142458cb50a6a3c246544c65852e0a4c3fe8c6305620afc08b808e98c705c421880d08ffb0a548be8263011e03c43fe8d2b07d6008403d877b0ece33dc5f2c017006d1ff61e98295049a09448be8263011e11a423187fd17ca48646758c8718c631cc6328c9a990f33ac6438149193d33ae6358c9318cb056c64f4c63a59e1de43b68c7d18b3006c0304be598ca31645f28c568ffb0424631456f87d601ea2a9c293040d040e010913f00f502f604783cf05ee1ff42b781710212040c350861319d6128405e80110aa600ba7e6c585040d154e1e983cb0aa609c43034ceb8c261a0c1e983cb0e3e1824138912b19d309c413982cc9963097429f48738a4247da2b7c7fd011e0bdc1e7856f2432045c86380e1002115be17b86a10c261a0c23483d3079621cc2b7860320c20934128861307a60f2c2b786030e3e181c131868308ca14d4658843d02721282439c2a507a647dc9058297057e21cc08b47fd88d2118c36a86690d2e19ac33384a119d204e40b88173245211543fe4cbb84e209cc83648739ee2011410347fd8412094467593e30ffa39cc76692d71f551ff6031876f0fce1dac00d8c711dee3b44815408f811e18dc1e583d308d2119c439848f20d621cc09c8fcd0ffa32ec12b80630ee61ed4047848f04c642ac8d19152a157095c03187730f6a19ac33382810442081a65dcfcd08d20f4c233887302e232ec855846304e647c422a824d04a24f8a855c08f0c6e0f2c1e9846908ce21cc247906ba2fa41848f88ce30c1a0b0434b855a9f9b11a443981730272118c6754f71879e0042675ce191c5237541f58ed1197b1fdc20047fd811e11a4439817102e6118c22a8cbd19d6) (ReplayFast.packedGroup 6 0x48de9fd9236908b167c9478845172154ae2fe86010b2954a622884d487fb0a841fe55278d121a14267552584aa1b242e355238c322932a90c545138d547e11f906d00b55476364814d090553be011801729de00e2a8dc0d9105953be9d683a517ca0364a7750cb8e4a432aa4ed44d054a19c4250410f821e5272a8cc2a10b8d545e1a68374aa2b163ca79551386ce3cba0e2c4dd24ea05640e255118ce610daa87d4f70721543607a8e8aa7f716749fd43ef8b3e0fbc3e1550b8b3e0fbc1df5509a9ea00e283cc41b083241e2a83c74506ed4cce3609332a19f095436493728e0b0d4438247d78fae0cd207bc83f041e03dc867550584c61812a81c4e71ee5540620e8f30a9df20b4872883ea2ab4d9ca77825122a953fe1e391b0a5af095496b54fd84464a82999c463266553ee12a86c929f3167c2e254f78a2253caa7ac22129e7096c10254f18b3a46c2920c2550d920564920485990b21932a77c3df02ea1292a76c511071902960528752a9d71594950c50525421532a74d44b29cf20e4433522b9066217c349410d821a48aaa72c45d27a5538e26985c6902b115c40a54e181320042877d0ef045d537e1f283e71ec953762738f7ea9b7007498b54d9875a2932a6bc2930c76192429f8206a9ab041404980cca9a708e411982cc865f0d9c362832ea3d709548f554d1820a024c07754cf89c24562a64c2392991533609f91ca972309545c853738b3e4dcaa05c3df2815532e9e987f6a9930a7c10054c787be53160b69198a98744cc3d9527782a649daa60c09502d2033293bc41d24ed52fe2348132a97b0d3c1b954bb82d2514240bc15909ba49d440b91caa5ff11a497f549582fe52540bd508fa11e0192a5cc3b1112952de1e283d30bc152d60a481611e0152ce0b0815b1cb54ece20e93b3251d447e032911f071d52c600d933fa67e10027a4c4d909ca3d22a57c3ad00ad4aee1ee92baa95b0f742ed83d3093952161e09484a9570fbc9d654a9804641faa53c45f0f85529614b8295026940fe27084eb207d528e8498010a94316b42ed549f80ca1f4c196549d8472014aa4dc673087911ce23992a4a933093493782489847308c2f1513da27a1012a4bc3d30bc5525604a8136a9270f041e685e2a9231a2407582cc8b571a1c2d554818036520442e548fa8aa1fdaa46c391227a4f129f9c0df0229459e0b193f296cf0b645b3506b87d6459a083d06b034d038608380e0a9170f949a64c2785c6309aa1fc3e926ed0cce12c8332a83313dca0c53d784b24f5a895c2bd2255023e27c808ea73b0d649ce529f86fe4a7a3cfc28f0f3d07de14781f68eab0a3c3aa5437867e50fa253c3f1094d4efe1a19436a75715949d548738cae4efa2dac5b510e54e4616b9390a47b066c91e5237828e48da41fc565107d4d9e1ef936696ff16b45bf548987b60e7aa43c5b50a1d16be33891408a4716bc29151478d12451a88ac667222952161e685e0948b29d4522871914ed520ea408400a8cf0974a335481a27a0e42a3fc2510a22178aa3ec46902ce128aa3dc34d04e951e61c8913d270551de2d685e0a8eb08f402d54738b3e17baa38c34b03dd51be33a853e9aaf355c1c7546d8ff24f12a35c109238d443e8878602a8d3485c02a52d989ea127a91cc01b24724eba890c37f22411d6e1f5837f05220a3c010801708021d6c400517f82d645fa199c28d051605843648332816b4b6405a51318e6a44c25f2c02317c9505e1f29152a633054c98c508580520fc4a0b9084a8cf08f42978204a8cb0bdc34f5463a69a44dca084793a7c20b3209dd3250f2604ea90dc0212435518605d8010a60f16b4983532587ce4c92a2fc02125e5517622b8482a8b7095c42d51b787aa424e1c291b68fd708a43f59092a5fb0f7c12d9366827704ec97e545984c2178a34dc6690d35515e8da9072a8ab0e0422b83ed0f851c0e2628702a8a7032410150bf88de42fa943c3d9250d4d461f5935126994c9627083fea4c70fd403c47eba64a1faa305c40b0899181630583cd0c09205626c93d3102a498aa28c095025d513e2588100a89b19dc0638630a897194c2b4944985c21a3aa23c2e30ec950c61a19430a88b036407d53a18cd24e82854c58d2151510e39b82f120f9510624c850282ef030c0bb50ab8cae42aaa1fc70f287b1a9c3764077828201daa1dc57b0c054fbe1fb93eea59f4d549674e4d8292056c726543989ea07baa1bc6b10dd93bd60c58ef4a86b217489b8062a86714446e854318d6212dc376524987e24af4924542d8cd650b23d0c025004e1e82a17c2eb054950b617586a0a8570fc495e47d38fa61dc2a14c677019243b2a13d427027a050c72c54279c9a053c75a5425831e060c7995423870a321aa10c89b0021507e178872b22154256141909500c950760b681a6a8370a1c84a8062a8331be40cf84d0a82f447491a5415a2e61fdaa09c07d266a0a0a8bad175050550460ab8062a81f0a0416c8282a81b094c702540b82da01d2a04c25302c2018aa03c0550b1e014a9f2c3eb004208a49f24beda0c2133a28dcbed0a3550164308692997b41bc65e49e987ea27a2a01d335050150061e8860c86630d9c19853e780464f9c42e53ff84a209229f7d3ef00f54ff60149234a7f70be48f148439086120a9fcc3d100214d4e9a983fca7ef00940c38078a7eb)) (q (ReplayFast.packedGroup 6 0x1fdab17c3df2c5b05cc8cc52e784421f94a87476988021da4973562ba71658a613191b099530f946545135a26a448a9e8c59f27a1589e32386370875589617c8b7ea63b0fdc98e456d8bf215b2b11c3eb262e00049c5511da23a2c5ab10c5fd06b61c02b0fc0af1ce5586e6278c532c3558761ac827498a71c4c629561b8e163032629c71918a552461ac9490ac331c346024c078e161c446035617a0523ecc20e8ea0ac2b3d4c7b9841d1cc5584e1769516ab47006cad18064a807500c03d561187c24b72963c6d7258d4b760b292dcac1f1444a4453b982be4ee2052c015014958361fc860d0c0e1bd430f560b82de4b6a83ac79120de41d2b04c43125b1276e08989daab17066c90851d3a3a657f2a51c4e7269a1fe48ca9133248147ce12b94110ee61dc4269908d24b20ef48f9531180260192210c3dd084142960c1931e95c305bc56ac08124a5192e33493108c771d042bf869c85ab0bc433387430d3d041616a80af0539038621c8095021a18ec07090a5242e192c063810529a6081c00886732125192e21c80950c76038485292cb294518ee319958a81c3192c31d8436817b02f40708ae115a60c1c56a4ae186320c345705603ac0640a426c9006ac0f3d4c6f68e63253e3dca521c70b14855816ab98a66ac07136c26f8ffcac0340c47ff84e5204157fe11493eaa0ff008c1f2907f080157f61c183d7270910168419355080957ee29d8204abf3081417394d3242e5382afbc3dd0dae2192afac16f25b957ce0b7808aabe3052c02f55ef8292094c03252638042498aaf6c6690d3d4de69bc941682471e4409155eba15e05bcaf355e987b620f2af2c2bd0562578caf2852f0481579e31d864b05260a5c21b80d0abcb0a4c1308208abc70a4c1308200abc34e0c9aa9250abbf059cae055dd8b4e0f749c2552f87b6059403753b5a76a35226a5c2632a5d3336666826319c20a54135917d1a954f2e3fc87f70eda41bc83553c7a7160004aa44ccd999a4f1c67095d304a20fac9e5906b00fa1dcc3b687b50ff20a0c0dc8402a7971de43bf906f0eda1ed43fb8063050606f420153c7a33a31f26e8c01b1ba2018409c93c68a5b0f6429685daa76b0a545bf43b989ce00749e5841d07724ed2aedc953060a25a2aecc3e52795575e1b28892abab01c41e391e2aba70af415d8295048e09342d98274aba30054ae7c22927cd467615d82bd052a573c2d982752339573e14a91e2a66b4cd48f555cd8116479aae2c2612b89572e1de8484ab9341c49d355c7a0de1fdc9a65331a6621daaae2c2930a760822984c2932611570e15882bf0231570623494a4a0d341a498153d3800e4f4aadfc511082e0e72243c159090d56f604e923e90071d844018424ab6b56d47ff55bb9a561932adcd01109ba405aadbc53510e156d626e8ffcaa87004caa155b3a9ca1fda89bd137270551b68a792330a6a0ed29e4d3c928d94b8e011885d0ed24b8aa4ec2e92939568ead1876eab63004c01b9209267556be15a855ea5474a8c74555ad85c208b2243c6c9090d17b62758402897312e42f655ab87ae128aad4c6430db9569e0718452ab4b0a849814c6d98da31ac16655a38fce0e4aad0c3e907ce38faa80c14902c2393a81fd5011cb14026273903e89d313a480450d38c7a434a8c3c3cb078248848c384a2ab3f1074740559d826e05f2618c42b012e03325c2cc311856159c5c2532da65a04d294bc41d204941d60c19075252d566e1f283fea96f004410c82cca8670f742ee94b72866128aaccc14b1da1476690e949895af0c7456b50d785be00848ec8079041a435aacbc6650dbd565604a816302694b66231817125b1423e00d8161211e46a2ac9c78d01f546a636391a8aaf70f4c2524ce3a2ee006cabd8ce2a1af035c1a290d68ec70fd43b15433827250caac8c09502c6032aac7c10524ad44f689e8390ab1b006c6de558b8c7e10daac4d06f23b1561e0c5931eaa0b1504a8250e5894e2c5c98f9073042620bc872944eab0b4ac434f8667040d4af61f883f9257954e614b9538ab070a4c1005581a2fe060498f5361909244dc9b0557fa0fa1a7c33484a4aa630a4ca98557d803655e2abdc0610eda1fe43b5906f07d6555491881b7157955e61f59316aaef21dc37655758e6a4ac2088c0df022155ce37391f50e261c545315571852a093aab7c16102923ba2aacc1632ab155b636294f8957f0b8455f556baa6a214cab4c7ff2705559e1fa87c2aacb438c10354e3a9c61dcaab1c6750c611d8e0108762aac3115c23f54cba9964e0aaafd3430ff21f949128390aabb0ef423f555b8d8a29baaacc0952459555e2cf915b8d8a056c8ad5555a2ee482497355538d061a143a755519ffa1074745554f88e604daaa6c3c10999493e357924eaa97006caa4c3eb267d4fbe2cf93eea3e7055c36191f2a23f006c24e84a3082e04e488f51e98cfa19fc2f650e9849e43a48f4554787ce52c2aa2c01b2681550e1f4933eaa8315042cc545d89ba5172a9fc59f212131c600d8c70aa7b059ca5f53b9883a115c9dc436b82e212820fbc21103ed029605280368387138c1b581c2aa770b8c34955398526033aa9bc56916492086376882109d9425e84b8536aa6b0fa4a39553380364c5a2dbc5b70491108e07d8805084554c617282ccaa5f0a548be54a787e6529aa96c097086d) (q (ReplayFast.packedGroup 6 0x27e1528639013d2ac608483b6954f2b94576871115e104be996812e908b0f4412747d38ad224423e8c47d08f62662196c21d28c109160099554822f0ba41a5811706e5087e55c8b2d1661045e1a581e903ca073c0ed811705460cb43e88aa7048a2114534821f2a624954644421fa89a07a40e7821f03b607943e9938f0d6e49547198ab11b92131a558c8d9164251843648219218a38f2422c32d039e045c05d81e505d20d2c422953121a64e3c8d28c80908b0cb4a2681e9039e045c10f810903b607943e9938f0d6e495455885b7042a086410294610706389c422852f29712ac692a825d1c4e21160a688451bb91f4e16482a3052642f41e786bd08e22c64a30864d03fe0874a43432da89a07a40e78117043e076c02e87d3162a1f44196816102923bf485e83cf16322ac4a3047d1a17e1f44925938e865b045ca2681e9039e087c3e9832d20411f4685f8bec865b51340f481cf03b6045c08487d3162a0b2417c835f05320a4c5a0832d293e1f44001801b00261e3c6cd92791b024be485e4b4183d207940e781db022e1f4c58a8251163242f49c785b704322214a304b19879e0f4ca30821904912c561a595312a4e350a3e9d44d03d2073c08b821f0546076c0f2834b09522a9c1228a6902c21f4c69e95308fa729a40a4816105462c5410c87d315622d041958a65140a12dc53b4ab185460a4c0ff8ab0962b51841e78b1495630b2410e8ab10d7a2c5685e8ef295634e3c85e9487254909161a582930d0a436c83086bb0e5e4624a989093048609147039460954f045c0ed81cf2cb529a65348aa5954a2c5425f8b22954b12dc2588b1894d32a9c55284af15611f4e35b90c50dc5087e8bf836b0d6e4e3a08bc1db039e07940f482e906960be4a26835f05320a94a4e90ff0c6618d4a98938f24aa597412881f904ba090c08b83c50262002c10f854114d21f4c0b0815b1d1a4d0c3fb87ed094e3a0a3e9c32d0fa6018a534ca691b3e38d40af8e7d898e27b46e4c47713d5367e4228e1b07d610043ff85410faa0cb40af8e1b07d610043fb87ed094e3832534cdc51b92211636484c793ea295c23c8a64822f07940e7834b05d20a9431995310c6a597412181e903b6478412e824503f2094492a938f0cea19ac31c90ff293a513414992f7108a367c3a38e07022e1c1c254846f141e228c5348a6d07aa15a4263965e9c0f002c10e8131079611bc30387069b3f07940e7834b03d2076c8f0872f1c0e002c10e8131079618346cf4e079b3e045e8c581169b3f186407896070aee087c005801f008e04c42378d9f1c0237ec6f48dff2cca381a6cfd6612b6239f46cf80152aa956c6ad88d951b32366cb32c4d9080956c6ad895431ce159867ae8f512a863622b03c599043a015c08b4845a89a0ba415286350c6618e414992f7069607a40f281cf03b659748f0824304ba07e412892552a6219ac31b90ff293a045c90b845100ae087c8c588452c0d462e8c594ae908b59943a38707095221142b08556908b2114b3096658aee1862422cdc31c4e38b44228e2eacbf597c52a566390be21a48668825020227fc4f1847909d9598664a965f941e280452d8a6d01b60b84883565d86960ba415286350c664e3c33a82932cba003cafc8116a81b0954a06565d839e076c17482a5069618cca988635271e04c4189811696271b240af841d16252b265648acd08ee2b12b2dc44f0c86104485e938ea3130b9414986850e0e33a48c4561d842a5872b2cc85d2caf4d2458b448188ae136424056558212459ab29c5b32c195946000963eab4b56949c1564f8d6e54f23b1c18b0ec55936014937aac9741c497952c380364b0c97956498b5a09745bf85df0bc214e429391d90d6e424c326847107a94b1600b92c522ed4aae01483f12555591e1f58183109301e483787f7109159160c5931cac87124c21c55d584b65752240c41d0901509610a8274a68f139c9a3934ca0d341a40315369878e4da277ad4251dea3ad2b0dc6bd293152461c183b2a5730bc435047eb802e1faa907c169233141d61f59075109147ee1f2920ea36f4c7c9aa959a8b931b442e486d9236d067e0ce819f29a547162d383f9257132a62d995fc98a71f948e24bdd827a2f725efc001262d2f76768876b19312f6e04083ae977b00a4b1f4b9b82ca46625cbc02319510c965cd8b9706560c945ee4b9797362e8c1948b9697370c7c191831b17352ede106827704592ece10a949096fb19fc16c820f16f92d3636291fa968f2f7c5ed84bf16992d0e0f5837296832d045d98b43097e2ef25a0cbb7168212bc5a34bb7896212dc5db4c4fac36313c6298c0eac8342d496d8173011558fe9799355264958261eb9608ac371b9cb0d4c078e26301a963c3dd258d54be0e594bca99f06c4a674f4989ce3d22833c3f720cd18ee178863aa9a30204a974355812a0d52082c663020907de28581f6a73b00aca68530181be4e72073c0e7260133266668cc8a387051c8e14a978cf62a5a923c3f9248d468e28c91a2ac7b1ec4140563b8ce2081ab1cc09506aa0382ae3c6f10c05471e1f295c722450746234843122fe43040e891c6a1cb41bc3f690e4ac6f02540b4846f030204c2b1ac0290dea0fe4955c6090c06098c2a092aaa4b7016c92d81f901950fbe1c083eeac6746d49c056318756460283ac7f920ea) (ReplayFast.packedGroup 6 0x1140288c89104d0ede12589fb007e030c02380b506de4f6c59689f086df15840fe90dd043d02d687f80470ac227ec01f80c304961cec1bb80b50b96187a05ad44d0ac20ba4084824114ba0edc208861e808f27ec01f80c3049631b416282e90526011c338836f016a19f48af944d0112191a33ec2e9008e19c41b780b513f600fc061824b289a0ddc0f2864793d619544f9436f8e6e1a7a05ac04706de27ec01f80c3049631b41a782c51a7a045c14980b50cfa457c04486468cfb011c1b780b513f600fc061824b18da0d3c69e811706ee0794323c9ed079b278c1e689e686df07a40c6c73d06ed02d612589fb007e030c58f824b18da0d3c4fd803f018634f408b804715da2ab459c84b70c8e07941bb873b1661011ea2681171a7a31b41a7824b13f600fc061884503fe063402380b515ce2aa45958b0d164e2c6c25b8177156d02d6023818d13f600fc061824b18da0d3c69e8117289a213405a8aa706de19f45918b1e909b194c32f8b108d5b279c4f1864793e60f3655b89f6816b045c69e90d318da27ec0c6809f079a02d21b7c647167502d64fd803f018651340c684a1108a09441258c6d05d203c414c811506de02d2323caaf16422adc59b40b59df638c475090290122006405a9242823327ec01f80c3289a12841258c6d05d2046482d836f1cfa40a21e6c2a3289a0b1414983cd049e43a41e9841488230f641cf43cd869e321cad38411079a1342023c18d05d221140ff89fb007e030c1258c6d069e0b1469e8117289a0a4c33582a503f21a7c8af8741285a046402395a714d21ab2023c34f058a133c58c8c87008e191c208884d0b2d1ab625090211632011c57e418d908a27ec01f80c3049631b41a790d31a7a045c0f48b0106ee1c243a18ad103fe2c9419b8b330cb22cc45758aab166a06340fc8ab8831b1ab4146818c956f1c445784845a1a63ae20bbc6550cb62cda061c1db02ed00fe01f83df197e076c8a080c30cea2c0a3e5c277157d15661708764807f092ca26803f0b5e4b6c370873b161e00fc33885af25b61b8c32186e10e761cdc39e829318da0b148af870921fe092c1a78d3d022e1f2c57588450ab230945988655156d3096254905514d115668698b2d0ab12ade346885f10ee4efc59a48458096022a3e5c5af13e100fe1258d3d007e0ddc0ed81e5289a27ac1bb81db03ca07a44fa92b113da11dc814867d8e2e1c3459c403f93f60a4c63682c522be309401f9254831b083433e82e12892217c3e5887721b20bec0c6943c807f27ec55b811721a6027c01f884500212c1e0fc8246956f0a4c63682c522be4ba2557cb21155e12dc59d49ef956e2c1a4f2c9ef13e615a44f24c25818605e24fdcc6d069e045c17489fb07a604cc0ed80c302292c0e58194f289bb137426c8f10960707e41798070960307a4a8349e393da278c25b89f695e31a3453bc875277d29765788b0093f7434c08b824e849731b41a790d3022e04e453b824a904f209c612424b93f607a41bb873d0272434c08b944d14ba092c1e38b0300e9092e08b90d304962c0ea26811721a627ec0f483770e7a29746368c6505d207fca2681171a7a27ec0f483770e8a1cf43a18c6d058a07e45818b4116320452632c2e9289a04e41ef84a518ca04541e7806f007e518252ec1391b96381c12749fb827231b41a790d3022e51344fd8a5d28a2357c6a18dca9b03533c7984d5f827232fe08b90d304b632fc03a4b19854602ec149946123a20f3c1e894231b012c0e9ed859b1605297658c89fb827231b41a790d3022e07944fd8a5d14ef467c0994a5d82725274aea8b14940f35fc0a48d5e940705840a68dcc93f7045c69e90d318da0d3c0f2836f220a4ac409c9451289a280c2678a0713f62974263924b0fbd131e09c8a35098e047c7794a5d88f60c5c51987172051281e51783cd09a211b43ef8a06879b0f341274a5987820f142684a03827251445018efd27621b847598a58940727f482a86390c861b7c5018a59945e281e18b8a64940727ec25b8a37062e29da4fdc9fb1406281c23c8711205127f652c8a5d140e12bc4fe5105827251346a1d369049d297625884b714b931b68698d3d022e513417483732a6207a40f281cf03b618cc15294512baa093c6a1936918d9434e08b944d05d20d341b981e903ca073c0ed834d2a6218cc15294512a2e34f4aea8d4318da12849b492210e762e0413a4f3f869e06a204fc2e90176027a759d6032c012c8e3858b229a871a24a938a691a8532fe1e3824a990b05540a48eb298db31b40b08149197d31b616482c5190a05346364eff87860f3c24f4abf841a2afa544c20d2b5a0b8432a8a889d73045c1234aff95fe2c1c38b8b089c0f0f1cabd4a67897e040252cca6714b212fc4ff4ddd9da605247014dc98d061a143a34db98d8e1b147dc4afd95fa2c2423b8afe96072c0c75c814d1e7d2c0e0ac813f1dfd2b8e5848ae3062a2b0a2acc561289a4f6c5c2850d0a7e0e0c1cc832d07820f1c69e86090ab12ade55b856716052d060238b409b3f12942814d81882a1afc3264d3d8d0a0d44a984c89817630ae8e8855a834b011c017412f825e06925f6c5cd072a0f8a5a0c1e90231209e4138c2a965b013482d47d38fa6273a58cc2e902292c5658a8b191b7205346e24b19828a441258ac15b2a012bc655b8569160d))))) (q (q (q (ReplayFast.packedGroup 6 0x1ef411749f5a5b60f7c29d92870b52126ca2c4237882e583a02ac055005a00aca8f405580aa015c11b906c93e7125421b49ef892610da4f6c59f07ee1fd24f3d07124c5279637a91b893c7077c606484d876a2932144c28904a2574a410c82129f1211682991769043134cab447c196f62e3438787190e363122245c01309160182315c26b07ee500a245d2090f810a266958289044218ac9da85b90c32160c2c7823d057a0aec13a88210f4221142459204908b335468283e904d60084a01482198ce317413588452c791e8600b93ea89170f1cab842898c5633842458d2b276a16e430d870910420a249da8ccd07d6100415e82bb04ea0a543fc876d22664cec1278c8f0b3a48642e286c91aa10a269da82890f421f149c187f90ffe44cc3da8823904653e23d0c7f727051abe1f4859f10821f148f4884b0f6e41bc1359067210601f4141940f067e4f4c25e87a10d5e4c82411c3e90b3e47a4837826b20ce420c03e8283281e1a9c19f93d3097a1e8499048218c5634ac9da85b90c323384410882318cd2116837912318c1208e13593c7233a3152410d5e126120fac68294b1233a323a3b4c5050d5b20d43f7851e8cfb0d9c141448b9a5633843158ccd276a16e430c867d2bbe122c0b881731956324c634913727ad122e666862b276a16e467086190cfa0a4c14b86ad18c6463c3158ccd0d3e0a4c14b80cb0aa603c428880d1082e122c62a8c9518bd122e3b4848b18e51da664a95431a091ab69da82931956167c35685c30a22081a356cccd2bbe324c9da8841109641bc3ba93d718d248649288c568cfb19f4652469f85260a5c844467d999a19f435693b51aa21b24647816100c61dcc26987690b8d19f69da8ccd0d3e1ab4641867d027241a43b4c5110aa51ab60b7867c8d3f4ed42cf8b911082458c33e93b5199a05bc0b18c6b29ca0dfc9848c728cfb4c24af346478fba218c34a44b380ce0232256c4ad09664dca315d19d0c5518fe4548713114918ae3158c7d0c7e352c684829300520fc483994030ef21dfc110876d22661ed49da8283040e018c28883230b8d18fe63e9343052a47f49e5462b852a337466c91fd270113c61a280d721b1122e010848a89bb00b402b44c79e2e137478a4393803644941c944a18d7e424a1e6c6550ca230ea1b7c6b9210d051e6e78dff028e36fa196c63f0875092e3a2861e8417179441184f0839f219c430881f2206147c315841e82ef0fac3b44119823208641234117959205dc08b8bba82ef11f423d8bac82334fe4126411788f22ec205dc2330409011e1e183d10bc50116a498a59292e134201fc117007e011410a8b06808b0ba401f8117289a0114023867121fe02ec16083730212073c0ed83750e761cdc392870903ca07a40d881191146004410e81770416133c52c845125b2190c371928718b5082e08494512b4e082caf483af170a597a105cd431df905de25495a713f9046610c80112846225c4528889113227f4b318558808f0114174803f05820dcc0f28375022e011c3a08119062e28c208cc2e9007e0b0402383750e820ba401f82c106e60794537404785d200fc160837303ca045c0238119146a0ba401f82c106e6079408b8a33008a0ba401f82c106e6079408b81771411069635384b7069220820bbc2e9007e0b041b981e503d2045c517811705d200fc160837506e606c40f281cf08fa27e4384855910d2209427684b705d200fc160837506e6079408b8a370e5e28c208cc045062e0ba401f82c106e607940f48a6505d200fc1608373039e07945028045008e0a34174803f05820dcc0f283411422045c174803f05820dcc0f281cf03b607a4a2684a102325144263411985d200fc160837303ca06c41ba820b054a193c33a84790e1229ac5398569289619ec08c82e110be064486c404785d200fc160837303ca513452b804505d200fc1608373022e513402340b590c61a42023c1e5008d027e25b83492879011e18b8a2c808b0ba401f82c106e6076c0f2944d13d60ba401f82c106e6076c0f4809f008e01141ba81cf03ca045c05a872f13e1046634680c3904613b205ac9ed13e61b040bb83cc813f011c022803f022e0ba4160837303ca073c1ba81db03d251344fa872513da191c356404785d200fc160837506e6076c0f2874113e101162b0942d008a0ba401f82c106e6076c0f289e4808b1584174803f05820dd41b981db0592045ca268675054a0424a1680450e5e1cec58c821d076a27ba022c561285a2c1410f9491065900fe0238561285a011c4fd803f0186027c125804502320f0c008824b13f6027c01f80c3008e011405a81a514b902d6174944d022e092c4fd809f007e030c02380b5008a04640ff8ae3168212845f6836e808b158485b804500a20ede46980108233011c4fd803f0186092c08c8a5d13ca01341db4119816a31b41628d3d022e04640d282e90cea0a94a268b1888230f24a0043b783ca023208cc2e90cea0a940ff83b7160202d4023856113f600fc061824b289a0e644f790e7250621941bb810915fe04621dbc04713f600fc061824b06de092c4fd803f0186011c9ed821f0ac25134174839f076e0a9431b855a876f02d4023856118da0b1469e8117289a0ba41db8b4116310ede3a38ab106ed02d612589fb007e030c02390ff016a0dbc1db8561216e) (ReplayFast.packedGroup 6 0x21a43ae88670f4e1c7416e803506da0cec19c8704806b0b741b08035179a294c1218bef051a0c24585806703fe30a42b48083044a03fa041c2ad01ae08bc5b180310392020a07dcc2118022a640df8c3505e62f8419b88690eba0b9c0fc8bab05ba0c841058c3716c619c406b80fb05490cde6008c210e3a0b743b28c17096a2a640df86910ca630a419b81fd17110cde16e86910ca630a43288c370d2a189433b82930cf6159c6198c2f0d0e15b42868bcd16ce07fc06c8bab1832102c18383370c9912d660082dd18421c743b2944d182d0bce61a8c0118421c7416e899706320c6c18e830517562c2c61b8bef04861adc9e18bcd16c642ac430886b0f721d7c82e827b14a62e2461985d110e602841798a99020a305c23dc49b2139082e190820b186d03ee05080fa866f1adc5f7420b860e0c7c5f793c3161500d6170827704f62eac5298c0103fe30a42b48653006a30ec1bb833706960d3c0d881e517de2d8c54c828d01ae2a5c5a5403584ee2eac13d8c0105ca07fc6148c3314a6188c6108709006a0dcc1618647007e2a6201ac709289621a4412875d10ce207c42f827b180230cc39d8c370ca615a4529820d05c219ec0d881df03ca074c5858a9916c611ec06b84f1041613b49cf80fb0c5a12d401a80ab1aae147a323c67b05be0d2c1a6834f17de2f345b1828d041a13c43c3885f0c8e4e7a3e4c2ed06e51e263ed870597de1ae61218bcc8c77199c31d46619d56018a311c1eb2a0d0d061718711053b0364a2287870f1a433443584490c461a4208dc6430c6a046cad5843c836702cc05588b0815b509c6fe40a381563a5a035c1e520f500ce1a8872f187609441af837706ea507c8869127036207ac0f281d3059e01ac54986b90d6604cc14e81b306822a840198bd115ca2dd454880a90ace035c56d40338cfe19845698aef14f62ad4466828b0cae1c5c06b820f0ace3df43478adb10be219c05680a309e21e9c117828300661ecc0fb80088cc3198454a8a868cc3035c3308b6f17ae159c32887170d2621a43ae80fb028a3bea330c0a914b22b6c38b856716f10d065ea8aed06522fda0d9c29d15260d443978c3b221a449c1bb81e503a601ac1ba82cf283e06cc1a091ff0e090d0635986fb0cfe186c30e85b90b9e15841a08abb155a2c9c56f8a81041e14143308789106214721a0c317061e2fa20d9c29d06a21cbc8868c3b06ea0ad454986b3224e0ddc0f281d300d60b3c8ff8705095201ac0d8861b0c3a09d42e7856103660d0418b830f15190d06541831114f106ce146867f03662a7c1a080d70f92436442f86932722194c56c47c9841e084c559478981ae1f220d9c78903660c3c5454789855a083c1098ae916d90a761a8872f221a30ec893837703ca074c03591ff06a21cbc61d941f221a449c1bb81b103ca074c1ba82cf00d60ad4549864116aa0a743598705095209d45978b510f122dca5aac5f50abd2cbe1878311165d2d2e87b8692952b0ca454a4ae981522b6e9c890f501f52a865a58aa106522d72549c72f06a230ec886912706ee0794b10870103a601ac2f9824e95170c5c5aa478997962f9c56d8a8b041a06ca14ecb5917a62a4c5fa8ae901ae195c05480fb0f121ee414e406b8d76436c830870122f211bc005800f00d617ea5acc8f716b21aec86d90610e0245e4970800b00d701ac2e982070c3e021c2c0805898770b941ba4c258b020eb2611d12d29793026301821b0c112fb61ec853b0bbd2f262d3860f0c0510ae215843323d9070e07881c296730d940aa941a966f2ce459b4bc789ca0ff492e4bc5a59e4f125ddd233218248a48df4ba5803614da5d0d0990d362ca25c9d1390a6d2e360c091b696f741bc2cf87c3000e420a5a0cc4918961c646044143828605747794b3b856e0acc0d641dd83ba510259ccb3917461c2c5d04b398e261c3c5e24b3797922e9438c8bc695a3096c56894f2965b0d2c1a6917c96570b941768206964b1f7c10446bf84861afa3f4c6cd0da6424a2e0c3bd0b811f8e33882a48f0b024422e841d251e1f8c3f4878f0f0a42349dd4b2385820acc1204b21842617ac41747db841a09ec11642258cf6089486c87db10be0db4323c2290d29089611182250c8e0db2424c3eb10912c7e000935a9637136422b93529633095c9818841109641bc3ba9083000214da588c2572a912c3e26c93ce961b0fac00c933e960f05bc8cc4b03802e3a6c1c88aff8a2253d49f54afda3b21782578c16925b52bae98f906f0fee4d0a56ec5ad07c20f5253fcb0f15ba02bc53f412393d2063c22f809102461de2573c0ed27392b469458208959316b45bf90c507c214bc1a993270bc52ac62d683d916fe14ec61147eb80421faa557c2631557097c8644aa9a9ee4c0a553c511252529ae13588411096134c35787c50f6e1ffc83382830e2a4d2a06ec0dd022929a61d595b694bb0fe430891bc834b11dc0db870d0349108e06c850109f606c423a842294b302a407d90f52155202632a8a6710121a4252bc2f10d3928de17887432bd928d61a88b929467195420387f281d30d640744a2f8cd25192154c10521be0aa2516c0d901fd28460f08a0980ce05fa43fc4bf0692299ca1e881110fd2816392837493fb19aca1742f383b2037417940ed81da450a4fdc73706e927e606e803e93ef036407e47bd8cc2)) (q (ReplayFast.packedGroup 6 0x264a316c62d21892eae23b88d88c5b2f842e782012746172c03b85fd0c5a2e242b389d51756275a5f0cbe1222a172c03b8bf517ee22a4453870b11492fde2b0807717de2f9a5fac5fd21892fbe1c18be9809e0ec25f3c993132a1c2c4cb4be18ac2187249ac38319e21514683440b881624d2193c387070a0c9c4b6898306321c4c4ab8be113b10c9e1c38385064e0c84385894712b626145f0c67521a12e265c4891495572aac4444bd78ac6264a5eac3c92c912f4e1c38557070633c468195211a0d2f46871911504012f364e789c71797159c488469d87a20f0c889869d0cce176a5bccb791395249e49689270ace24025d5c70f13012e26483871912252de64e4871912f52dd64b889930e3226525b9c9d3139e1c4c4bf4b6f93a2273c38c897e96cf2d9c4da41c7879e003c0e3959c96db229c0f089b896cf274438b89ce96c7274c38989ce96c3274c38789d096b3062c97740779fc201dc71883831f662d640aa91fb200d2abe2268898955b00a413593ee9557159c452455d955e23cc0df88ea850b00a496141038026040a03bcaad00ee3cbc2ae8f7d050a019c1bb836511a205640a8901125fa3a52142cf7d00ee0a1480f8aad1e5e0ddc1b282551239157603b8aad0aba3cba142c077155a3cbc142855d86ee575c7be428584be3df403b8d391a763f545568f2f07860f241bb8365155659241318b6128ce406c2ae907312f61dfc4b887b5009e0a149d1856713012d86556808a96bb09f44c8858912212d665568f3a96ab1de4629877a965f251c585c31112b501de03b8f7c9567060c5754307860e24741868946860f0c1c1828918955f06dc0da89768b930f441264077955a2c2c03b8f230b9258cc30d465ba36a4e2a2e4caad00ee3c8c1f284010fee41bc0148aaf0add01de5598b0b00ee187c30d85e7155a0d941bb897121e6163c2bb858b12f2241c4bd898101c753a441f4077a5b62d5403b83e5161610043fb87ed0ff21f94556837706ca25c444983d10786019c48e80e31306178c2e483270a221604050894729060e3487186752282000400b865b130222d454c83a281c7224c03383d10d82038c0b491d881c72ab466683d102f22cbc126830101c52d5603b8b0b155a0ddc1b2889307a24b6c033816d02ea47642e4c91d07ca10043fb87ed12e20f441e189830bc60c9c2888581128e520c87181fd000200744c08907074a159c7574077955a2c2c1bb8365112633341e783c30792349c03b85c925b6260c1e883c300ce24742f18327128e14bc8d890e303fa3fdc2ae8981120e159c4bd40779a4e2ab41bb8365112633341e88feb09ce0564468806723c646c41318b55060201dc7724b5587a20f0c1c293d501c61b04a2c4b2f96aa349a585cb0b165d2d566aa95d919592cbe5568f2307ca0f441e484010fee41bca1591231e992c2e556837706ca25fa581d42b0fed2ab65978e31160600a455683d12c550e3e1118227002e3a6c1c7839100520fac42e875b26f24e2c3fb87fb0cfe20fc133906f0fda1d9ca77883b247648c2581cab3155a2cbc5818b0a955b2acc5568b2f1c4a02046d480171faa0f445ac87790ef61f943b383911f0e14441108b5496b358a48394b55965e53cc71244f189e21e941164b2f9fc22acc803958d16a2056c5974b5187e2006c6ab4b2f9566401cac68139165e003c20b80cd1d412cbe02e8aad010e0e140848c8703ce07640e6804d001e0f3c1e484cd001a26244c588ed076e12c40ad8ea895db1444a414aad9efa0f0c1c18aed217620f45564aed95da38c2593c41d16c12c2e1e183831c2e36947cc921925ba57d47f58ee50f0a3a22577c383075e2252576d0071fc22acc574c2532a892b9644a8adf87060eb256cd27127012b4e4c18957060a25b255dc6550d191e160a2801d0f092ad6336853e955b10e45564ab387063eca556d617112d2a861c18385001e04249f84a9f91a2256c18b89829533036417191010d2120a6a6795b48efb0fac20087f720de4c7c70646398c7256a207cc4ed105203e203cc3ed0052062c03c877d23952a5e24e80c909452a56069952d01952a4e2978e2a9523149c29c853b0a5e32c4a3b4a8d802e5232545d12326aa4e0a14bc297013a4f52543c2b5054a4f7a541c45709b6431a0a1c143223639d2286c50d02aa05640a88dc49503302486e860294f71a1c3418b8494f31cdc52b4a59aaa23e6a236c46d27a927de16581ac9283094c7be48cd810e2932402c21d0ab518ae12b862b04d6000484b4789ac964532382d133232a1394361955d24b11ae62e887330dc11abe35986650e3e1b72323c73b0c5b0b94a8b462583ca46aa2b6c6af29f11436a598dbb02be379a25ac6b70dc5043e040810e8817250c38c894080b708e402d82e904010cde01594e081c70e144c193d51649037e07180df09a90bce32a8692855b101c4fb88050849089632887170d21082e24c80fb8e7243ea041c5d7241900d661a8c0105ba0bcc5f0833710ce1e9c01a8083175607fc61480fb186e0c2c5f781f9171215a43ed86b881f707fc61482dd0b5e07e45858b89061215a43c44083806a0bcc5f08c0106420c7c61b85af161500d661a82f317c20cdc435875f1802308438e82dd01f62e2401a8bab04fa082c82e8b62806b03ec5c48c2118022a640df8c3505e62f8419b886b0ebe) (q (ReplayFast.packedGroup 6 0x129438c88dd145e4ac433481db819610f20a3c7d306ee2f4c0a341cb939e274c38589d0828f1f4c03b8c65028e32240ed81cb136a274c24d870d13a1076e3e9804700ee0e0c3708db913a1072e1bb8c6503960f3c1e48147191213440ed87d3070605c44fe89b511f222fc4cf895313a602bc25b8e76828f1f4c1bb8c6503b6072c0d881470ac2011c03b8b670dc205c424d90ff11f222fc4e7899f12a6035c16b80af15b532261bb80470d5e0bc41e18c6503be01dc1e783832bda12746dc88a698cb1f4c4518c6506ee1f4c0238077079e0e0c00781d303ca493406592cb05260b9463989b511b625a447c811f1daa32cc84986c513a21acc95889d319071c444e74c7386960dd2632c047079e0f0c1c1838518ca1b8424f8c6d8cde10f2632c0770fa62d9c4fe8c64989719b4b1d4b2b87063ec23e9c37718961f4c59596132a2e30a6172820096571f4c48bc3d1049114ae1e1852a8fa7011c0a387d303ca096c30d800d010e2cb411e8059187643cc10347d3808e186c3e986e1122e01dc006800f165a2294a1083750e222cac45486b321d5245e0d8800f03d6082c58081d70926033487f8883111e221c44b80d705511f4e0a3804700ee186c3e98b2506a244342fe8c3b07a20e1c1c28207049e14cc86847d387063ebc0f586c5114d18ee26290da8c2f0e1c6144147808e187c4518047070618ec1bb86170fa602040a347d3870e18ec61a855b008e0e0c30b89c7224e236c00783cf06ee074c09883d11bba245c5fb8bcb137e199c52b4617870e30d42ad837703d601dc1c180330c2e1044600834d2a2e30ec1788207164a19b4658463b808e187c02383c30706449c4958075281a37a412c8f5a8c5b26fc2df89d0864f1f4c4df4147876226420a1c143028d011e1938377070618b431d8f95064e011c11083cf0792003c63581df03a607ac0988ed31f4221743fb906f22e6445c98f4c6b87060034a5794b8964b2c9463589bb0e1626e2635c7110e2e2762592c9d513ae1c344db463b864e0f4459282e50c7510160148404964b2c940234c6987060eba633c52f0bb531964e889530652236a295c07503be01c2193c52b008e097448e897f044201dc1e893a3040a09344c085cb05f20c9a62ec031075d17e61c385f920ad315e4b88b630b0a2dba60ccb6316de16144c84b638b0215fc5ba4b2584420d6a4e6c71b0e3a2752380cc1913aa1c744dc452b80ee0d9c28dc3831ea50d6e2978206808f011c1ad870120fa4ac415882f512063174182890486b71c0402390c50c5a01dc1c183850a3630b41ad93870952273c16e871d136a419426188f91352036c88389ef133d146e03b85b90c5a2c94380852b16c60e1c862860f20ae146c489858f1325146e16e8713138a273432985050a352d8e1e883c30bbe315c4e7452b8e02011c03b85cb16c6011c2eb8b250a560f441c3838518c7434412647018e022c94483897f0b1e25c2630c2f520f927be33789ee98bf275c38789d4808f431462f8b25008e090c5bf4c5f8e022c9403b8b891222162c4844c5d8d060f441e1838707921adc903959698af1c6438989d90ba2274a62ac36706d23c3a629c71911491c061e88701122f0bb431d404787a20f0c2f08583008d1c0638089110ba2172c1024701964a01dc48a89110c1e312c489870b122e0d4438086bb120a442c17283111205312e1788bf4989307844524c378e2e25da60cc7190e3626da60bc6b70fbd2fd61e8863baa2e18ec1ba4b258c5a1a761c18fac8c770d2c127462d8ac218b434e863b17ea17442e58b25070e272488c8204964b1a745fa85cb0ba20a24316856107a20f0c1c383c9182e15a460c86850d66481c5924c298bea155a60cc5cb0ba201dc6148713183230dc62484110c3931263238208986f0e1c2ad8c35856a42c2614c387139a446448b4c19870e25ec88c8906982f172c03b8387137a155c2ad85f5056a0b044e283750e2625e25fac63b0d3a18b42b08077070e0e0c5fa8221182e155c2ad85f90bea30645f383b1185215a44e1870b138930a616082b500ee0e0c00689d513ae1c3c3868981136e0de40f5918a98330f442b083870c5a1a7431d8bf5182e155c2fc85cf0491305e1c189c90ad226f4612898e97eb18ec34e862d0ac201dc5fa89c916f2272c487870b0e2e0bb44e689b1225e07ac44f4bf5870e155c1c391190bea244c48a870b122d18ee2b083870c76156c15a86a28c77158434e863b0ba2172c86a82048c7715843168077139618ec4e6870f215a25ea31dc62d13961a742b083d107862fd44bd863b0bc600cc44f4bf5a1c60c744a84bd58986113234ec5610c5a0e1c4e391190ab60ad4160869d0fa62fd41ba897e97a707ac451462d8ac218b45e9838319ee2f525e9c3d107922e045e94bd587862f525e5cbcb139d2fde2b2891097eb273c1af807707060e14345871316de26fc4e986850d6633dc9ea462d8ac201dc144862d17ea305c023820921aa19c460c8c2917ee158c38989c518671a14617c6b3212530a64c0856312f130665fa85610a82300430e4c1797ea18b42a0856100ee17445fb856313861c6430e8c0112f12fde5fa862d0ac22fdc5eb8bef11493006b09910d08212f5e5eb898c97ef42a45fac62d0ac22fd42b285672aca27025fac56107060eb4484462d8ac218b430e4be18ace) (ReplayFast.packedGroup 6 0x124cabf82b121261adc739813914fa0c244a280a911651b6e0e780ad05ea04e400786da8c63073c05682f50272003c31886db81a228bc0654631828e1b6c3188983015a0bd409c804700ee0e0c4038db88db702b417a8139008e0f3c1e186650d6630cc36d82b12afd18c63e98630900f0f3c1e18383070a1294334843c8fa70c8c17a463185ea073c2aac31b12ad0c0e4e8871b1369073e95880ad85ea073c2aa87d30aaa02b4318830311f20a4c3388c328c63155403b87190aaa0bd40e7830912d9155617a8139039e051c54f8147130202b462a8c330ce230ba181c0ad05ea04e41c1800f190a03443378cf7186502b60568147060625fc023861e860701dc17a81cf18c20bd43e981cf85ea04e40a3804700ee003c0e784230c62050c35b83030aaa034447c89cc8c6301dc0a381cf08460bd409c8047001e26044c2870b13061adc1818555128e034460c4423995a21420e7c14700ee0e1c1c290d1039e108c3808981186e260a211c2f50272011c1e783c30cde127c37041cf85ea04e40e79060815b051c2118077015a260c0238c888847011c03b8147015a2dbc17a813907a21c040a181cf0c3617f490041cf879e003c09a863b0261050e62f87190e262762056c56105ea011c03b8807185e0a4c33883031866321463082930ce230cc17a8139028e011c03b83c3130a1c444bb80ad00ea07e448386e105c211d424981ff12e625e41798655039d02b60a38077052619c461989850e2225dc00782f502720f3c0238303026a0e0c1c28143015a18c424984f5116a25cc22682e30caa02ac2118974990b011c18182f5028e01dc37082930ce230cc0078139079e04d465989850e2225dc24980cd12ee04e41e19199070634146428de3027e373a682c1e7112532ce149867118663186389830912dd30be17a8139028e01dc0078c6101a219bc6598493185e1c746568ce1936a336634286b30512424a617c38312ee1c4467b8cfb185e2612659c2f50272003c0688c8f8cde31b61c18385086d31860a3804711f2251c60cc6e100ee051c17a8c55183226143888977092625cc05983831ce53156144897e98331acc3428139079e0f0c00790930cde127c8328131061e41844ad48f980ee0e0c1c2871318da2b6c17a813900ee0f3c1e18383093e23e41b4831b061239544ac894509ea436a47cc139079e003c5b190650262418418489450166257a08fc8f9023e25a25b1c9a501662562403c2f5028e260440389cd86362552403c2f5028e260402383030fa70c244b546318ce218c2181c67122890bd60a3807707a20f0c1c187d3139a0c0c17a8c1918c2201c24c849b195a2d8c4db8cbf185a31525b1c077028e1f4c4e6830305ea30646308807093232b4359849b0ac211d416e871d136a266432a90eb191e073c349480796de1c0424a880716c6081a403cb6f0ac20e1c2c1857916f2201c3f788611966255418e89d499671c649c88956900f201c38c89a31386141432a851e900f27044ea8659100d3186023838300ee0bd40a38cb3070e14fc3368c609967306417a8303139a1f4c0a3804700ee081c66c8c610e3a0e1c88c83830932323c4d885631965336617a8303139a1f4c03b83d107860e0c66c8499093632b44db86b3197e588462acc5526da480266cc2f5028e011c03b8c618c3e2dba629c387070651ba60cc07706060bd402387d3139a336438083831832229c1c180770fa60c0c17a8047139a33643808c531833078462a4667875e2dd217ac04705ea30642ba857f870e0e0c333857f0a7d306618189cd0fa6011c03b8c1909321abc6554c1985ea051c0238077070e0e0c63082070cce306429f4c6180ee0c0c4e687d3070627f40b88c5485eb0c0c03b83d1070e0e1411090a918c22d8417a81f90cd6318a17ad0a90606088463082f519bb0c744a94cd980ee126433890f1195933564da8cbf8e3a273a55fc27b157d32ce1b38f58995b32b44dd8713136d32b638e871513ad318663089109957274c38a89b4991f26bc38e89c097a70e0c4bdc58b07590c0e0a3804700ee0e0c1818bd31305201e282851e8aeb4ac41034303991e273423a87d3028e126424d897712e625fc0a38979060615d44c090d52ac915d632f8147008e01dc38889850d66185c36e897b0ce2158c4a381cf27210c0e0a389790cbe011c03b8561060626043888985039e1acc9c886dd0ce2251a181c56112f2197c8888575040e25ec4fe85050142147c4038302991f27343e98147008e01dc1c38383191e126433686dd12ee14fc35989850e2225fc2bf8980991f051c0238077130632261c18bd38d8a3eba4e6c9cd028e2f4c56d898297ab164410349cd870601dc0238db913992db61c28bd4939b2b6c64487d300ee27341c18c54939b27345b64c8995b60bd2632c669086d0bd6023838707060bd4333853f0afe274217ac383001e4ac44ab820705ea57b44d18c651186033cb0f4c65a13e16344e84adb808e1b823e9c7d3008e2b6c3e98bd3808e01dc1c18db895b71b8446f47d3828e234403b83cf001e1f4c56d88dd0e3a1c4c46c88e111b61a1483286b3051204c484990610ce2233c18288ca95b7051c46887d3008e01dc56d88d90e2a1abc4704adb828e23443e991311156124c46a800f019a0e0c958961f11951f4e03b83cf07860e0c1c2800f11be)))) (q (q (ReplayFast.packedGroup 6 0x15e43539425113e22744468b210bd6464c9cc458d8b7e0bb42c1858d0ac20e1c2bc828901661c243a2872f115220444e589d5138625b44dc85e510be20cc43b8b21277e50c44a184af11fa2ecc4d548118ac216342c185bf05da02cc3a2872f11521c2435383870af20a24006800f113e229444e889128420d0c2f2885f106621dc59086ed013e22342578887176622622dfc5bf03f2224c453831d111d16fe2c1858d0ac20e1c2bc81430e12229c44f88a5113a224c445865105ba16fc282868f179e14720a1c1430146260a01fc0a3007e2762403c05129211f6e316892a8fa70e1c106820f111a416444f470391d20c444734701896226b237fc2d30f791b6e18e830b12890b5612c82d4891f0d4424746a384b62b22333c2d90fb518ee1a88a048c630bac4fd462fab8a27d21b7c68506dd13161f09458855f006415744c380360e4204fc70d013d0bce17182f2894309745584441abd257aa205c66514f10ee61a890ca81471b040514303852657e217bc3f12c690bd62cf91a285ab00648ad415382a60ee2157c2592aad075e1c0950a8167229c051c0b301460dda059c2f5016506ce0c78eb48167050c059807713021c5c4bb80a30a0102ce0a1807713021c5c4bb80b3128e0b5c145803f130a12a426184c512ea23ac58580db0286260433d807716de00fc4c28387070a1aec86893152c42179c2fa840b16f20d1410987a3055e20e44089397105a25e43398972816700fc0a1898500ee0e1c1c292b11302194438b8977016606cc8688a9e8367050c05192b11302194403b871712ee02cc1e783c30cee367a059c14300ee00fc4c28383015a25cc5ba8b6d12ea02cc31a8675036625e447580db075a050c4c0807716de00fc4c285610b1e2e241708693220e217c2548833100e1bfa059c98116ea2db44ba867b16de0a4c3428387070a424c86886a512b60a3456f856118ae163c2bb897917122de428282e114665012056c383070a032424a80b28147050c0eb80ad12fe028c871858b12e1028e0a180ad03ae028c4bb897f05ee0c0c16a42f785ee25c42c586a285ab251c4bf800f116a0b544b980cf08ee02bc74b43038286075c05680a312fe0f3c1e1849d05ab0c0c4b840a38286075c22081d7028602b436d8973079e0f0c46884a508fa34144688973001e22d406680a283af02b401f81d705760d441a5848f12de19ac188895883af02b41788374815b01dc0568717036200fc0a181d716de26144bb82d50d76436c98a863b2c4212a426185f511d6102c4ba8b79068a036c10984a10c5e341445a462f8cf60b8c07f8787219a18bc86c44a1870600c433342d58286075c03b80ad0e2e25dc16a844183c2224a16ac143153d075e03b80ad0e2e00fc006800f03c6075c5928b67284200cc195892483af01dc38b81e302720f3c00781d703d604c4454831720c222420f1c2d503c607ac44242d5801a003c46c81df2841072e1a58c3a815b00fc0a1898113ae0d4461d89550286260419488dd03be229201fc14300ee1b9c0568b25007e1c2c4c0837703d6229206fc2ed040100fe03b80ad0dce2c940a183cf0786003c4c182d5039600fc06f81eb03ae078c0378131094a237c1bcc0cd1629037e03b80ad0dce2c940a18983225201dc05686e7164a072c1e783c31b3d00fe1e783c903d200fc06f850083971b9c03b80ad03960a240a1898305aa19dc2478b2505ca11041bc448f87a20f3c162834b094111060f588a685ab01dc05686e703960e0c16a89950b1e0eb216ac077015a1b9c0e58383040e30945f340ada56201dc056848f05ea0b542208990891f274438689b4815b0bd417880ac85eb050c4bf8bd312e1050e03b82f50dce1c3c0a18b6117a6265217ac35f00ee0bd44ec863116de275438189c3091e15842b1861716f1123e17a89d900ee18c41af89d505ba1c0c4e18653091e48ac403448f85ea276403b86310e020d7c4ea82dd0e06270c5ba8b6d1356194c33d848f262a23f44b6833d051a036c3df807716de1f4c5c488f98b1e1872403cb6f0bce17f42fa840b16f2084c417470380ee0d7c318870316e91f4e5b7820f041a2de42fc840a8e0718c403b835f16de0e0c612463185ea18c42bf89d08c630bd431889d08db70e0c1c2800f145e19a4af686db05d6076a318c2f50c621a6e2c589948c630bd487189950883110410343038b161a6a17ac32305ea01dc38d8631060642a44038703135e15fe2bf87d2900f01dc181858b13151c0e28895648c630c8c38183210c611f4e88a93a28e070bd49588cdc8c630c8c17a8bd311a60c8c17a8bd30c62247c0e788948aff173c2bf46db87060e1424a8c648c630c8c17a8bd303c222522aac387131e15e448442f580ee1c641af88dd16de1c040a1830b12d61aecb1082f5125a31240e788a485eb0f449ff41cf80ce02220d9c35d0e05051e2c28bd4816719dc21f40ada1525612054c1b3129602a445c404780ee0e0c02382f5027202b431881cf0db61f4c4038faf016627643618e7508722d8a059c0770fa602cc17a81cf0e1e1552059c2f5027202b43e986db100e073c0a3804700ee0e0c4c189471f5e1b0c73a80a9016622d451789728fa7073c31880ad028e011c03b87d310a244442bf820690a332ac4bf47d395b602b433286db039e1a0c17a8139028e0f3c1e183832262) (ReplayFast.packedGroup 6 0x23e448741c7867e217c43b8ae50dd904160598bd305f601dc3908733070e15e40fc8105136e26ec4d7894d13620b742b188f910be0c1441989631642090c49d4105816607e41c3857903e217441288bd305f601dc3908733023a030c08286b7025212d4121909d03e6193c45283c9070a0f3c268905505ba1a4442f8877113222a416e833f095e071c377899d0bd624e20e3c4af10121bbc47b85eb11c904160e38105129e0c144b241c792aa0c144b54105820a25441828966820b194c16e86c10ac6141447c885f10ce218443b881f0f7214741a0894510e6028455581c712be0414459434186fa0ce418289590d624efc25686ea85f7030c17d88930682226a1a1ccd512fd0bee059866502f50476286811d02f718ec44d411d80ee047405988a30e66229208ec50d03e2030c05983d10d1626f403b878b199230cc3a7817b02fe2d8c1a1811d014224944bb89bb0ba20b7419f84b50dc6258c352824f05f617e43e789b10f76218c43988f9129a07fc4d743438a1a26f403b878b199202cc5b1888b03e205fc0bd811d0a1a26f403b878b1992030c34580b318661d3c1a183cf0ba212d437194950d4a0de43e6889106720bea1bcc2dd10f221843b2837912de0cfc37684a9095e27ec4b0437990f20c141bc8ae5277d0de64ac80c913490d0e0598c3300ee030c1e7898502f604745b1891d0ba212d4371949512b61a941a182fb0f9a21e49df84a913f60de25b1cb63198a37843f482591e312d8e1298c6f0fd2281612a8f36937b1a2c06180b3084626f4619871d18a91e2e05981f1018616342d7889b112602cc0dc888f110e4f0c18288908a1b02cc332850d114a226c03b80c30e3a224a286c1f10a1a02cc338888e8a1b02cc0bf8665114a0284384864f140907c606180b3001e07c40fa878b0e122d8c327866f0cca19c4965850d1156235446e88cb015e28125b1c78b018607c42c681f5199202cc1e783c91866226c44288a914fa2b948b68cd094fb0e1c1c28b9d0c991e2e44d8077018607c40fa858d0166003c5e9871d17aa03344468715199202cc3c58c3313fa23844d28b6314f92f5603b80b30cde18ea5e9c0c3112529f623c8e5a937b030c0598ce1084523e632985630d1d1e2e06180b3197e3364211463b8186224c05987151146336445443418e3a22920f8c0c3079e003c0f894a5256a224c44283410c630c6c4474341801e0034a1080b3079e0e1c1c283c9289a19c444b8c330c9a11e4454916d15ca35320f8c341018602cc0f892c91122224c184888486f325d425789848683372c44241ab801e0de446a40c3835602cc006800f112e26f40d880c3289a43fc172863b11060284454878b0c620dd4452873d28422b941a08a3311311e2e05980c305ca18ec45490ff0356225ca2689bd11f222141e1806f079e0e141e482c3069e0d54a9481ed110e113c2498a7d1131030e05981ab112e19bc006800f18da124ca1080c317a60acc5fa40c3801e003405981ab112e19bc4de8c6d0926508423a888f03621c2439288a915ca030c3c54bd3816606ac44b866f00ee0dd415882f11866229438888a8937b02cc0d588970cde23e444283c300de0e1c1c28377173a2f3432682b113792f3615c82c506e52e761e7800f0d6e1b3c09a8dca96f3320c4da4b6f8cca30ca580c0b313df0e0c1c289ee818b0314555c66f087d23e605981ab07060e1444b866f093610da3c5c0b300ee42ac39b88a4887f0e0c1c2849b087d0ee6866882c83d30e1c1c28bcd064e1a1c0f4866d0f1507a61c38adb0aad06ae47c80b303560ee40f488a2911b199445241e98bce02cc359868504420e1c1c282890bea193444f866d0cca19c4555889d114a223c41f94e7272106ae45488a301660e1c1c181ab0cda172c29f8581112906ae5bc8b9d11362ecc45288f90706227444a8569035622340f48b2116de227a0f4cbb3114a23e444e85691066217c1798b01110506ae5bc8bb3114a23e444e85690caa02cc1a6864703d2223c4418105035654ea5d9cbd311292e7603b80b30e222294451840b0b1622525bcc0b30e76228a572cb7915c923e64448b9d114602cc39d88f911292e7644480b3070e228c2bc873b18012c2e4e985eb138d2bbe16482bd0fd126f615d83728b0727042b389bc816702cc4518583001a2bbc02b8b0b0b1622925b7c5770759229e1c18615075902ce2c1800d15de015c4518383184a0eb42b0857716de02cc38488a70ca2512443387a705c22bbc018889d274a227a5c4c9130ac624325bcc4a9095e27ec44c4b7587060e1433b843696df160c44441e983d241ea5b0c20f2b592cbe32b8a049617160c6354ad393a2254c18e897e8db71b6c5694ae5896e221a56dc3d1001a0f240078c091856180a564c05715dd1b6e36d8b2e95631a0c3428748945f273c4d488bf12a628bc4cf4a9f939e271c2b189be94fb12fc77e45838b06228a53cc2b7058e0902519c3cf070a0f24226845101d61342517c0af1531281616b8b9d215527ee1c280eb089d27d61e7800f026e54bc09a49cd85c61a424d6c2e305b62602473c8b5061622ca32ec65d0ca22552408c35316fd17965eb898e8b7f17ac9cc458d801a003c2c645838b062b922c6c893284206fc44145838b7e229c2c180a30e5e22a22c1c5bf114e028c30987090b1a0d2c2c18561070e)) (q (ReplayFast.packedGroup 6 0x3164b8898b013e264c38e8077001a003c3a580c5037a06e40df83b711da22dc2d793c312920c144ae40c5932e0cfc4c589930e3a0b741b687dd10c61d944c380c50539027e4b88575132e1c5419f80770e66265404f8321063a220448f89490ebe07e4145890905b20db22bac2890ae915664c88289018602b423d85590aeb1c9c5b781428ab302b4061899108f625c44c589930e3a01dc39089950a1a156418e944d129115664c9899512e20b744c5871d079e0f0c4c3849d08ee1d9442f8869219a20941b28987131601bc1c284ed095211344c4944f1e620734476450d932625c44c5871d00ee1c844ca865100de0f3c1e18385001a003c45b81bf139a21a4412850d130e127423b832309da3cc41db84a90392113447684b1131114364b8898b13261c7403b8721132a0e1c1c2831d061625244ae867721a111ee4b8898b132e1c5403b847b0e96262c4cb847b13260b7438a83cf070a0f241b2829d018a261c3b2885f219a14342d78949060a25749e184d111da113453389888a1b0f3c1e1800d001e0edc24f831b063e0c244a4891f12ba19c42e884b4818b003400780c5289a0edc18d8948853b264c16e898b132e1c5445b850d0cde265c4c58383070a28cc21e8989014212bc14e450d916e264c4cb898b130e511c519885f13124334257951a88f71c5403b8733132a0c8418e830b123e25244ae81f9121209ec1218936813f50dc04f84a9095e23b41bcc9fb13110a2e006800f037a06fc1db93f5116d030e061828b132201bc1448033186619b433882088517030c056898b132e264439d80770e22510c4c940c3932a028c061872f1321030e4ca80a30e1202b403783cf001a0f244cb86a70516242451984cb13120de44c7847b13262f84328868d10be21dc2df80c3126e23b40e9930100b2022a1bcca33132a028c1bc847b8e8226421bcc9971316262425789950d4e028c38489930e8e0b842fc8225126e217c1a39576851726544cb80a3015a262c11089910e8215540eeca33132619440518709131212bc0ee887b10c61a348558bd703fa25220eec6a701461c242df80c30dd224dc47685e72c3902b6056899081870d2425f943c815b02b448485550186264c0ee87090e8a1ce43968971132a265c16e86a7016702d42df80b3126d077605689090186264c2aa867f051201dc051899506f207744c68bd712e2194c16e8713132e41946168c3311da24dc3388b87067a084c4a489890516036c3df40c38e7e42a205ac0a30e12194405a887a81670cfc35380a30e120e14a1b86eb0952179c226961d131212fc47640ad80de02cc4c980ad08f614344ca873900ee030c389827b132e30b449b450d8166264c4c685690ca619ec110838501461c243a2872d289625c44cb885f04f61a9c4198877126e50dc2fc84a90b32263c2268505275626242228d450ec111ee1bc899501461d144b8827d08f502b60598993015a0de44ca80a30e8a25c4190847b863a247c0ff8948887f0e0c1c2867313e50de603782890e7219b403b8c33132e1c4c061c0c312e102b61bc80ad13de2652056c00d001e028c3a28971063a25240568323076d0de60598993131a15a432982e100de0034007898707161a4c42f887706f2265405187090e8a1cb44b8899706421a9ca1b833f123e1bac1f983231ed64cfc1db80671bd90de60598993130e26342b4873900ee07744b88713132e30b4544893683bb1ce403780c383d60dda059c2210e7e15fc2ba406f91462ecc03780b3112901be580806e8167228c1c183ad075e00c42c7856117a6229444b83791112195405987d304f608c2059c0b311460a246198671185a01bc0618383075a00341d7940703ba2f4c499831b11910de65e980c30c7e01da17dc5cb0b0214fa0bdc2930ce21932061c0b300de1ce4451406f8186224c006800f284201bc059863b0e3a2232037c06f016605ec24d8897070e0e1403b86d50d9e0bec44782d1060a224414a93c321a2193444388a90d121a0c44c8809114905ee03780b3079e0f0c442849f0cde05ec03b82fb0c610d0618c891a85f702cc03786cf0daa030c1c383850526193415c87e305f616341a0849b03ea333a1a0ceff02e2333a17dc3cf078616bc88441c78d6619949404105895e26a2037c0b307860414038806f079e0e1400683c9001e508445185d10d7243ec45287090e42071c447850d21561adc9e1885f08f6221c26890cd112e513c55741c7820a228c05983c300de01c487d87211152030c44986b9114a1c242e8800f001a508433885af06f21b8c44188970d4a071ca2341f3896a09320f8d3b50fd104761218968820b228c17d8077023a07c405983870e661c845e981050af210fc06180b3079e0e141e4850d278607cc26880c520aa22944548887112e0d0444c450d801a003ca1088a511522244572888f14ee42aa21fc0c3016616bc0f981fd278610fa256c33f067225ba21fc00d001e508445288a911222b9444e889f0ca6158c55b4105820a02cc08e81f101860f4421f85af03e64f0c126443f820a08021a0c2dd10110416059838707060034082866d196207ec2c08ac8820b02cc0f885d117a60bec03b87210e660f440828c4b040e12d4371824f0d4a17e41bc88a505ba226c21f8341038e22a221fc9c5121a266c0e3855886f3032421f4341a896) (q (ReplayFast.packedGroup 6 0x40bc7ff902d1a7e09542b6432780ea01bc0e4831b8112019c102420b841601d403781df013e013c045420b80de01d40ef8bcd0112019c10086e902f506366148372826b360c6d990751b0d01d61e1919900ea1d9208fc08b00dd043e158837280eb027c037838317b601d2041c38f27cd01d6006809f07060e1400780751dfe19bc3e980830d0610f4065817b0d9e4ac2041c075001a3bfc3ee809f0cde105c0ed810f010601dc36790931a2632045a88d2e8107020c211410f87060e1434f843c81073bfc3e9866f07a20e0c1c283c9001e1c241db82890106187c30d85770c1a10f432380ca81070f441e183870792481c15c82c506e901d604f806f07061f3400681db00ea027c1e783830792003c1d78aa1191e28cc2658eb31332236445d80ad015604c47458b8d1d0101d604f808305f6312c04f806f021e013403a410f810e01ba03ac00d03b60f3c007809f0106229c25a813505f606c41c18c8f019a2c5403a83ae810700340ed808300de0f3c00794a5026a04c435b81d306820d0a041c09f03b600340d8806f010e020c056caa11629020e037804d009e01d601888ab118e0b7c46c88e1191e28cc46a88d7095e036451690e1105900360ed809f079e0e1c1c1800d001e1f4c041867113de55d403a81f9015a1c2439c811f019a0a9415c82b503fe05ec19386a50d6e1b3c09a820b075e1b8c087855f031a06ac58a85e7095a1ac446e420b823e0f0c8cc800f023e020c04f867113de1f4c06682a5057202b439c829314fa236a08fc06f010655d403a806701f7078404440ad8106027caba807513de1f4c0ed806f001e01dc05687e3019a0784105837716e502b603b8083013e55d403a825113de1f4c0ed806f07a20f3c1e183850792003c15b82b905ca05ec5b986b7041603ec3dd85d1026a03342d785770c361834131919901120754a1c8451023e02b41b38f57130a25d425f8ffe815b098c661814902b6391203ac09f03b6020c056831b001e1f4c4f780cd21fe0f0c03a8671079e2dcc03b82a5057205ec35b86cf026a13ca18dc67103d20c2610282fb80de163c5f741e9870e0e0c17d418d801e1f4c4f780cd21fe19c41c28735130206344ba8451056e0a920c6c8b501b22344384806f12e619540558c27153206c40188084815b02b439c873d12fe02b439a8739010619c424c806f03c20f440f9829307a20f0c3f485df0a5e07f40f48cd306ca33b2041c09f0706020c1d7412f89322842041c083093201bc04f87d3001e013c64780cf14220802041c18d010604bc35b88cb06362342097c0830d6e06341848947061e256a08fc8fb11d61c4c47f4083893e027c0378383001e10440418289025e032cb218631015232846498ccd03aa047a318c28911b504be02681e72b85020e04f8383075e027c037804f031a076c1a0808300ee2dcc87582068107127c04f806f07a20f24007873901062e04849866f0daa0344634804d11b62c54054835b01023962041c411013e0e0c0078083058e0b2416090930cde1b5406883af0e72127c0ed800f0c6204bc35c84fc8c6301bc04084f3962a236a041c09f07060ebc1c3855f06821c04007809f00de0134065866d212618c41628689009e1c241a08411093e06340ed8723010613cc18486928e470f44a4c47018e721b8c04f4411893e076c04f83d1070e0f2414a8341082201dc39c926f0c1247c416282c12126157c33686e380de0e0c1d683af009e1652208c1db052a0d040c68b730e12127c04f841124de245a208c2430ba21eec30d8577082113ce03781d50daa13cc4fb9092893f003c03783cf02620754380876486831a0c3329092831b01bc0f5818c83b7076c3dc86850d6605ec04f849f0b120822183c30712b60d044a2449f83b61a14359817b0401076e03781db00ce021c03781db00ce04e404f804f093e30cc63e958d1a55127e34286b302f620220edc8630d0a1acc0bd809f00de0e0c0ed866d17e60eba1adc0a902b23a5a184c31b11960c244a2431b86360c1446741db8e460d6c34286b302f6027c1e783c307060e1400786e3093e1f4c0ed486386b6027c03787dd009e1a14359817b0dba2026336820686b7027c037838306b6013c1d747dd98d2027a3e9c06f0f9f0e0c3e6c04d075d1efe4908919015e22ba1adc6850d6605ec1ad87b88f77174430f47b98d0a1acc04f806f17de1ee462590928f730e0c9da85b929ad1ea6a3d90e88f170f446314765811201ba3b0d18f01111d7e62982008e030f0c8cc46efa83a13f2376c931125e248c471887f12411ba61e8921c85770aec24746958f5221ac34a46b9879e0e141e495288d632aec42f88770dd6274a349c98112e625d44c288eb16e22022348c90b12e609ec49c463f91de231423e88fc8c770ad41608b428c630e0c5c145af91c2237438988d08b1b09ac2acc01b25a50ede5bc89d286870d0c3a7807686db0db44dd870111fd0db61b688f3095e23c21b6c4b7097e269a14ec0cb08710a2e4ec89ab097e23f2112cb0b127d06fe1e783c9037b28cc26541b7938222f44d788f505c606dc5a5417b870e0e140bd412987060e14a8840c38e62028c4e840ad80de0784a20409f815a262c06189711322156404f89930e3a0b7403b80c50e42265409487dd10c60892094c00d001e0c2c82e895d064623b435d8129076d) (ReplayFast.packedGroup 6 0xe0c04f8751139e1f4c5b683af0ca222fc4d480311531082e0de800d007e050c3a4810f8b0a027a061c0c303fe043a0f1c1e109f9069661f800d007e050c38489831346230c48a89d51356272c4b682dd0caa273406c820f051a2dda094c91116c2271a087c387001a00fc0a181bd013e16143a48385018619d43c540c3801a00fc0a181bd013e16143a887490fa62db40518387070a4344327870907060ebc0188a2e814700fc00686da80ef0074a41403f8706028c04f8c2500ee027c3e9803f001a043c1e783c309460e0c00780c30539043e051809f00ee0beca1482068147003409480a3007e06943a3835100ee01bc1e783c30706003c061810f094610e431280ca821f003403b810f0ce600fc0618129014606943a3835103b701bc0ef87c9040d043e0068077007e030c09480a3034a1d1c1a88685082e01bc1e783c3070e0e0c1c290d1086e10f497f84a302ea04e40ef810f2242424c3798de51c5237540c28dd70e05069601f8077001a01bc1e783c307060e1433482f1057610dc25181df06e504a601f8077001a04a44ea866905e2027c9d086a101863f32094c077013e02ac17d81a5025206ee5ba8206834b003401f80770d16027c05582fb122a0f3c1e184a32852255c0d290ab27222c942b085670c2e272a0d2c00d013e02ac17d891505c20e0c43387a7075a0ebc2bb85810062272c9d289c281fb0e14264844c81870f3c1e1942909462dd201fc03f0c4601ba01fc077146e273c0068077013e01bc3e98383075a1584061803f0e120ebc027803101561944346885f10d221dc3ae80fd034a003403b867705760b945a1806e834b0e0c1c2800f019610f4339820681fb00fc384806f03d60e0ca148495087213f405084a901fa0a9c17182d7287a2a3a07ecb2f12b222c4a1e82ab01f902ae00689d080ef01bc0d2807703d61cc41bb4077864e082c0de8561034a0d44342800d079e2d9c03b81e3089e0adc1ad829305ca02ac4d189a1133222e446a86510d1a06ec4348825062e13b44af84a90d761c1c8f8837327c233a2055c1a5041600341e783c3093a078c1a881db089e0adc74b88db015622fa1adc44f034a0d440f181db001a0f3c1e1849d08463cc474b835b091f123c46a442386a2076c1e783c3093a01bc00781d3026241842118e97091f02a445580af1195113e006806f03be0f0c1e7849d034a0d440f181db14120dcc06fc2e501bd076e037800f03b6123a0f1c1a506a218940374077813e01bc03b81e5009a022a03bc917001a082c1e783c3093a06941a8806f089e123c8e48a09001a0f3c1e1849d00ee12b40f189b9118606ec46f44ad9d2e02a446d444f879e01bc1e8800f089d11e64d189d511fa230c46f80d70156309a227c1df03a604c490044239346235418b895e864f507c0d2420b837a0694006806f0e5e00cc051869b0146158400683d10786027c4ea858f0b02178c30d85fd04150ade0f189a311be11e44dc41e38fa22eac46a41bd95be027a0d2c383013e0eb40d2806f001a00fc04f874503d6078c0458089009e06f4193806f0fa600fc3a2874307a20f2415b87db0ae2180c31d947a837b069404f806f037a07ac045804f0112078c3e98423069a113c033818c891f003c8e480ce889f00341e783c3001e033425282c311a9108e006803f034a01bc0f5808903c61d1448b832780ce236a161d2971d390ade2b0803f0e121f6c4e78571041624fc4e9899f117e271c35385bf10ea511a105c9151346250c49786550f95078e1e7800d078604e425281a500de07ac27e81e323920b0c1a786b883c7069404f806f03d6022c0278760837b0694006803f0e8a06ae1e883c318cd069604f806f0f9e0f3c03781ab001a0f0c24e8383001e077c06681a5075d06ae00683cf078612740d5832703c60aec01f874705f60f2400790ed06e60adc211820b026206f459d420b879e0f0c24e83850792308c268844f0415108e037817f071f019c100432780de00fc1e783c3093a1c241c283c9001e033c06682e52a5e0dcc26882c30696113c4fa949500ce3bd437688fd062a23a20f1c00d03c60b941e783c3093a0e141e4800f06e60b0c1a7834b09a204dc227817904170db477a863f204107c615b91d483c700341e783c3093a06ac1c1803f0e8e309433c41ab801a00fc1c1800f18d207c406781a503561a5c1d641ab801a0bc415d8372834b0d7c03783cf001e02040ef81d302622c540d581e32376069445541f180de003c4fe80cd03be0bc40079539019e19ac2478372834b23840d288de83b7077c0664077801e033c81f8e590152235203ac38707062ad2006c09f03b60034105807500ee108c42891110b1615fcab24075841600341c7955300ea16e40f84075813e0e0c1d6809f03b600341c7820b068601bc03a8c69009e199424f820500ce154c1a086cf02720f441e7837d079215ec519860309960c9c2798e2c864f00341e781db0792082c1c783431466132c04f806f18d2013c332849f095a0c9c1b68fd889e738a470c8e2f102a389a256c00d03b6082c1c7834300ea0a5409c83d10036017c3b5906f26d6093a24fc3870706161429f4295852a1adc1a0441182ca47621dbc5830ad215944e441e98cda07a21c7c09f001a229c17d870903b61b041e7838307920eb451985810c26132c193836d1eea)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3eea075c00d008e0e0c7ac86131eb9035630a8fac8187179c4c88379001a011c1c2844d06da1cbc383872112ea258418589aa815b0e0c0068f1c815703544bf40a382ae2d6204fc383001a3e6a01fc6cf21250036037800d0fba013c04f400d807e00340568143036e1d3408780eb037a02ac34b83c307a2030c2ed8ab1079e4ed484986f3014612747ee9025205a400c0f1c4d9236d028e1c3800d007e050c0de80ab0d2e0e1405681b70e9a43441e183cf070610dc21e8a97014506de1e183d10186003405685db01d63f7426b810f236e400a087c1bd001a00fc0a180ab0d2e02b41c38385036e1d3486881e3021e2454185890483c7082c0f181b701d6003401f83c307a2030c05685db12ee12c4816410f8416078c05681b7021e03ac0de800d007e050c055869707860f4406185db079e0e0c1c2823104fa267c4da8c95086e10f425884a302ea38f2118c20b01b6078c1c3800d007e050c0de80ab0d2e0e1405681b70e9a434404f857b01d608c4146830b067a003401f81430e12272c4dc81b916f908c619e80db07860f44061800d015a176c01f81430e12258c4b381b9096235645be420b870a078c22680ad1351078e01f800d015a050c0db874d030206f4055869715620f3c1c283c9099a1bcc22882bf212506de006803f028602ac394810f030203ac0de869707860f4406180ad0bb60f3c1c183850792078c22184d5205a12fc4d2843709f2082a087c10f036e078e26b83c307a2030c00680ad0bb603ac7ee90032cae566a0dbc10f082e00341e783c3093a00fc05681430e9a03ac0de80ab0d2e0f4406185db15620e148128d4921261bcc22689ab08ee269a087c18101d600341e183d1018602b42ed83cf0792110c08784cd205a12c44da410f821e11d4221818101d6003401f814301560f0c1e880c3015a176c03783cf07921ca426a902d097e0a2c23e81e311c1043e2218417030203ac006803f028602ac1e183d1018602b42ed806f079e0f2408781b70e5213540f0820b9e6e062c81641b781d600341e183d1018602b42ed83cf093a4092087c41701d600341e183d1018602b42ed83cf094a4092075c0eb0fa6027a075c06f018602b400687db070a06f401f81430156043c228869715620afc849844d0de60f243a6809f18d20e0c075918d086e13dc044806729aa27f4103410f818602b400687db037a00fc0a180ab0d2e22fc488897f13521a0406c820b021e08c415381b7041e271c2bd809e854f0e1c1c2833f0672274c8688968836f036434082df037a15843d187a7036e08ba118c28d0239082e056803f12fe0b7c061800d0fb606f42b0820b127e083419d86670f4a337c86c420b815a00fc4bf82df037a02ac2b08cdf013e15ec4e3820f045a1e9486c8339023902ae0de8561015a030c006803f02860e1c3a4859520b202ac4bc89c31382243449e827b0ca208340db823081570e1c056800d007e050c3a481bd0186165482c856101561964488897f127e2afc4e741cf87ca566c9a483a4836f027c1c18c5c815702b405541a59fe63d2c8248bbd2031043e05680d584f624fa066c9bf17ee271a056c1bd015a162c04f40ad8706027c1d6806f001a00fc0a18709079e0f0c1c2810f019a0354396844d015a022427e84a502da019c37786ed1dea003401f88eb064223f2056c09f0fa6003401f81430e1201bc0d881e109f2075423c81a5001a00fc0a18709036211e405688d511ae21fc46240ad8706027c1d783cf001e04c40378081015906964c2832311c10356006803f0286184c04f80cd021e18542bb82fb01a9047e6da8db320ce363206ac03f001a050c3a587070dce0f3c1e1849d0fc2027c0378383070a0ebc226804d187e069406a811f08023dac7e48aad2009047e3ff8853007e00340a1874b0e0e1b9c08f8fdf20ce3d8208fc7f70fda41bc3fc876d013e01bc0268031007e0f3c007802920e64c7c1d183a5068a060406d8213026e3bd40d8808103de239c09c89ad01fe4e9c3c38c7b21b103568128fdd206a400c7bc902d00525992066c11f007e00340a18613079e0f240668f7b1ec2082c7b540cd813e01bc1c180cd007e00340a1811f0e961bcc1d7804d0062184c08783cf0786127415380c305120f248b690930cf2193c37c856105f60e141558251039e019c0e491a1099a0a8c22880d5058e06dc13a8691083a0e2c6e1933f1d150aae0618204854f0f3c1e490271fae3ff4105d4152705047e066806f013e0bec06181e106350336254810f001a00fc0a1806f013e184c2b082fb079e0f0c1c1800f094a082c08f804d019a0a9c26b872d05560aec81f841d2c2a3a7c74591c71d010aee061800d007e050c38489a312e6266c4d089a50cb20ade16e868f10ea50da155d0271ee63f5c2028ffc854f0f3c00683c3094a0f2415b8fd71ffa0a768b987f710b9082e1e7800d07861294061803f028613dc15b829d25a2082a14ec3cf070a0f242668c8703dd082e04f806f070606041d78ffd0102552c3be41bb88022c7c6ab410f813e0bec06181bb013e01bc006803f02860bec087874b09f2022406194f2821f0e0c037800d007e050c17d83cf07860e1439684a3021e10f433b80c3040d043e0b881750111030e0de80c30b02027a061c1bd07060e140618673087a082c050810f001a274401f81430e12) (ReplayFast.packedGroup 6 0x347d7800d008e0e0c1c2861501c602a421e83d1078619bc33985da815302a424740e38fa600ca056c383075a00ca055c033070602b461280aa818b00341c18fa11f2a39e47768e028157150405689cf00ea24ac0ff81fb179624441078953001a011c3848b8f10ce1e9c42f887710660b5c2888129045e00c406286c10b8e212c3db80e312fe02ac182811c81c7150400680470e120d7c392828313a62c2c2df86270a9903164a9806f13a22b4c19488db03be12ca056c0ad01aa00340238709018a1f6c4e780fd137d03161c18033075e00341c18f5300de003402380ad00ea0e0c8d080c50b3e038c13581db0be21b9c3a581bd130620841b28f1b01d602048b18dfa83b700341c1885510a61e043ff938322463e3a0dec6c9001a011c1c18f9b1f523d5c27c83651e3903ae006804707063e7427c8f1a81c701bc0068047079e0f0c1c187450e5e06fc5198f9b1f5620841b686c9069e074c7d491c903b6128a062c0c5001a011c3098b2a818b00cc17d80d50b7201d42a0800d07063e547ac80c51f4218648d085e70802038c9bf40ad815a1b0406a80750a8200cc00680470e1207740de82fb0e421cec07580e323423d5c200836306c21fe43ff91330f6a17142e382810b4620fc419883910be21f447c86eb13ad0776006804707a20e0c1e48fa119e63e9430986030de2181c4958725048605ecaed897e815b1b0403a81bd104200341c1803319e60bec144859f008e312c84986cf1f3a458c0568dfa837b035403a800d008e1c244e789bf125603f62828653037a244407e944a837b194c00680470e1207e44a980fd171d00fe006804707060e14337803f086d050e006838319ed038e06a80e3037a244a071c00d008e1c240a1897901c6241a0a1c213001a011c384827b05ba243447c94e7105d031600680470e5e0d7c2dc83d107060f247ca86191f423d6430683e504c645d420040758066094403a80b3018a043c184862c821f0e0c0068fae818b01d406a825101661504062810f0b2a050c128800d07a20e0c1048cd7243a05ea0a1c251001a0f441c18209047619c4152940d26ce07ca087c07504a20c2401940fd979e147a06ac54100662a7c1db82fb1711031600683831f8609547ac40b3801a011c1e883c3070616e42f185df276a184430a87e9126a340a03ac2510066003402383d1078601d40628075016608841288033001a011c1c1838503d21b345e595830a5e340c9ea40c5914e178203ac07504a203544e7407584a202cc110820100ea083c00680470e120b8434a825104421d7c06a800d070608b45db8b5d281a24fc4bf852b069a4722059c2510166031406ac03305f616043af40c5806601bc488858917dd02ce05982510066003402383d107860e0c05a85e1122216246808d030fd102d6019800d114e011a059c251006600340238075114e027e2b0800d008e0f441e18387070a2f2c2f0866d03fa027c56d872521a20c1a04fc00d008e2bbc2b0803300de24d43f482b1198101d62b08251006601bc1c18be90ebd00ce4c8800d008e03140198741013d00ce4c88387016a15e401985610bca02cc2e58074816702d44c8822100660e1c2bc85e5132603144cb8555001a011c384899503fa1a9c4a482d701aa1d14059897081ab02d41108991132a03144cb855503ba262a062c991070e02d42bc8033001a011c39787270e4225c42f2899503f60c8448f40c384ba178a05ac0c3006615844c8800d008e1c24484899317c20b842b4898f131a17e430b93ed126e265c2f38611068e01d44ca80b52719030e4c8800d008e1d042ba809f8e7e11ec06240338066027a056c00d070633cc14483d11896424c35b91e28067030c05681b100de0214056803309c22644006804700de262c39c8745132a25c41908323123e019c4694033932200340238383006603547d74033828602b44c8806f079e0f0c01980fd1316082c273810f0946019c12a891e8287003428d403387d22644006804708021ffc3da80fd0416265401981431325082e4c8800d008e1c8439d847a806702b44c8800d008e1c2403786510d1a217c43b836504aa47ac4b8891f04d200cca1e899681fb264400680fd008d06de0aa815784b2018a061c0c3013e02b4006838302ae3eb41c2844d131200341c181b71ea503f639c873f0e5a03f20dbc00d1322011c0db874506ca25c20dec27b130106e62cf8a6b0b85030e0068991008e082c25480ad018606fc39c873f01fb1d1400680470e1206e2061c991001a011c0d8828900de0f3c1c183c90d0a1cbc393872d0de61c8484980c3099a262c286804b01fa3e6c2738fa881fb264400680470c260f3c1e18387093a19cc21985992b5e4fca061c38501fa321c2ae80c3115906e64cb8995132625c432882b6818722ec0dc88b4815b02b4061800d008e13dc4c8806f079e0e141e481bd037d082e006869c837b1cbc393850d190e351a061c09f015a2644006804700de0e0c06181bd0e5a07547d588ed097e265a0dec0c302ae00341c18fad036f00341c18991008e18547d7861307ce10044c587f909563e440eb8fb082871d042ba847a818702b40a180c302af0e0c0068faa82872644006804700de0e1439c874503c211344d588d7064625d2061c991001a011c1c180c31f5a184c7d8410f801a011c1c18fb70c26)) (q (ReplayFast.packedGroup 6 0xc5e00694b6861300344fc40ed801a03b2183c00d15b90c0e006946085f7003497642f7801a0c0a179c00d25750b96006919085c3003497042dd801a457216dc00d27090b66006930c85af003499442d1801a473215fc00d21010aee00685fa81bb00341ea4011801a0042063c00d075614d411e9475073a081c06382e901b901fe987807e856f3d247a142ab80c60a9e956876a85430034aee41e983d2379214acd1b25390a4ead99382852310bc2989488851f09ac9c5428da36216742e1428b809e53ca140c6c509be0ff42e3426fa55a1fda134c401054253ea0f4c1e92c663c7a118c61305ed08962d38224845f1b1c2728843157908ae1f2822b080108b628b9519080108ae3fc87f7232a44cc242848321ca171a112c61105ed078e0c781e2843b169c105863d2931085e5d480671609082e00690c5299209c467480e915cd07a678981e91e3d07ce00690c516fe53241a991f104ea18f416393df017e52da0f4ca8b1e710776b0d824c824b497c09241db8b5a2bf2091c145024506fe25893ac801f2da4575834526f2151c011937b10ba1fec3b387ff0eb219fc007826f04561eac01d848d0ad506f6011906f0fda15bca82941682ef4de410993e702ee0b7c278417d82fa06520d5c6f5150105f63ca880d089104be00b812e82f711942148426828f118c9304143a6ce10c40ba932b2465020e00b8082827b0f949f39227290504dea418d570cbe4a82097c3e510ba52a41f2885d27ce520c6ab93790fee1fec32f841d0a0a1fb43b3851d275a2f9441880d905be564a094c3e510ba520c6ab93790fee1fec32f8505041e1fb43b3851d254252ac5f2882b01b20ee208ec16120ed043e04590b4820b1674b1440fd801a4b32075c16328a1038e14782910ea5035610b857321b9033636b83dd2866094488f8dd107a62a9a065cb5f167a09ec5a440b582ea11a405a40c589fa298205ac00d012a04c41aa80e5035902ce7738e8b1ffe4b0470c40ad8e1e1c4c53940aba6aa5912054ca3113e20c3c513409f8f5e09ba03ac73705e231ca037c00d043a0042023c3e500e900fe9ed90dd170900ce09e928d2149003e57596592702036c1a29214801b0e0c019800f12f6027c327800f0066011c2dc849f137e01bc00680b3016a011c04f83830a2a340401f406f93a2027c3278033001e011c2dc849f0cb226fa023c00f0066003402383d1079201bc056871f28762b6a037c00d070e0e0c05480ad016602d42ab806f015502b605483d10786176c08740a98066027c327800f0786127c548800f001a011c39b80a8807f027c00786830cb2197c4e8803f133d01be007803300de0e0c02785910765027e04f800f006600340238383015a162c4bf87430e5626d40df8a3313a604147d5409f8066027c16c82db05a2033406280cb001d033600780330b22162c48840cba85a240a062c2fb100e22fa04fc09f001e0d7c05980b501521994a1690a1040d02d6128800d008e003c39a87330e3e1b04341803307a20e0c1be83c90af633dc0df86030fd20d047d58fb11f5e1b3c1f98fa908ae4dca059c00f052a1722054c00f0cca0a543418033001a011c24f86cd0bae05ec183409f801e00cc054809f0b1650b204fc0a90526003c341866b212600cc006804707a20f3c1e18383016616142bd85db1f2233d467c8faf013e1f6c7d880b51f561bcc35f8224816b0e14254844d0526003c341866b21261a944e382a71352152c2a48445088d02cea16800e815302a405640ab819a3eb2054c00f028e00ca04fc00d008e0f441e495c6801f00341c18f9b001e00341c18f9107ca2e542534075972a0e92007c0cb0152003c03a8033001a011c38483d107860e0c04f825d125a24bc05985e103fa19442c089010762083c1709449006243ba054c00f0526150400680470706032c04f87e91a06185429780b303f21652007c0cb0156031400780a9001a011c03780b502861fa406a9552801f00cc00789ef0fa6033a06ac1df17990316054813900ea0034023806f0706031403380cb013e035430a8fa11f2a50d470140d580de031406580ab00660f441e183870706003c2ed81ab01aa01340678673196103561c183b300650316065803307a20f0c2f082fb040102ae054813900660034023806f0196027c05582fb0c2a0e3c06240ab8196027c006804707a20f0c1c180ab1936038c73c40ab8196027c05480ab001a011c03783d1079e0f0c1c1838501aa176c2f080eb0ea2077c504949b093903ae21f806f03c200cc3e9800d008e1c24075895712aa22c44a5865d05e6218488187f101fa282403740eb80de078400680470e1203ac4d089a30cae2e3c43087f114120034023870908ea1084365831d0d4a1a9c4b990b9134903ae01987d3001a011c3848663015e230c4608b8f10c2440c3f880eb01fb11d43658629083d03ae508806e81ab02a403a803300de2aac06a87d3025e1efa06ac0a91556032c00680470da61b5c03a803300de03540338919124202bc67588ae81ab01bc1e78387070a003c0bf817d03be07241a190d1026d032e006838301563eba054c0cb0151027e06a80750a8200cc04f82fb0b9e249a04fc0d5013e07ec5e540cb8066003c3e980ca815302ac0068383015a02a473d800d07060f0c1e880470c2a326c071cc9d0fd2319a054c3830156) (ReplayFast.packedGroup 6 0x139c9a68a470ff21fdc3f287ed026a145c98b8a4d071a000430f873907461c243968a51109221fc529413587ca017406281e9087a4d34a548389026a00a4b1f8db6887b41fc21bcd8d151658cc6da42bf80520afa0d5c3f903551036b05810e87fb32f485243c3a91e4f121afc02900ba158406282bf82de06920e7d25b00d905f60d8817c837b020492a41a5a716098c0c3d4ff2331020e7c280831f7504de9c187f720de49441c58f54825304dc9bc412186ee0da451c411f8f220482063c08b0ff9031608f9633010a03147158089018d03de29a823d0785031604281e9039e047cb1980c529161fdc837802920ea58fc8398ddb1c76098c86283fc818b522c04487f720de41cc13187ed09ce129c2a080f7018a140c523858114c1031630986050dea031207bc7f70fda129c2a0808920de41cc131823d09ce03dc30986050b2a1ca453040f78a060ddc1b48a3c810b07a40e784e7023e58cc1f28029010a322c6b1948b26a24d64b1f87f90fee061c0c48ddb1c761f9483787ed08de41cc9d6941704c61504109835f1c064714b294085823e58cc6ae81e9039e522c3fb87ed282e4d440c0811f2c6603dc29a8389010a139c2f3812909fa1034530412987ca1fb49d68443282e0fe421b81bc81ef00a407b85b92c8e0f8c0948d5b2c7e0b846b041298052139c1f2948b26a258fc3fc87f7030e06243f2906f0fda41cc9d6941704261a041af8dcf05c2380207bc02901ee359483a963f0b4e183c6ad8d61034a0afa07bc0290bce522c07b963f0fee381409485a70c1e4af221bc5350712179c3098503081b291c52f858b0b1e14145318a0d0ca61ab441f43fd87c60b821e1c3ab0785073e08f96331c4d06961e383c11606522a07bd48b0ff61d9c3fb87ed0ff21f94273802301ee005c8fc9417072200e420d94fc823f07a40d2811f039e38bc8e38dec839f38dc5458dee823f07a408f81cf2046139c1fe8405a6961fe48ca9133046d0ff61f294a31f1908de1bc8237090d073e01483d509ce591c0e791c726961fe43fb81d720de115498f818107fa3d64aec8e6887fb4d8c76243d18116548a0e7c4e700523f141fe8f0b2bb246dcb1f8ead030245ec825411f87ca07a40e783db0a6a0e7c20b811f09ce4d343fc9195090d047e0149631204e4e0c9c587f90ffe1fdc13581d710a641bc3f68455214a4c7c25381810bd610342dc811f25c639920e7c029080a139cb238437238e4d2c3fc87f7232a44cc0eb906f08aa4c7c0c081cf087a10fc11e83d0887f39749718d88887b4d8c75d41cf89ce4d2c3fb906f263e06041f293f70b3e1ffc42991e90ff2075c22d84550fda1f94014963f238e591caec838b039e2c5c2a4843f047a111c64b843c888f08f49b18caf087910feaec8d7926c635a221ed07929da53ca21bc4051f62576421b84231cd910de27391b7030200a4b1f9647084610ce76493651f11108e1f294a2880b409c7d48405047a2a2c42e87f90fee075c8378455214a4c7c0c0840d083f0f941e494f3003a2bb2206d3631d81101601484051b324b8c42e938b1cea1fdc131906f04b6092485283c7241e3b3a202ca8b071636321e8d4f706f106960d281e907a20f940f48e2707e709bc9a643d19c8638d48e38df4879f485c00841a583d206941e883cf081a0f9496d853b250e04e420b93470d8216b426243cfac6257320d2c3f3083e0f3c20281a4879f07a41e7838508462ef47df442387ca0e04aec948b0fee41bc3f6802920ea2124b1f9073094e3c1c0c08ea70bd24c149b1441f87e607a420f83cf177a40e220fcbbd20750fce0f483d107e61014206d051238e3e2a202c1e925b60ff420291c71eb1101696d95d9238e41d473481691d890ff67e295d920ea3ab40b48f0a87e707a41e783851f5e576427391c7236e41d476396371cd504d62738d9d236e57640c0813526ca35ca1e8c3d107ab410c5458f8087a340941e7d467021d0f265458e64825304a47004137802e0f949f3820f026d0f0e1ce829300b10de636485c106f10ee6a518f5c874b0f5c1d2434f869e35721dbc3f908c645b41ef82db0b6205d421593688767039481543a588c60b921d0c3df071f16cc16d4129802e04a49f3438b9516167c1f293830ffe214c8f480170eb605da1b4c36506d23df21c3d1fd20e50e1601484e71f8e57648db963f20ea3ac40c0904f26ca3c321a3c7090d8a0ddc3708c0c85b30fe416c834687070fe417282d908190df69978130837b06f4932942a86f31b248c2436d8cfe1a041d0436387f231348b640f581ea1d8a1b0d12304d64cd207bc023002e2e5ca0b803901ee0e420bbc02927061fdc9c5906f02ee4c7a1afc381002e2e5c8fc80e30f5a04021a7c34f1bf90d6e20b94c0869f4b547154341868240f21a3c3f91702421c06e434382b21f5ca2e43418302060c9b28f00867f0eac8fb839d0b2e0f0421684350aa2216219ec3f905b107a60f48f1e86530f4c8a492f509a90a4ea26820684db13945ec417d8b3e00a41f2838127060a4c9c58b1b0ff21fdc13681d720de1fb422c931f0746036c0be41e99e2607a41f2825326820064200866106521fdc8378e59263e06048bf81491d690cee34386830b310ce60c08263248d0cde37a924686533cc4193c25307ca0c6e0b08660801b003419b40e5801a0392074c00d01d1))) (q (q (ReplayFast.packedGroup 6 0x41406281e9052a0f9427383ff0fee1fb4837802900f6098c9fe91b320690a5693592da851b00a403d93fd04c643148d98eb0820b5344082423782ee5732108c1f7049607a442e87f9232a44cc11b41f7ab9a0f6c5cd800e832b115c26c8843278905de0b2930a827b1584b29412986020e1a02ad06f0fda04a200ec01d00aa3afa00ec19507ca10043ff87b502ee07a48f5826304aa4b5c00e87f9226604f4971805503ee1fdc3f684a70aca0a320fbcd7d2c623bda0ebd0ed173d007609e8055032a0f9420087ff0f6a05dc0f491eb04c60074014828f057d00760ca83e508021ffc3da817703d24b5c11087f90fca0074a87413d80aa04f20cac05507ca065456c84010fee41bc20f4195801201540bb81e907be06545de8a8b1e0e0e3c7864195801205dc0f4819515161a8c785419585424b945de8f0480ab05dc02a4145828a0a520bbd62f001100e612d83db02010026004803907b600ec0ca40098072092c0044105807200240078081214e097c81240f3867a2792004c00f1de6003c01c80f3020a02441ed8437002a00246738ce5028a096c14a8f7f02023e149be817680130054011809107ca0e040044105807639946b7802327160a3c13191b31d4903ce079800f204904061fc82e50b660772079c4a10071015655981e880730154007803b1cea3b3c048814507ca3d5420087f70fda3b3c014828f052a4e2c2538fbb1f6a098c2a0810080132174ae787f90fee1fec9bc80090fda1d9c9d6803701e6142c108838103ee1e7c407883b0a9a167c0eb94a708c21122007c055020a0f242b0838b06ae0edc75d885d0fee1fb400781e900522124b1f93fd2716596425381811d863b2413184430a820fe4194960c801f21743fd87670fee1fb4657825b214e02046bc8023002a00e4a0b8565001d0d5e1c5805506ae128475d4357820a0f941ab438b8792041402a803b07aa0e2c1fe83db081a065220fd08520e646d4786440d90ba1fdc83787f92266574412d90a70102360ca7d9073236a36121eac3c910ba1fdc83780550716128484283d520e50e2e42e87f9020a0f941c0838a8793041402a805d018a0f241db8ebe87930f941db83c904b63be4014938b0802098c3fc8249226616745c843fd80520a3c9c583d584c60afa1e4d0b5010212847698d7b25ca008c1478ed6876f0f941c08d8f07171e4491b933c86af00a42d6825f23850d0683787ed20e6129c13285090a9a20dc2d2424b8102479a0cac179233104062d983f9193d0156080805500ba03141f281e9032a007498b8ad90719065601d83e507fa393a080c05503d2576483a813c80ab065402a81011d822a2c014938b236a3c02080c03b07ca078c00e93170202179c1c583d5083e08f421b410187ca078c00e838900760404b0a8d5682030f9400e9317012200a41c0810083c700a401d83c90cb63a92080c85d2716520c6ab87f90fee099428990e5001241bc3f691b70f3e4a7458b8813020106561f28b27020b041409ec03b1c8a2a2c014938b236a394a082c02907020f9442e938b020a1fe2094d31f20e6129c58b83450426036c0ca93710f2901560f18055006204f47c1843d151604a209ec05504c2005c09e405583c64ed41258db31f06353c0408a8b071a411c820825b236616cc1269499047a148c038820504e6418431a83c100aa4e6c955424b8076078c1a083e125b6098485a8139010236346bf8a8b012236d414a85a7049636c21a0cea3253235ba0f1c1b1025e078a117c3e10681078e01d83e503c608bc5938e50845f00ec1db4105820a4cf20f1c03b07ca4b6c85a813901020d5c0f18b271acd078e1f28b2708ba078c545822f1ae235d41128d7687970ec450543b78f0a3a7214ac0290529050e857914f009a050a01dd2fd00750d7e27a83b686af35a43c28d788683097c0ed424b867a52620f9c3db049500ee01d81f302de05a40f4834115663b021a0c1f302de07a4211803b005242141a041f383e600ec21182cda61600a47aa938b210a098c8d98fba84974b6c85a82610a764a44943839b009e514a01dc1f3081a108c01d802926f6092c42e8aeb2cb24e0402387f90302110c2a0919522664e741668ae103d208de2738236859b098c01483f303d23334b1f9075057e52ec0b4809522f242f408683131f8233fc1e583d3059a0d5c30642bfa3663b5a125c02926f60f9421f83db15c207a49a690750fee41bc8398263233205a48d98f0c8077108c206802903e60d7c1f282bf03d2022c273934d109241d43fb87fb0fda1d9c25391e70302022c01481e92c7e0ec42198121148e2934125873f1472293c0da8567007510fe014937b2c663f1a219cd9b26ca35ea211c05d018a05bc0f9835f07ca108cb1984010fee41bc891930b1f89108e0b7930b1eb1103620683e12bea0e8c0f44385a366096c139827129920b34074939c83e700a40f9843f26f60e140f48341ac7e2bacb198340871b00a49bd9633208d0e161af8447071907ce014843f03e60e341af83e5088e07a49a6884920ea58fc3fb818120de00a49bd838528ae10ca1c2c1e900524dec1c4945708460e12223c38902de0424040806d075a496a21fc38d00ba03141f9c16f037907ce1c692db02d209842dc93b5043a07ca1d1c3e507e50e3602e82bf018a07a4206835f07120ec41f2808b087a) (ReplayFast.packedGroup 6 0x58fc71e413d8ac22b640628055036200240a383ad0112187c52640e586aa0392062c055036203140be813d001200a49bd8e4307ca38dc9a687f92266465427392411bed05f609e802900aa06c40628009045a05f209ec0290012089402a81b1018a09bc02385412716098cb1f813d1c6509be02a81b1018a0f949a687f70fda129c2a0906f20e6098c0148009044a58fc2b0826f2ca637c2137c055036203141f2934d0fee1fb4837907304c6129c3fc9133232a00a42738009044a58fc13792411c7909be2a0813c844b00a402a8009045a58fc71982251c7209bc8c1422d87460152115c5a70c22180a0bed37b1c6d029e17b820880ef28c40f08bf080ab00246f6817d0792029c02a81e910ba1fdc837931f03021fb458b844324261a042538029271609943fc800907ca0e0463d8e29253a111425d8dd5077e45fc17a80771b8507de12e927a814f029c18e40f7a4522ca4287935c814f0154014922902fa07a400483e5190231f4200804715d659643fb85410302110c83792130b6638a40c78dd5242204a404e834e80ab0f240148009014e05f42f383e51c4e37b463d8dfd18fe21749c587f90fee098c13285b3049244cc3f68251162e129c3648b912a4a08b41de82f5045611140a68054814f029c07b802307a215841c4817d0bce00247138ded10ba4de49c587f90fee16cc1318213232a44cc12482510d922e44a9283bd0b4220bc1158835029a1fbc02a851f0cbe0f0a053c17d07a215841c485e70012389c7168ded014e169c30792871c5214b41fc822524d21bec95540f783ee0f440be853500120f947138c8118fa357411e83ab040e081407b82510056043c71886130b361a644fe8ce9067d07de1e88561071200240fb43d18012389c0048389079237b400483e508021fdc3f684a70a822c5c3fc9133232a00a49c582630b7205f42d9960d1c56150c340800918f638a43648b912a4a065422283c30b4614540af88028793002456c8e2c87871364ab0431386265562105c25d04150ee622e951c869f193491f850e82fb00240be8e2e834b03b4229417d869e07a4004838102fa0694545802910ba532c9c587f90fee1154131913320de1fb498f8b17030212ec2218df109ea0a748a484cf07820924127825120c24c54a7c8167266505f600483b9151605f46f743b9801200a41478df4876f13dc2664391810e21321c7c429250d0d3e0f1834f0a5e0e3612e838ba18a2dfc1a9942504090d3e545834e86af1adc5bf434f801259346f94347a52214bc12e85ad040a163c5f6434180de30aa19cc3f909aa0f4c30641478fb2051c0c08443223a4c7a093c2530cc1000e22e8127000657c2194c4f907ae059c234936d094610a436785b50c9906fe83787ed037e4c7a18ec0091bf90516048814481cb03940d642ffa0de435a166c2ff21d10afe18e8a24852b051c3ec817118620674228428d8d9a1d22123c257224609ac3bc877f0eda44cc3da806329f208de191828284231b24ae5916283ef0d3c71641e3801238ba0dec013007506960048e2c830f33a490b919682ef0274908415382c246a209bc4d907ca4f3a09ac5a714b904be1809244816355041d440a789b2115c01483e507020ffc1e187f90fee465483787ed00f6129c58b82650682142422286210d52153423f8483106a440c21280b1014e1d543a9411f805241bc3f6807b06724c7a087c4e508061fe45e395bf0e090216138915e8077095c99f401d85f2047a007c25b047a08148c78533054a2a1c15982750b6e47c4123400980120f7ca62801c80130214004800f25b600ec082d0c516fe04ac17e8083802200b413a403b810a002400781050076010e96d90b504c215848d98b7f04e204ac0968011060e010c02085ff007e463c17592be801f0414041800f07190416042800900ba03140b281bc810b002404292db02ca043a042c105010a020c007843d1f71041611b8008810b020c9da8009001e00ec02e80c502ca4b6c7c18d4f1d4636cc00a930b1f722a2c74d90470722096c8cc81870a2208241e2827304e2081417387928107003c02e83e5010a020c06294db03c5020e0048165037a021400781e307ca536c1c48437026e58cc041408580ba0214062885d0fee1fb4837800f0b7215840f480092b0e00a4575938b2cb24ff4253818104c6110c2a081051f0a3dfc237960d07f2135437a85f31efa0da41a3410580ba031442e87f70fda129c014938b04c607a442e87ff0f6a1fe489991b10b3a095496b85650b850216042800902ca003c1664085801205940de800f010a366409b96331f7502160bb8008801f04bc02e83e5001e06940f480c5269a054c3fb906f0fda00ec1f2828c801f003c0978085020a017409a80c5026a07a41f2934d0fee41bc1f28029255e10fa09ad6111f5d04be082803b00ba0f940d281e9018a21743fc9195226604bc0a98210825f21743fb87ed07ca4e049fe826323660ee2042c05d025e02140fb8105011642d409a843e825f003c0b292db03ee041401d812f02ca4b6c01483e5030e466413183c100f61de43bd906f0fca1f1c3fb928f162e0ffc9e2844309ae4ef47df412f836239ec0978d7283ef041402e81a503ee0212108c4e729460de428b8e5c83ef15841d885b900524e2c8da83d0834b003c01481650349041602e821103ee)) (q (ReplayFast.packedGroup 6 0x60c0924043808606de0048f6a808700240218ffc827b0f642d3853b250e2dfc12e85df0bc61adc3089268825b00247454043808604b40f985a704c249b429d8ad0825b06dc023404380123ff400490010012010c0238f9b253e0024129813d1a5e34ac1058e8a8087010c96d82610b4e46cc8f185ff060e04b40ee41b784a60584155404384c242d496d83e1008605f6045816503b5010e13083e12712169c8d991e304e64c9c578804282af46cc1318b5a82ab17fc0ee80dc827b00248ef8da6824f438c1004121966e09f46089619182503ae86d8b7e814f14ec250825d16fe0bf4053409f86d2544c7884055883a370a023c0091c3100de16090dd221d00261f280091dc600da004c85d01d6002404f804700aa1fe43b68121024e51b46b4412784b24cea090c0eb0012027c023805507ca00ec00c946d1ad903ae004809f008e05f40238dac80130024014804701d60a3c6c540eb808e36ba004c85d0242027c023805500121fe43fb876d20de1fb4839931f094e098c0c08541024e055c0aa81b703d24934075912b0449049e3fb906f20e6098c3fc876d0242011c02a85b3049209440ab933b03a1048642e93b50012011c04f80550ff21fdc3b6906f0fda41cc98f84a704c606042a08127024204f499d81b703a249340758225878a1af4723847125ee491491f948683a305846b741b79afa052c503417d868e487a09ec12100c5049e0f4812102aa018a090c0d704a6364206bc53b07b20d1c1cd409f9dc6027c1f28037880201548bb801300460f941c087f70ff641bc3f680e30ece41cc98f836d22d600dc13b820d01ae0d1443782df0f464df43cd40b185a6056c3de409f81622b6409080552a9600a4023809f051e09646c8409f80aa006c1f2885d1aae52043fb865f20de1fb4839931f094e0d1410992a1105e00ec04f412180aa2b6402383e52a6604846c840b19b2e011e02a80470162049c5348225036d049e023813d00aa0964aa58f528163011c7bb81b70162049c023813d00aa0f94a99825902c205240be81d11ee505f60be8f5483a3074475f41b780aa04f412c9434824f06dc0f44047816204f402a8257008e08f41688109048e049c53483ab0a6a4c2402c91f7073a0cec103802b078a10b421a829f0192485c1aa826d00c652d42918ce9059a4912136c3e50ed61db483787f920e64c7c20182630302135ca3890e8824f04f402a82470212095caa2826d02e21a7c0938c3119f63ec40a485231d9a4bfc04a8301267109b602a82572a8a09b40b08fa884db01541f282470052095caa280630ed61db47d88fa920de1fb43fc85b320e64c7c2019377278a098c0c084d71f660cdc7d54047827a0154058812702720b44084825710ba4e043fc826322660c4c02392330862144406985c303fe167412440478162049c09c82d1027a21743fb906f0052015402385412702098c5758181048e09b42dc8009064e52d42d9960d1dfa4a7477943278d3e025407e9451249a0bf408692171c8e354a189c0b1027a0154b2c844315d606049ce885d0ff21db49c08263048e0b44093826d04ae5514189917f27ae3b32189c1390d3e3eec67e917d27ae3b3c04a924d05fa0c4a168c12700aa05540f4426d864e0152058c0b100aa056c7318055027a0f9409b826d10b90a9e91f80f684db0b4405887f720de4c7c0c08055027a091c0148139194e329474f80470b661504726816102523a5c07b95bd0dc904de00c803a81630b4402a83e5024e0ce453483ab047a14d48fb839d07820f1401482a7069e006402f876b0fda02c47b9805500320f9401492ef030204dc1368f75076e3df2153c33905a214d411e8a69024e01541f281e9054e1db43fc950308050d3e0938e628673049c42e80550ff21fdc3b6906f00be018c839801904a2098c73482492c9a16cc73641b7827a217402a87f90eda06da18ec3d3023d02c6221864b01610b4618e82d100aa056c739431d827a015412c954a85a30b4409e42f78d8a4792168c0552b1a0f941678eed1cb90b3e12b8660854f4b44031429da522097425095fb009203f214ac2510a220e2a137c2a700bd08b69b58608827b08b409e8ad900aa09bc14a814902aa07a40e88ef8852b01540ad8e9c84df08b456c805502c24092116cad91ef2049e02a83e5024d08960b08f7283c7042414a413d827a2b647d7417d80aa0f9442e86610fee052483795811d75051e12981550cc104f656c8f7902432ba402a40c584a652c202ac055005200241478dec80ab078c02a8009005208940628121245201540d88ccd08c604f42918535165210a41fc802907ca10049c587f704c641bc3f6931f162e129c0c084430a8245c48eb8338827b04f40048c8d018a04849148055036233341f281471c8217b43fb906f0fda429458b8ddb088605f2090c12100120154014822482430f9456c83f9018a051c20087f70fda129c2a0906f263e0604014938b04c62c5c22183390dfa118c8b8805527ee0a740d88009011208b4254813d199a16cc172917d2856124424b836906ee0484830813114760ebc2c7858b0132061c52082cf220d08b630f94d8827b01540048029027a0896b1f8e28827b0314654813c82fb118c1eb82d123a6109a09ec02915b2031402a800907ca04f40be8aeb2c7e06040c18e011bb2536c8bf8dc682fb) (q (ReplayFast.packedGroup 6 0x3acc1e4412181d6010c090853b0b4e0c5484c831f075a0f42090c0eb02410df661493dc824314ec1d68120863f3f5470b822f1f3104860219099063e0482192cfd51fd6385c7cc93611e450c7e29d82510b9e07ec23e847708a6313a090c089041a426429c853b0a22010c09081fd00960c940ef81eb1d662a5418f847e864b113c192846d03c20e3a090c0430a2214ec044845b041a426429c8527040204840ef81d303d607940e5932f2a9e2b8c227805f1dfa137c18f41218086144429d808908b6083484c85390a4e113c090846d08e607540f081e706f9113e70b8941089d11fe7f58e171f3248e4744443f9c223f947ca92391d090c562d383c10b9a2a02106c5a7041a590418a843e88fb3f5470b8f992a8e3fc218ac5390a4e083490f83b107ba010c185868524160aec466430b810e11ec8718a57057d0836106813d076108360758315041a169c18584c5008611ee1e88fd51c2e36947fb93e51ef911e6759831e88ef38447f28fed211e3e52213cd931f2a08a47a742e785ce109a227cfd51fd6385c2278ff0841b0ed418a9291061616e42f3847705e2295c3278637216630d4a8b855b14920f2c50e820d29d6292a23bc31521c60afa227c16107ce198218ac5a706161314043430b861642d496d831503be022a18ac30b08e2098402185110a76118422783b108da436c18a4471a64613fa236c035063e301c5fe430b8086144429d8461089e0ec422c85cd010e0c2c1e88a3505750f461e88a50861714ec1d8846d21b60c2a236c0870086144429d8461089e02b218fcc21183e1c2c60e43159d66307c5f58315174d048618f81e1024111867ea8feb1b4a3e645468ff088b731e46788d0b1a32112468e44598a7611561d888cc88a730d401f444fa1c644548c7853914ae438c29d83b1010e0afe52882bf1471112600d948c888f183c222c25d2135110e0ef81eb094510fe1ee80c28867316403181491db10c2e0438a2b14720c2c5284425a1c60f0a15bc2b7084a10cc2748f28887b300c5dc827d171510de235846c856f0adcadc8f2e886b47d4ab996050e3a29d2219c4e309b63c9a216ca51148e1c6c51c442589d63d2426f8f3c836b30f46018c3917c62d9454d80db036a0aa2090cb3707921f04212812104fa301c38b8c14884f2c8c53c824120c608543064425884a136c2728f6e884b3dfc26f8f6c8847131c27094dc883f1f7c1e1440d813a0a5c378828c817f02fc10043ff947e28c41858a6e85d308e41748052864f28fc536871314e10c3609981cb040d0c16186832680ef01dc601830517c50ff611c87e307850f960e58b7e87ab09742ee438f96122b5c579421384264a82056ca45015a290c520432b94063dca18fc38f07462cdc195831f17fd0f46527870b14a50f265a08c07188e1c3c6024319950a2e645df8bb50cae2a62146c28d252a1d22189c3131de10c3618c830d14450c66510831914510f0e12e820887470f0c1d18e38878705840a48f02877f0efc70d815f1b810efe0b0815b1d19017eab7805f1c350ede0f08c1a874f3114620871318050e8e0a68dde87372ae4a9b8b3086430e6c1908af515ee2bec43f8aa287372b1c5678ac510fe2a721c7cb0915860c84579438b812a58e406842b7a0120ada1a7c02107ea3e1c3bb807a824b04949e243459efa13947b9433b87c24544af980708673456426c8d80866f057c9d9433186ba4e1a193ca13142a0c1450b43139da2405a17fcecb1ea23e7c0a48ee12bdd028e1f580210026028c26c929f07fe3ef43fb82ff27d50c1e94f8ce28603053476842f3831e13649ab42dd9ffe2f7477342d38f321e5c3c8906f27990b4627584e11fe10b3668c9075196d08be00d83eb2a9651fca41422384c606045a941a982c22f620ccc4df1fb1058e86e8604824b1fe48ca83c281c3485c04d801080f30424a35816322ce0664070407387c2097c117816500e5011e1f880290249010e00485a7008e4b6c97283e104c204e4021940b02e60b6cafb81a91d7a3bac75a8ef109c601e20d4c047059a4b6c972804302e60984afb83770012027c9b385a707c20b6ca0581a904450b3685a95e32bca010416e41a98d120b2c15c82c50c6618f43428ccb1a6a06a415291f1030a2d1c59f830d16ad088e02392e50086082e130940b07c2169c8d881db293217fc32186350c820bca0dbc25d23b2177202fc14d1ba5011e02f80468367062c0d9405f80be082c0db82230b4e0f7423480dd059a094c00481f31f350b361ee853b044907ce00d81f2844706dc129805f041606dc01483f10012088a155c15b0292392a111c4a1044508962d3825d218a17fc2ef422387ba097486295d303b6098c2ff807b28060b943bc822108ca119c3b6820518b233cc9ea41f3a4e24b4a02fc0091ed600246d3805f001207cc111900104a6477a111c023070216e42f3856104a6316424592c5192a1dac3b782230cbe1fb43b392a117ca0e9c8a980d9080e0fb497d880b101e029440f85070a3907ce02f81f3044a487c00485a70c1e14b436886d9071e148c136cd2f2b75017e02e805f07120ebc043825d04a6286202fc05f08ea0d1c02142458916091417f876a80bf00246ca802300260fc40b0805f0ed641bc957424782c20cc2112c0091f35082ea33804283e700247fe41d18032053c94292f2824b) (ReplayFast.packedGroup 6 0x16e402193b5008a172c01a80ad0a22116c2eb809b075a015c035837c8137102c1d88087149e01dc524809b21660f2a04dc67b084e15a47e78da31a3e3fb470880a31fc901de1d885cb149900d601a82a101c1012e88c86370c821b7a01ac04b006a169c02d822f01c1012e2dc93b5008a026c01a804b00ee487c91983fc80ef012c2dc8043276a011494384170d823f5c7e481251fb1012e2dc8043276a011404d80ef04a2174423e84550096135c03b81208097094423e81f921aa012c044843521b6042a025c25108fa07e4025834b00ef0d9c51f804f17f5012e23e90d5074e012c86d807681df00d407083dd0b4e08bc2ef40e18b724ed4022803501872dfc60b83c280970e9c5308331009607ba04dc0352551016e1f0908a806b16e49da80450b4e149c29c85cb0baa0b642dc8043276a01142e585d70a76144401a809b21aa07f40618163216a4b6c020804f0096004402d91472816126424d81a71f923c7c16881b48187026c06a85b900864ed402280350b9614ec288929901861b4405d80dd16fe436c1a98604817733c466d80bb18f1037607093d4813716e402193b5008a172c2eb8539024e026c07780dd058a082c2e5853b0a22058e075816281bb010c2dc93b5008a14e42eb85cb024e026c2ea80ef0a7614449c380dd02c702241938f991efa02ec70b40ef8dbe13fc15b86b3074e03ba080c08914c103be21e8f7c81bb502c0ed409b8a760eb404d40c38a720d5c36f409b8b72010c9da80450bae172c093809b058200fc061409b8b72010c9da80450bae172c09380350a72026c061cff71ece0d9c5fd40bb84a61d5a04dca7b007e0ad40b18a86806b16e49da80450b96175c2d38035164629e406a93870c0a0854120802f05722dfc00886b7052e526201ac53b076216e49da80450b9600d40458a4c806b16e402193b5008a175c093853b0b96144407583b1119a42d496d932302e600d423083b70e2a2fea02dc4ff056e306a022c5a700b60fe408085a7008a030c02280ef01ba016a022c3d9075a026c1bb820d01de016c04d83d50ba602ec2128043040a08e40228fe107a21a1437e906d28d101160e981eb221a0112106c3d901de026c02d83150bb21a1437e86fb27aa038410080e106120eb41be40ef8b4e083407780c2841b03bc1f083b5013642b402185b90bce23340438a4f149211ec32985fd0bea28741098a4a81df016c293853b0a720ec418580ef1199026e02d83f90b4e026c080c6110dea2a041ea409b8b4e026c061810107b20eb2080c5a701360404061419f8472485c16b4101a52209f402185a7013613140cf810100b60f7410e8089041a0c9210ec5d30472169c86283c304e60f2415290bf043909f604d92a8841b140c216419f87aa026e29d83ad0202016c04d85cd01bb067c17d83f90086169c85a82a101ba020421b8d0b059a331a0cfc53b00b60fe402185a701ba083421b409b8a72149c080805b07f2169c5c08a81006e1bec9ea80ef01c2026a077c5a707c20b6204dc09b00b60fe42d3803717020404044825d00ad026e02d83f90b4e2e0454086fb27aa00dc080809b253209f204dc2390466534c0cf921720da112c04d80ee84fb010c080805b07f2169c5c0843704fa176406e427d87f2169c5c08a810df64f5421b80370a7614449c4820100ae0f74871827d056a0a7c01f843e84fb485c9ee801103ce073420984cc820304041d8921f027904062d3810104fa0c2c2628087057e097450c42bf80b6294451c83f90b4e0afc87182e7149e17f438c8a1d04f23df2185c05b07f2169c2e6830b216a4b6c06e808b03c20724a9384368617173429c852700b6010c185427d8b4e09f426288cc84fb04040fd834c82034a4402d83f90086169c08084c5119a021c1e58a3914a209f42e9831f01ba10b438784c114a509f652482031432438c13e8a4f0ad23d9a185c30b06de0aea080c05b0892173417d85cf0201112629c852700b6169c1a685d905b10d362299388831b27f4175816382124f72056c2c106a20d340b1405b84ba02b430885a70bba2194a428315170200dc37893d508da038402d818d062a1bc49ea80e10a720dc4100921721da025c008405b815a18442ee88650b4e52145c08037062a1bc49ea846d01c22fb422483ad00b5112605686110bba21942d39485170200dc18a86f127aa11b407083e10a222fb4afb8043089208041e78751075a015c01f81e7056a4f72224cfcf1c223f947f684491f29038611c80e129a5016e23680ad0c22169ca428b810bba219401b83e10112015e02b805b242d11b605686110b4e2fb41d8886508a70f84466444f812e4afa1e7c9fd05d6025c1e740ad84ba02b21a5cf5f09be3d92186c377061a54f41a591a687cb05240ad8e48815b02b41ee9389045f0f742d38b7f218a09cc2ff92a701b9083663c8cf1045e342a056c20d0086169c05690b5098a0204288853b089e0ddc1f2444f856e3f547cc8ff11e46594489e43e5815a083485a8081056e169c262853b04c211c45e883ad183e2fe438c8c1c871f37ac0b08f6282433d7c6f58f4f29be44ea056c121071e03ac05642138ac6084a056c0ad07ca0f0a056c043089e1094056438f81d6010c10681210112113c1c781eb2552013c1e190e308f10e3e0908425071d0f2631a863329a60034a4c438f89f6))))) (q (q (q (ReplayFast.packedGroup 6 0x14d4919821c812f08946d3922f0ee242343b58fc903960fb47fe8457037e0472046c22503960234792823328da13f404b8a60846738646d392a31f9108bea868da6844b58c4112422b8316205a0c6c3ab0a6a08f42cd85530b56081c95889fd031a09cc19f4225839638641d58535073a08f414983ab0a6a0e748fb83c7078208f42cd85530b5656dc02c820700560bac3348fc91ffa0fd41c08457054a1b24867816101922ccc80286af19d2182210fcd291a5a06ac802421da00e34bc0598329200908567fe8e191f924014745845707de1dac9214213812e3c92108d5252b7e0842107d16302c20eec330420d80262c42105c0810407095412d8a1a83ef16cc90141efac46098c13591b31e8d0776010865a83b718ac110826b04ae2c6428885970a8254d442788550eda1e0483541cb835e3ffa0e3c26b2a6906de27e833904aa096c5dc41b589fa0ce4530403b803600ea0d7c0091fb1040627e8339020106ae12b859f04d60fdc58c862b2106419c891931d281e17bc10793ab004a0d2493e41a9811e0b920d0c78113d9066600d825729c614da0cbcb85200105f61ec8525295905ce00b948282c714041bb8369180504f6129813c82831c242dc93b500ed04f68f78c58826b279c8bb4131806a4012093c4e503510496004819881872c745f8830f17c5028e1d380a30e3a1c5462840a3874e303c3888c0a80ef00d403b8b7f04ba431435b835304ea0b1c16482b501864c1c0518297062d030e5bf86b721f2030a090cb310e222cd203bc44500ed042e5078a3f04f6287a03bc07707ba038207dc3dd07a6119c23293d50bb503862d6825d0bc101de070807681df28c45378311144d038661a803528f6431203bc0e104ba00d403b80eba18a03a6408942480ef00d403b8707276d01de03b80e9006a17749f68539189e08045bf90c506a609d416382c9056a00b4543831701fa451c05f80c1074606bc10f8321203641340ca904481d32f442ee40e187c20984a3b407788b2177202bca61008729b43888a70806b00d402185b9276a183c297805716fe02ec03b825d218a2cb49b780e10e4a1b4c11592a90476418c1b98197249a43b410440e18396584c10140df86a24e1a06ec253048d035e12a82f6808f050402340bd853a035a05dc5ad036d02b612e81da81470f740ed403f8ac200fa04dc255065d025e254882880ef0f04112406b87a6077202dc2531671012e33f82f4808b00d495b4043806a0d1c01a9467008a0a8401a860f0b4e01141fc8b810a4614bc2dc93b5008604d437a83af0096166c3a4828d047611ac12e91d919d2068422584d4808700d4307804507f24b9404380430a5e01dc02d8097009601ac86240978c1e2f242be832680ef00d42978077009654ac8624077806a4b9404380430c1e012c193805b9faa3fac70b8f991b4a34946918941060d011601a852f008a0f740fb404580ae011436686d3006a148c297860f0b724ed42d3805b047608d412e90c523b24dbc93f8b810c9a33a403b809d0fc603a407681310192105203bc0350a5e0f0a035c601075e164a02dc04b006a14bc30783af0b350116021803525ca012c043860f0089015e22380348097097401a852f0c1e426c93d927f07ba071c5e4857d0409011602280eb064d01167ea8d251a463fac70b8f991b4a028c7f84035809600d42dc93b5008a1b5c09e404b806a18442dc93b5008a012c2d3805b012e1152025c043075a00d42dc93b5008a012c20586cd0c22175c056806b00ee015c7ed409781364aa203bc5110b724ed417680dd06e64a6405d406b8baa175c05e806a809716e49da8045006a1844025809700ee026e2d3825d218a476493f8273001a2e04a69409780964aa203bc0350b4e1844025805b0721012e2dc8043276a011401a86cd0dae184436085a70bae17540d5804b216a4b6c09c80770136037c05e929900820044293861127aa103404b8178817b4b6c0be90b48137161c03bc04b006a18442dc93b5008a175c29d86cd00ee026c05e83ad00ad037e6858d1d032a346205ec04b008616e49da8045006a184436b85a703564b6c09c86c11f9e3fb40ca8fe4813700d42dc93b5008a1b3434193d50bae1b4c04d82b30d41026e34180de80ef4b6c85a85d50bae05f2025c04b01aa07f42d380350c2206ac2dc8043276a01142eb853b0a221b3436b845b0b0e01ac06e86f70e9e18141a9830501f602f2035c53b010e01da025c53b075a010c2dc93b5008a1b0401a86d70a76169c30881ab0096175c3668057008616e49da8045006a1b5c29d85a70c2206ac28886cd08b64f54035871f0136175c2dc93b501bf0f3c100409b85824374139860480d700d4308845880973f3c7f68f951c223f9422b801b09b2058440e4035806a012c85a912725b5012e025853b0b724ed4022803500d648cc87f83c280d704f4025c04b045e012c1ee806b0b4e4a6a035c5b9276a011401a85d70b9602b406f837480af29ec01f8b8527aa0ad4227806e809700d42dc93b5008a015c1fc809b00d60384119804b2c264434436841e81c301ac954409b8086015c2dc93b5008a00d420583b1010e293c0358a49013642cc505409b8ad23f6a035c5a70a4e14e42e585d505b1015e2dc93b5008a015c061404bac26469c1a8804b0c09015e2dc93b5008a00d42e580ad234e) (ReplayFast.packedGroup 6 0x1de206ac02301aa3e6a06cc25b24aa10445e040d59ffa3f240e580d301b20dfc22b80d504563cb46658cc92366096c13190730ef246549dc8e57070a53240768ce881b3082c069c0d30046072c06c80f7001237e207bc25700123e4c26c80ef88ae00fa06cc0d3039601641f3801b001201bc5c940d381a6386206ac1a12245034e7fe80d3039603547e4825700524b0c79240d58046034c0e5825718b20dfc3b5877501aa036422b825718b21dc4846802f01de095c2d085a30b3e0eec22b803f04ae31643b787e718e2115c3b8908d0ed61fb483787730faa05843648333090a106c20c855900524c7c13284b1075219fc9ba40ef84ae31643b58e7f2b3201e476d40d98046021c62d40d588ae51548ab87f481a7008c7cd40d18d9229ba033c06716f500be0ae9239083a16ea011c02f0046033e0048fdc81831fdc8378f3728be36b2024c4e11e6d00be01181cb005e0124060921903d24c94400879d09c20f6c065c18b233204e48e540c18092008c017824b036d02be319832c811b00247eb406f89b23f5a017c1cb0092573412a802e80cf419c25e931c809f0ad413a404980460164011804903960f9c0f484e12ca22e4a024c1cb0046013c02480598012382a024c00900b2019c53483ab0092076c0c68fe880cf0f9c02c84030ff22e4c00c82570eda018c09c913300620e24033806f021248cc2188c310a22034c22685c7285a07fc3608baf177e2a145da83cd05c60ab2037c0091d01019e02c800900923f5a02cc00907ce135c26c8d0f1a263f5c5dd81371d01013e01181cb0012382c00483e7037a3682024c3e7080600de3fc876d2811008e801804f0046095401b81cb005f0f6c12d91990092429c5dc816503922d1425884b7176a2f0c8a380ed20c20464017801080930f6c12d919903c2429a011c0371b4e38640119001002708a4917876f0ece004c7c3404182c2084201fc16100b100de027824b009e008c0e58037034a00fc0208e191f92095c0244051a85a430c1034049965210a49199229200234bc6958e191d1600648e7815b00ca1dcc3b5885320de1e3c3f68b17020e401405984a70252150407b40418396008c0278037034a00fc0288041040a082402486770022103c060843a80830e7c7e483ed1c323ff412b804080a3008c0e5804f006e069401f8051082e094470c8ffd08ae058436493d9090901461cf80511f9101669ec811c80a30fb41288e191ffa010622b8381078e0f040b090cf2492401201fc397007e09541cb853d0a520e5428890071a5e34ac70c84f924162eec24e8e8b0d82538c99d403f807e0104096803103622ed45d78b6b00a22a140268a1a80a30b7c06c80ff05521e345cc886b285a511c5df40418a22094470c8ffd02c24584a92403f806201442c381fb03fa04b40574037809e008c0e58041006e081ca1680d4806f072c011804f008214f402c810906f600dc01f853d06f614a4214819702121a1c04690dd03b207940f381cd057a086c326920b0196046c0c786cf0d6e54f4778403f887640042078b8500de00fa01bc53d0a520e641e083c706f640045c293ed21ba20141a080371502086c12790d10d7602748f840598a7a14a42888059265e0344016802b032e1a0ca1690990d420bc410082b10566019c07780cf1c3103be214920b09f2193436791cf0e9a4e5437883fa819f0944067922d2b2204e403187730ed6134c76895251dd1033e12883bf00c61dcc26995251ff9019e12881a50a5214f41cc80cf07820f141e383d7082a1934033821480834e4c020810901de0e7443896272232209c800412d84ae3862020d39301de0e74438920507820f1c8008e19104e095c343911921461924b13812d018207e48e88041143104b61fa9007044256440cf8ee70dee063c3048263266d03be0fd8e1904ae2ea206ad3db200102be5d78a85173202bc18c40d1900a446402c404f9e4a034402780d501de42bc089822f13c103be027808a81ab072c027808b01a9019e3788a80809f034401181cb0286182c027925301aa296c24d84952636298425884af140229c4830835d01de47241ff404f9e4a050c0df8255085e10c40e2806703a20e5c0279001025a0d940a88af925720e6a0e8c143037e09540e28067086204b40a88b04837f08ac7fe41438286035498d81bf147e0d9479241bf83e23cfc0c2c1b31401035627e80d48287061412a8f25038a3c240269489028604b40a881be838b502c0d981a7168906fe03381ff14fd04b60968e7e830b13f47fe82131e4a061412a8bb8830b019c0ac8b1c81a3072c0c280d11c32095c2188fc91e4a3a2c01481d0820f0fb42cf854509720fba068c1850046072c0448e1904ae286c59490011f923c948428029031600cc802878914023b9c745810702d607fc0684185839613f404480d584262982046d0dd01aa1372011c08d07b608940e581852c5a3f240c28da71ffa0f6c29a839f082e008c5838e8a80471b2422b8023002a057c24288190ece54220c2c535030a0a44a368ad0830b369c27e8ffd1e4a084c0df8255102e0d943648185038a0d0c77380f1053246b20dfcf250226543454d40978ed641bc3b988530f6a087a046ce19039608940468da7012e3f241eb922f0ed61e3c3b984d30702401c27c81bf0b3e4f44a5386c128fa3b9a0dfcd2b2452)) (q (ReplayFast.packedGroup 6 0xd4802843904a6018c3b5876f20de1e0c8418001000a00947fe805509ee12a40d8803102d63a2c05c80b7053613bc12e8bac82d73a2c20e8f9a817b015403d80bd1f363ff4129816b0036019401a90050ed61e3c837908302e70014b12927882d742fc773407b9ed601ec70c414380be42fc1df407b80f6401a04bc14902b63bc485f8e9480f7400c02a814304ae025c0a4815b02be167c13583f7026e01ec000853722ca1dcc19193e882bf3bbc85f8e9282bb118c0cd958b28fa039caa6409784ae025c03141479f4a04047c7411582c2095c03181152009050e801813f00a904ee12b83f902760e947e5413f84ae48f47e48ee7029204ee37a84f707e2039403181810ed60c7442b413784d6094c3bc877f22661ed411b93d0825b3bbc76d858d1d9504ae08a8062823344d4a7d41158ed641bc3b984d329f6448c7e841119d2639fc2c68e7082170fc408f40fb83be03ca066cfa71faa15647124055800e015405dc08100e5015602a8059017501be0048e1480ab015400380bb00de16e49da80091a2603347f040e180123f7a037c00700aa02ec0d7800907ce0a7403784030ff21db47eb93af1d01033627c86d702fa16a429d92928177015400380779a5e029a02ac0771bda01dc6fe80770176001c01a95a10b724ed4088805507ba13e436b8dc9019a38fc14780011aae03ec87e40cd8dae0f7427c947d1c5e375413592cf2705015603b8e29000e01dc05d80352b42389c717826b051e2f140008dd51aae01e402a40bb9c3201de08a8007017601dc1ee80e11f6501de003807720620fac0664077800e0f9c2dc93b500ee033627c80cc817702ec7ba80bb022a3d4c00d83e71ee6136494f8bd91cc601e419540bb822a001c01a810b1f5602ec810929f1d3102ee00d902f28f201e405d410b822a001c085811907ce39cc5878fa8823300d47d48fb104d62f1403c8ecc82170454003803502160f9c08c801b28f20a54a5841199d3e1204813410b80f2006c08580bb28f1045600390071ed604541ee80e18dae038208acfff006a40147fe826b022a3e6c94f8e8a822b01e402f8253169e3b9a088cc9100ed042e00d94b51b79041e7778cbb202904068918f5081ff388c7048e1b1c3e3704947927327f902ee28880ba81e338248428e1e81cb4cc403140d582d6035206cc08102de04240e740cb801237aa003c007018f3dac060c0091ec102ae1f380fe807b1ed4429906f0355008e12b933a800f008c003811d007901265868e72807b008c0038f9a801732ec3b593d6800f00f4055800b000e072c063808b0182531c85781b3019601249ab40cb9b0e360c09d8d72818f001cb1780c18396002c01e8e2d04a6551a055c1cb000e002c01e80ab018201241ef83e7080620043ce80cb1e6d03061f38f37028e38b2055c3e7243200240628e12810f1384055403d800e00f41ef80872c5e031a043c1cb000e021c01e4099a3663fd2043c25504b648640e2403d8016072c1f3803b00b1002e80181cb007a002c04580870396001c01e800b0116026459d808b1e4a3adc1b280c1045e04444ee40c188d205ac07240999e4a062c8bf822f13b5002e0e58023000e00f400583df04aa03048cc400d87ea117c09f82d32999002e06c80890016026411e8f25031628040068b3b2a5e06b41ac810a81330224a6c400b810e0134ae08469047a026459d80f127e6499c005802b262503c659d8355035a0b2cac74099847a11a485e86e5297e002c04c9267022a0ba417782010486042a06cce1905ba3c9206ad0bd06aa53540d640c182da06cc0d391dd0389021e0d38184807b401c003962f0396001c01e80871c320fd427c8257003601843b5876d20de369c4f4921b02ce3b9a01ed0070182001c0e580d30036095c030876b20de1dcc42987b5197600f204ec167021230c4aca95910546488a01ecfc91a5e087c773803d263e148c0948533030205dc136403d847a154c7e4821f1dce4c7c291808f040e059c09493e1070e060417e9211030e027401e40d3a4323862060c0072432013670c945b2001001e01180071f5e001c81280070396034c06a804d01824f12026c0d50396034c00384fd09b20f9c0808f370316306c0da9075263206ec0268ef906b63a72055c0ab269503560e580d3000e008c06a84d9278a1fe43f28dad002e0bcc9ab91f9196a3be40c082c301e2459a06ac1cb01a6001c01184d907ce115c20083370fee0c0474e80791df1034e8018007804603647d480d50396041c0e580d501b2008c0698119278a1fdc12d906f09b204ac00388a1136624a40f5897d04f215ba095c25b278a1fdc83784572ace167412491e304c62f142b7801f004200446bd812b012a0954565815f1ad5046604088a1023104760048f9081b303540e580d301b2047400483e71e424c940c587f720de591403e91b51fd1047606c80d50396034c10583e71b56046e00b8aff02e504669e4825b24aa286c09c85bd0329036606a81cb01b2034c9e287f708ae0dfc83780092ace16748d882630ade00846d040d981aa072c06980d9020f0f9ca5181e881ff2f7cb1f40d986fe02049e4859d04aa1b2406c40f78dc229ba06ac0231f3603547fe40eda772206c94740d58396115c06a80d31b4e03dc07682632366401207bc37f03424942076c021002e0fd403d834f25ce) (q (ReplayFast.packedGroup 6 0xd47d28e231fa6094c0f94023827a3822001c00b006a001400180090176008c705402b8a224aa2011c3eb0046002401580c51f2500ae135807b287d008e0048f971fd2006c093400380164a6401a8003004637eca3380fe8047008c021802b1f1e04049f18e70805700d40158e7f218a097491c80e92449008e01a80b68007002c94c803500063824711802922461dec3e39467246a387a001c00b000a050485f80a10046000c021cfcb28ce4214805400380863e3c0808ecb0ef2052c5bf876d0f220be4001404380563b6c9d48b7f0ee60be43ea80dc8057094c2c64023806a3e947e980b9003609ba005c0230016033a011d003001701b4125802300160302011cf6b0017001436280230016001403680550e1229a45d0922914de1c248d086dd0d6a1adc3598043049e0934131825100b24f2c20140238016001403680550e1229a45d0922907ae468401186390dba18f432286b70d66016401584d7024a028c19e8c350f5100ae1eb802308061fe489983d70e12095c2e38511073e124c1b3802a80470d9c0118c0d024a118c221400b800a1b140368055000a1c240058a6f24521b7435b86b500ae298424c8493165209340ff80a880af002c0368055000a1c245348ba12452135c06186dd0d66015a061ca6f00170014362800500da01548d0800b1f9100ae6018bbb21fe449c061402381ce310a005c36724521c2470c802309ea07840ea81eb1ffe30340058489228a04cc773402386ce48a43848d2b1c3234bc0148bbb1d16008c00c815b05aa0abc3b592ef00561674802878f03021b74afe964f0165015600280d1020e001438480f701a2001402a81078d863dca02ac107001203440028709068a001438486e1071e0152083cf6b01a300145a680050e121b84537800501a21c2437080fb188607ac1b38c0c81a3034400287090dc21b141b38c0d005607ac0a18eb318850346068800481f7139404640f9801238341f5810e80db001403692190e1202043708b4d14dd01b607c80c100d903e607d8faf01f603e403640fb80da047403682552a960162073c1eb181901b67b5900300da0204002921901a31c24370955a80db400c0368e18812f059c0cd94bf2b1611a427a815d01ce1adc8c384cc80db0014362825506ce03ec03682ab00c61dcc26987b50faa171c14383350a22088414c820680db0014362836701a203ec7cd80050d8a0d9c38481990a22041c31c816708d24f84384845100da066c27a93bd297e133c35d918680db059c36283670e123a2c0ad809700da07ac57c410782ce11a45378c0d03a60c3207dc005006202847cd80df8d8a09541b3801b027a066462c916504c6099428b87730b3a1ed43ea82870dfe46bc04d40d1800a1c2437080d114de00ac03c805e80db1b14384815b00da025a068c6e1077e00ac537409782b629bc4f881670dc101ce03980d10032025c17f40d19ba638740a28e08812f01cc1b38023055e04f415587730ed6041c13187d522fa01d617c80d680e73a3c6e0800b1c9501b60b38709163a01b4599871b0e1a2be459a81d321b652fa036c1670e120d9c57c81d301be52fc03a812080ab2ccc0f08c428057278c59940058056092c0158005010201cc90c808120521b840689036800b0014015921900aa01b4040809681e74a3c74040978872002452a8fd72b3e3e42015c0f3000a00247058005005600d49a180e104d601ee12993ca805703cc00280cf000a00ac02c4049a26653ea015c055000a00ac02480d9001202f403d80230ee61dac3da885320de025a042cd170109025e0048d111a1a3f5c0d580fa80f7095c74183d700f63a1c13593c680f70fe40d44049800a01ec0028059000a00ac04b8257009103ee7ef83f90dea1f642d982230c1103e60498e2c805700ac079c0c1000903660048fe080570154002802b01b258248149037017a38c206cc02b206e00ac718802b04aa001402a90bf1a8210ca015c0550056001400480d92c123f5a06cc00501b2033a015c0f30056015427b84a9021202840d8803113c203e453040f3800a01ec06cc00500b202f612a820e812f095caa5402b800a00ac03d409384a6552a015c255000a00ac00480552342024c63a8e0d0802078c3fc87ff0fee385489987b510a6208a049c055000a42fc0048edd23420524167408583563fa203dc07b04a638b203dcfaf2a9638b2015c055000a11d41f1807b001200ac7ee919b0d92468405e845d06fe025a015c47507f20214172802b01263dc203dd0bf00f502f6677856d1f2d021627b90bf07f20d8c07d81f701e61a7c0424097a6e63f7a03dc0091db900160028f6a80db0204af4807a800b00140408073200e00141258055000a48647fe807b00da05ac90c8439012e3e8c12a825b175d025e04b8e8a80db02040b292dd0336470403683c7048646c204bc7851dcd01ee27b8081107a04240b7844101b20f041e2916f03ea07b4a0c8371033a495c11f83ac800b3dac70c807b00aa001409c80bd08c64b1c04b40bd800a050c02a40b9a01e052c0af400580f60154002900709ea1b5c6e480a707ba1b5c210841709ea51f423192c702e2094c01a812d02220064af780350ed641bc0a395a30a22528205bd00f1f4a4a7c7494005a00e01ec05e800504a604c4745933b0ed641bc012d1231a16029a002c07b017a) (ReplayFast.packedGroup 6 0x144c9af8409249d013664c818300990186af080c080bf002401a8fde80ab015400b954880ab0fac9a187a10fee09dcac44053a68a4242022cf412c7e40f2020c25d008900f601a80ce807310e40b49638806f53ec135884b0f6e47aa015cac100d2285a00cc7090017184c003400584c24b6c862810501d220440bc80bf0105000e00180c11ed6000e00c80050006002c53492d52c6200248cd80cf0012382c00480bd00c23fa402a800100c604dc841400b800a002c53480188017006400296310006006400292d500560064005800480573f447e581151c11002e00192d50016388c70d81191c41002e129800b201a40740b0812a8017094c08a8d331a62403c8918023026e018a001c00b000a006453480030c26006496a86e1051246840158009075601b401b8ffb1a42384c7f380fb01020f6c82f8f090d8e29942988521070613ea01bc00907564b5412a803d07b6417c78480d90a2214c429080af0706043c1408fe280570eac8ed92d515c200248cd803d00563fec7f3803726ed00ae1d591db25aa2b84004919b007a02f47f58d1901f616d420187f927961db413193d722fa00e476f400b80320014534800500160064b188e18801700640058073000a0eac96a8253005500fe8b183bd007d002e00c8ae10016386201cc12f28d5002e00c800525aa476c1298ae10006184c1d5800b00be00ae0318771211a1dcc2698ffd0082400a005d0bf1d663ff480180ef1ffd001600180190016186401c8077243200ac27c83d90dae51f40298009000a00241f5825307ca198203bc0030016186401c929900b2094c00483eb06363f5a029c43106d500e600c8003001601dc30c400b8016014c03d8019006a002c029800900b22b54a6881391fba00247eb86c9032a00e47ec407382722b541df40538032002c1258e188017000c01a91a100560064129800b00da014c004866102b63a02036c0091fba002405e8fd68017000c01580190016014c01a900309f20f5c129828900da056c1558ca326da51f42d981a908521b3c2fb82a680db018c3b5878f20de13e41eb847500ba04ec0598fc91ffe11a40b3936d263e0aec3058aa480a713e404790c080173ff4001802b00e63f2409f800b1ffd00f60048e1701f2384a012d4d300a500660428019010200f400183f300d9006600c803d004a37b400d83eb2a92520c1288511047a081201ec03d2532006403c8dec807b0064001861900f200f46f6407980f2021600c8f5280f300940428019003601e401a85ad04ba4b7caaf408580323dda03cd57d1ef100967b58019804a006408e40259f360066012801900f201ee90c805880f30064069802581260092039c035200500961298073003201e4a33802480e7094c62c87730f6a000c00c80790c26486403982630cfa0332039c01900f2519c80185b3049e0be400c807928ce000c8d08c590ee61f543b5861300e613d403d9061023e3b6c7ea814901ad01ee0018613012d01ce2d9824f05f231643b5906f0ee61f54001801900f2184c291828900e601ec745900702b6035a03dc4692caa02740c0931f1a1501ce00c921900f601cc155831280f700c405080df200d01e60018289005613e403c861907ba16b412e90c50dae011496f881104ea14e4293820105920ad49058a97257d01e612980352002216c80140438012384200cc019023a0064021808c80db08f4a79918f0b02558ca3a40438086468400c800907e610043fc87e501e501961f593c508ae2dec3fb40438086047400c40619fce14dc02ac76b20de1dcc42987b51a2a02147f34043803200247eb8043003201541f58b271b85015e12b802300c101560498018809b41c498e4043808601347134043808600d400c804d07d601e420087f90f2238bc6ea828f029a05ca026c019008600d400d954b04a20fac2d694830a224b7c1024043803200247eb8019019e01640b086c9003644fc16740198032020485a8ffd2006010c00c8081047a095436483f314b210e4a7995d504b614cc25a8bb08087000c30c8019007b02042d995d5236249541a9816f02ca47c4017c6350c8214fc56840199f36386400180190e1200aca33801b00060064384802b0ac200c430d802f201a3f2c12b85370ab216cc3b9826304ca1ed43ea824f05f20d9c362809b01ae0a1c0588198805f400c00c825700361b0c8b280610ee242341de802f0062037a015c61f006a187200cc0191f35008e3b9803d0ed5006670c82530006006401180250c2a401a012cc590ed641bc3b988530f6a087c80140238c26401a00cce1904a6008c52c8019000618641c985110719008e00c80030c32006c03c805f04a601943b787e701d600ac2614019806a0134801400b88ae095c0b0803f00c603943b584b10fda2c5a001c00301823dac001c00b000600d400480bb01c2382c135807b2685001663c80a68007002c0028003004a486401192eb04d63a2c1b38e1904a600640ad9094804b002c00192d52532008c7fe80f1004a1de43b693af053a3a2a011c0351a6e029a001c00b006a00140a0800300464864021805904d6002402a836704a604f41418cb91cdd01561ee90bf0159010e00492191c2a024c7cb4023800a002c00183672432010c135805500463e3a02ac26b0052448c3bf877b0f6a1f1c141825104a64c1c91a8a928087)))) (q (q (ReplayFast.packedGroup 6 0x1f540e5826303021f648be807500a5001e0048007010e0184001800b005e0094001825b2366098c1398271018e41cc3bf87b500d6054412a836504fe00ac1108bcd03e254c48c7402f804a46cc131802f00ab4cd4839402f80aa02140c5807f24ed001e00480070b66096c8d991e3281600bc9374007800e0022037ca050032026c0ab400787be01ac11e800300320ddc2d9825b23c601bc8c7940b23b202ac00389fd189d02be1ef82da8107059491e86e1162501de36286c9010500ee03b803b0fd60152056d22902f61932055c04121b502a61ef82e10169028e04489ea804f167c13583f706ca09541b091eb28261ecc3d8818b031244cc83787c50b8a55b4981908328e6419c2898027287a464c2a7409f8116044c04e89de807302540b48039021a0e2ca6092170605017e3e2805e81234cf43bc934e811b094c988404f8b5a09745bf90c525be0d4c027401f88ba007a02fc3f700bd010601a8018803f0fdc5bd401d807a007c063826b00e6010404392db027205b40ba809900c2060c048931d0ef200745bf404184aa47aca61953e803f031c00f8361011e18bc043401f84d60fdc1ef801f06ca18bc04682552826060ca6280408003000452c409d800208ba04dc001013d02660008ee6812f0004695409380023a42047c0011a5d02360008fd0810f0004801408580023db2041c001202101ee000901680f30004794407780023e7a039c0011f3501c60008e8e80db0004746406980023702033c0011d2901960008e5680c70004730406180023a2a02cc001200901560008f6e80a700048034051800234a2022c0011a59010e0008e4a8083000476d403d8002400201dc001202500b60008f2a804b00047e4401f8002342a00ac0011b4d003e0008ffd00023c94b178008801b00047fe400b80023c92004ce1900030004004800a80030004007800b80ce06c4044800b001a005400085b9276a00d486280e91022080413a82c7059200b41818024801b002c00640098002019c0d880090029003e1309367001b000401a8072801709740004009806a0012000c0cf00020fac060803b00c5000600a80030082002c0608001001e07a400f818b264a1fdc8378b5304c600248d9800c803f007c0f4400f801e021c00fc00900c23f8a007c0150006003c0328f30801f00540018f328003030402080150016000400f8067007a062c99287f720de2d4c131825b23664d9c007403d80ce002400a823d04aa0d947f7825b29e6463c03793670a66075a00fc00b01820054000823d04d6019c12a91eb0f6644cc554400d802a000c0f48fe900c23da2005c0150006002404480410002003406581e9264a58fc0c580871002007c70a879d24ce070c005400d8012383a000c0430082003401e80010156000499287f720de062c5a9826300123ddc0438098808701640064001800200247f6400180860facabc96230802000413187f720de4d3c02883eb08021fe489991952c46098cabc80010a2e0054001805304d6528c8d9804480a700540018f7f08460de2028d4db002a000c028825529e2014a028ce67016a3b0a021c01500063c5c0f78f44807b00340208e290086005400180ab03d10036020806d007a00540018051001a01a402a8fa880a301a4028861900df0f7c12d91b30b66502c0aa404180ce030403080410119016602c806f002a000c79a962304c609ac8d98f3880b300540018de480ab016402a406f802a000c7894069801a00540018f1c80b300348b4404188c601041fc806900b1010602080c104aa0f7c00a800d04b646649b380710272003c30c83ad042d003e12d940b001d01b60068f5280c700240068f908083003403780091bd637e463a8c7700c500f66fe800d801a00f4020400d80ce0fac00694a3018100360048f6100da019c00483eb00ee3f641b28403031658fc400800d003e1e7476e81c101fa0544740406d808200242d995fd1fad010607080090081014600a800300f50106028801525aa01b429d85ad008101de2708fd880a33f7402885111ec2095468681b880a3014403c801480a301447b0919b2b490146036801514d218641c48511165248cc9c187f90eda44cc0418051233653e432c93830ff21db404187ff10a60054001808914da0a3c0e380270ac601da041c015000607a46f5914d1cbd01ee003870909d6058a036c08d00da005494380a7053a02ba036c06d00cf019c0f4406d801201b47b480611ff101b60048fdd00da139c202407984b6429c145905e80db0fa4036825928c501b61f48009294637aa033c003002b002400a8da080bf41bc03340158182017c106801500b101861f594a2802b077400a405584aa01e200ac05f0b7201540608619002a0f7c101962d0115005600a806100d90056060801507d610043fb906f24a2409a00ac05f018200541f48268802b0f6c06095cd00f657fc00a8b071d3d01ee02a90328017002c70b4079a9460564423405580f20024705805507b614d412d94f3073e466410480c9251101ae1fc825b05ca0b84035407980be083406040778ed24d7a02fc0091b42033c030805e80ab015408e4073a18a03a4408804f809e4afa036cfb100ab00246d080c107d6015408d805880d30f7c172406384d6588c00483e906fe4e0c14794cb2ad61ffc000802710a6520c6ab90670a32) (ReplayFast.packedGroup 5 0x4bcc0e583f92bfa00348f980530dea00ac01e822900b500ae02985b30c2608b40124029801600b404480c70012095c0148025005a002406385b3000257f400691f300a61bd412b94110ed6042c26b803e8053002c0e5818b005213f441483b313fd00a60058025005200cc0158098805b00041ed9199005a000c035816f02ca00540e5802f00c100b68d98263018e002c02a8024805711a4005800103961e24030843101a9001e12b80071089005e01a808680030004050803500e6021c0228051004a0fc400b81b1005600240638003174a095c12280148057000400b802b217e02640128035010e01cc04b816f06be00340638003002a1fac01e85b304b608c48ec8255029a01dc566402b804a00d404380730bce00ac004803b018d00ae00b8025006a021c03980c7000600543f5803d008200b40294017806a021c03980250002002c02180170012006c9788099018e2e943b582e120de56041f140178086002c012802907e201cc1bf8001002e02648528779226600e4006802b008d00e61fc8097011e00d404380af07be118c2ce85b10856455200bc00100e6025c0478169012a4d94054846f0302068c00b80390029010e0058025005200d404380730396010c00482592585010e01a80870002031c00581cb03164bf440b800c8077516c01483f100360dfc12b8537192a1d5c2ac876b0cbe144c13287ed01c60db458b84a7080e20bc025883522ca1f0c35587f280574fec048401780422d5498f4001806a01cc0008086800f0eec92c400180c2001c00080c700760092000c017000e000400483a1001a10e40158785013100ae1d0808300190006018800900160e840008439013d005e0158007002e010c02e807100da018c3f5853701261dc400c908d02a6019a021c00700ba010c04987eb00c5010e003805d00e200ac036801900ce136c032804313d21de48ca83b880cb0174038802b00da01a400c80670d86001c031806f00ca005c0b286e104aa0d9c541841704b6495408b81eb174501bea2f8779232a49d202ec1cb005603b4006402b80c2001c01580c700ba072a01dc0170a6e1dbc3b3876b0fda41bc12b802107e2156498f8b1704ce099406d803a80bb005c29b876f0ece1dac837825700420fd409a92b30326064413280250077005c1bf80e30fda095c24592c5192a0db40528227229500ae00380c700c200ac012402f82460262015c009005600ec00c807b005b09541b3815680570f7c3f5801701ea58b4037802c800f00540398061000e00ac001800b000601740a78001087205fc051402b800e000c04380c7004a002c5d28257029e1dcc142855901ca)) (q (ReplayFast.packedGroup 4 0x4b6c19d816f0009002e00a8011018e021c0168037001500460088087002b004c0274011818e000e001802d29f62104837925100290006010801900460e24000801b00c2016400180c70016013404c80950021006e0168023018e021c13583f70036009433f805100ad00965d293c128e5008e01680c700060064030804500a201cc0058031010e2c6412b80230a225044919800c802343144088011043209d2010c015005a0fdc01780c680330084005802900e6053c0098059004a00640634029805200ac00a8031811e029a015c03100260084050800b00b2027406383f704d6040a014c087002600840058051008a01648a68023018d008601680290042031c841802b0ef100be1358253108900b6009805880571db40ad808c8053000c00a4019ab92448a00bc00b018e021c12a825b002e4d9c089809d1509005e30c91810a6a5452009c017000f031c01680090052000c00a8007002600f2003c02d0012031c0148003002a48bc3b5906f0ee61f5426982570b66000400c95fd001a00ac0038263049e0be4123402b87f2014c37a802a8033148c0168009018e00a40018015245e1dc4846876b20de025c04780010b72072c00c89e900a600940d28099025202b40a9800c8053031c01680090b6600040058029002a0084917876b20de) (q (ReplayFast.packedGroup 2 0x4496d8013000a05bc0274005802642d404590b501020012008c26126ce0052005c0030002007400740038002002401680c704d6002c1fb80190022000c9b2818100fa01243bc40038022031c01694fb000600dc420805f00f10066063802d002253ec00180371082007c75a40118016004c23a808704be) (ReplayFast.packedGroup 1 0x1800d001200140018001005a003c00581b10ac2031c01380732c62001400385b9002e01ca004c0010011001604380010012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33234 : (runProg 6 (evenMask 217) (s33234,get4 s33234 0) p33234).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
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
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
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
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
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
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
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
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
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
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z852 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z951 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1372 := (m.upC 26 0 [30, 10] (by decide))
  have Z1374 := (m.upC 26 0 [18, 10] (by decide))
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
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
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
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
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
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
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
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2552 := (m.upC 49 0 [51, 53, 57] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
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
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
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
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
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
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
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
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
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
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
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
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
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
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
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
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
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
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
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
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4143 := (m.poolC true [13, 28] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 50] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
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
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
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
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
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
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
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
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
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
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [58] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [24] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6065 := (m.poolC false [5, 34] [24] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [58] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6073 := (m.poolC false [5, 43] [24] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [24] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 43] [58] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 51] [58] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 12] [24] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 12] [58] 0 1 (by decide))
  have Z6185 := (m.poolC false [9, 23] [24] 0 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [58] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [58] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [24] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [24] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [58] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 51] [24] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 54] [24] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [58] 0 1 (by decide))
  have Z6245 := (m.poolC false [12, 23] [24] 0 0 (by decide))
  have Z6248 := (m.poolC false [12, 23] [58] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 33] [58] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 34] [58] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6266 := (m.poolC false [12, 43] [24] 1 0 (by decide))
  have Z6268 := (m.poolC false [12, 43] [58] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 45] [58] 0 1 (by decide))
  have Z6278 := (m.poolC false [12, 51] [24] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 53] [58] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 43] [24] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [58] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 46] [58] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 51] [58] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6465 := (m.poolC false [23, 43] [24] 0 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [24] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [58] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 45] [24] 0 0 (by decide))
  have Z6471 := (m.poolC false [23, 45] [58] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 51] [58] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [24] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 43] [24] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [24] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 43] [58] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [58] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 45] [58] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 43] [24] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [24] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 43] [58] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [58] 0 1 (by decide))
  have Z6577 := (m.poolC false [34, 45] [24] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 45] [58] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6585 := (m.poolC false [34, 51] [24] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6597 := (m.poolC false [34, 63] [24] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 63] [58] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6601 := (m.poolC false [39, 43] [24] 0 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [24] 1 0 (by decide))
  have Z6603 := (m.poolC false [39, 43] [58] 0 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [58] 0 1 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6607 := (m.poolC false [39, 45] [58] 0 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 45] [58] 0 1 (by decide))
  have Z6633 := (m.poolC false [43, 46] [24] 0 0 (by decide))
  have Z6634 := (m.poolC false [43, 46] [24] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 46] [58] 0 1 (by decide))
  have Z6637 := (m.poolC false [43, 51] [24] 0 0 (by decide))
  have Z6640 := (m.poolC false [43, 51] [58] 0 1 (by decide))
  have Z6642 := (m.poolC false [43, 53] [24] 1 0 (by decide))
  have Z6646 := (m.poolC false [43, 54] [24] 1 0 (by decide))
  have Z6656 := (m.poolC false [45, 46] [58] 0 1 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6668 := (m.poolC false [45, 54] [58] 0 1 (by decide))
  have Z6672 := (m.poolC false [45, 63] [58] 0 1 (by decide))
  have Z6674 := (m.poolC false [46, 51] [24] 1 0 (by decide))
  have Z6677 := (m.poolC false [46, 53] [24] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 43, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 45, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 46, 53] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h7 h8 h30 h36 h38 h44 h56 h66 h71 h82 h85 h88 h94 h99 h104 h108
  have u7 := posOk (f:=f) (i:=7) ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mpr h7)
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u71 := negOk (f:=f) (i:=71) (fun eq => h71 ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u81 := (R u85 (R u82 (R u65 Z862 65) 82) 85)
  have u18 := (R u82 Z883 82)
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u7 (R u1 Z207 1) 7) 37)
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have good : Claims4 f s33234 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3696,(R (R (R Z7799 u44 44) u104 104) u108 108),(R u1 Z3 1)⟩,⟨(R u82 (R (R Z930 u66 66) u81 81) 82),(R (R Z4780 u8 8) u56 56),(R u82 (R (R Z930 u66 66) u81 81) 82),(R u82 (R (R Z930 u66 66) u81 81) 82)⟩,⟨(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),(R Z5716 u36 36),(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56)⟩,⟨Z2850,Z6996,Z2850,Z2850⟩⟩,⟨⟨Z390,Z3886,Z390,Z390⟩,⟨(R (R Z1224 u8 8) u56 56),Z4918,(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨(R Z2351 u38 38),(R (R Z6076 u44 44) u108 108),(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨(R u57 (R u27 Z3015 27) 57),(R (R (R Z7258 u44 44) u99 99) u108 108),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨(R Z591 u44 44),Z4256,(R Z591 u44 44),(R Z591 u44 44)⟩,⟨(R u85 Z1493 85),(R Z5151 u36 36),(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨(R (R Z2486 u104 104) u108 108),Z6554,(R (R Z2486 u104 104) u108 108),(R (R Z2486 u104 104) u108 108)⟩,⟨Z3259,Z7386,Z3259,Z3259⟩⟩,⟨⟨Z724,Z4544,Z724,Z724⟩,⟨(R u37 (R u1 Z1672 1) 37),(R Z5376 u36 36),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2685,Z6774,Z2685,Z2685⟩,⟨Z3390,(R Z7674 u88 88),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3758,(R (R Z7818 u44 44) u108 108),(R u7 (R u1 Z89 1) 7)⟩,⟨Z989,(R Z4826 u8 8),Z989,Z989⟩,⟨(R Z2139 u44 44),(R Z5773 u36 36),(R Z2139 u44 44),(R Z2139 u44 44)⟩,⟨(R u57 Z2915 57),(R Z7013 u104 104),(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨Z459,(R (R Z4035 u8 8) u56 56),Z459,Z459⟩,⟨(R u82 Z1348 82),Z5061,(R u82 Z1348 82),(R u82 Z1348 82)⟩,⟨Z2378,(R Z6202 u104 104),Z2378,Z2378⟩,⟨(R Z3102 u108 108),(R (R Z7277 u44 44) u108 108),(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨(R Z639 u5 5),Z4336,(R Z639 u5 5),(R Z639 u5 5)⟩,⟨(R u30 Z1515 30),Z5176,(R u30 Z1515 30),(R u30 Z1515 30)⟩,⟨Z2570,(R Z6592 u99 99),Z2570,Z2570⟩,⟨Z3292,(R Z7455 u99 99),Z3292,Z3292⟩⟩,⟨⟨Z763,Z4612,Z763,Z763⟩,⟨(R Z1786 u36 36),Z5461,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u37 Z2706 37),(R (R (R Z6849 u44 44) u99 99) u108 108),(R u37 Z2706 37),(R u37 Z2706 37)⟩,⟨Z3483,(R Z7744 u104 104),Z3483,Z3483⟩⟩⟩,⟨⟨⟨Z173,Z3810,Z7837,Z173⟩,⟨(R Z1040 u88 88),(R Z4856 u8 8),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R Z2169 u108 108),(R Z5847 u56 56),(R Z2169 u108 108),(R Z2169 u108 108)⟩,⟨(R u121 Z2939 121),Z7033,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z495,Z4112,Z495,Z495⟩,⟨(R u91 Z1387 91),Z5091,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2411,Z6278,Z2411,Z2411⟩,⟨Z3158,(R Z7337 u88 88),Z3158,Z3158⟩⟩,⟨⟨Z675,Z4412,Z675,Z675⟩,⟨(R u27 Z1565 27),Z5214,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2594,(R (R Z6634 u44 44) u108 108),Z2594,Z2594⟩,⟨Z3308,Z7477,Z3308,Z3308⟩⟩,⟨⟨(R Z801 u8 8),Z4684,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨(R u101 Z1889 101),(R Z5504 u56 56),(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨(R (R Z2774 u38 38) u56 56),(R Z6909 u104 104),(R (R Z2774 u38 38) u56 56),(R (R Z2774 u38 38) u56 56)⟩,⟨Z3574,Z7761,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R (R (R Z270 u5 5) u8 8) u38 38),Z3859,(R (R (R Z270 u5 5) u8 8) u38 38),(R (R (R Z270 u5 5) u8 8) u38 38)⟩,⟨(R u82 Z1140 82),(R (R Z4885 u8 8) u56 56),(R u82 Z1140 82),(R u82 Z1140 82)⟩,⟨(R u37 Z2294 37),(R Z5994 u99 99),(R u37 Z2294 37),(R u37 Z2294 37)⟩,⟨(R u57 Z2955 57),(R (R Z7230 u88 88) u104 104),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u91 Z546 91),Z4188,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u27 Z1403 27),Z5127,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2444,(R (R (R Z6466 u44 44) u88 88) u108 108),Z2444,Z2444⟩,⟨(R Z3208 u94 94),(R Z7366 u99 99),(R Z3208 u94 94),(R Z3208 u94 94)⟩⟩,⟨⟨(R u30 Z691 30),Z4484,(R u30 Z691 30),(R u30 Z691 30)⟩,⟨(R u30 Z1608 30),(R (R Z5273 u36 36) u56 56),(R u30 Z1608 30),(R u30 Z1608 30)⟩,⟨Z2647,Z6726,Z2647,Z2647⟩,⟨Z3341,(R (R (R (R Z7653 u44 44) u88 88) u99 99) u108 108),Z3341,Z3341⟩⟩,⟨⟨Z818,(R (R Z4747 u8 8) u56 56),Z818,Z818⟩,⟨(R u101 Z1941 101),(R Z5616 u36 36),(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨Z2803,(R Z6934 u88 88),Z2803,Z2803⟩,⟨Z3620,(R (R (R Z7781 u44 44) u99 99) u108 108),Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3716,(R Z7803 u104 104),(R (R u1 Z18 1) u5 5)⟩,⟨(R u82 (R (R Z934 u66 66) u81 81) 82),(R Z4787 u8 8),(R u82 (R (R Z934 u66 66) u81 81) 82),(R u82 (R (R Z934 u66 66) u81 81) 82)⟩,⟨(R u57 Z2070 57),Z5737,(R u57 Z2070 57),(R u57 Z2070 57)⟩,⟨Z2856,(R (R Z7001 u99 99) u104 104),Z2856,Z2856⟩⟩,⟨⟨(R (R (R Z403 u71 71) u88 88) u104 104),(R Z3988 u8 8),(R (R (R Z403 u71 71) u88 88) u104 104),(R (R (R Z403 u71 71) u88 88) u104 104)⟩,⟨Z1254,Z4980,Z1254,Z1254⟩,⟨Z2358,Z6084,Z2358,Z2358⟩,⟨(R u121 (R u91 Z3041 91) 121),(R Z7264 u99 99),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z602,(R Z4276 u36 36),Z602,Z602⟩,⟨(R u30 Z1503 30),(R Z5155 u36 36),(R u30 Z1503 30),(R u30 Z1503 30)⟩,⟨(R u57 Z2499 57),(R (R Z6570 u99 99) u104 104),(R u57 Z2499 57),(R u57 Z2499 57)⟩,⟨Z3264,Z7392,Z3264,Z3264⟩⟩,⟨⟨(R u7 Z732 7),(R Z4560 u36 36),(R u7 Z732 7),(R u7 Z732 7)⟩,⟨Z1712,(R Z5381 u36 36),Z1712,Z1712⟩,⟨Z2689,(R Z6819 u88 88),Z2689,Z2689⟩,⟨Z3433,(R Z7680 u88 88),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3764,(R (R Z7822 u44 44) u108 108),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1008,(R Z4838 u8 8),Z1008,Z1008⟩,⟨Z2148,(R Z5778 u36 36),Z2148,Z2148⟩,⟨(R u57 Z2924 57),(R (R Z7017 u44 44) u108 108),(R u57 Z2924 57),(R u57 Z2924 57)⟩⟩,⟨⟨Z471,(R Z4048 u8 8),Z471,Z471⟩,⟨(R u27 Z1365 27),Z5067,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨Z2382,Z6218,Z2382,Z2382⟩,⟨(R u57 Z3110 57),Z7286,(R u57 Z3110 57),(R u57 Z3110 57)⟩⟩,⟨⟨Z647,(R Z4355 u56 56),Z647,Z647⟩,⟨(R u30 Z1519 30),Z5181,(R u30 Z1519 30),(R u30 Z1519 30)⟩,⟨(R u82 Z2577 82),(R (R (R Z6601 u44 44) u104 104) u108 108),(R u82 Z2577 82),(R u82 Z2577 82)⟩,⟨Z3296,(R Z7463 u104 104),Z3296,Z3296⟩⟩,⟨⟨Z773,(R Z4636 u56 56),Z773,Z773⟩,⟨Z1791,(R (R Z5469 u36 36) u56 56),Z1791,Z1791⟩,⟨(R u101 Z2732 101),(R Z6862 u104 104),(R u101 Z2732 101),(R u101 Z2732 101)⟩,⟨Z3515,(R (R Z7748 u44 44) u108 108),Z3515,Z3515⟩⟩⟩,⟨⟨⟨Z177,Z3816,Z7843,Z177⟩,⟨(R u85 (R (R Z1091 u69 69) u81 81) 85),(R (R Z4862 u8 8) u36 36),(R u85 (R (R Z1091 u69 69) u81 81) 85),(R u85 (R (R Z1091 u69 69) u81 81) 85)⟩,⟨(R Z2193 u44 44),Z5851,(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨(R u121 Z2943 121),(R Z7179 u99 99),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z504,Z4136,Z504,Z504⟩,⟨(R u91 Z1391 91),Z5095,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2427,(R Z6318 u104 104),Z2427,Z2427⟩,⟨(R u30 Z3178 30),(R Z7341 u88 88),(R u30 Z3178 30),(R u30 Z3178 30)⟩⟩,⟨⟨(R u30 Z679 30),(R Z4432 u36 36),(R u30 Z679 30),(R u30 Z679 30)⟩,⟨(R u27 Z1572 27),(R Z5231 u56 56),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2606,(R (R Z6642 u44 44) u108 108),Z2606,Z2606⟩,⟨Z3312,Z7482,Z3312,Z3312⟩⟩,⟨⟨Z805,Z4700,Z805,Z805⟩,⟨(R u101 Z1894 101),Z5508,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨Z2781,Z6914,Z2781,Z2781⟩,⟨Z3579,(R (R (R (R Z7769 u44 44) u99 99) u104 104) u108 108),Z3579,Z3579⟩⟩⟩,⟨⟨⟨Z288,Z3863,Z288,Z288⟩,⟨Z1157,(R (R Z4890 u8 8) u56 56),Z1157,Z1157⟩,⟨(R u101 Z2311 101),Z6034,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R u121 Z2975 121),(R Z7234 u88 88),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R u91 Z555 91),Z4208,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u91 Z1423 91),Z5133,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2451,(R Z6474 u88 88),Z2451,Z2451⟩,⟨Z3232,(R Z7371 u104 104),Z3232,Z3232⟩⟩,⟨⟨Z702,(R Z4500 u56 56),Z702,Z702⟩,⟨(R u30 Z1622 30),(R Z5308 u56 56),(R u30 Z1622 30),(R u30 Z1622 30)⟩,⟨Z2662,(R Z6752 u88 88),Z2662,Z2662⟩,⟨Z3359,(R (R Z7658 u88 88) u99 99),Z3359,Z3359⟩⟩,⟨⟨Z822,(R (R Z4758 u8 8) u36 36),Z822,Z822⟩,⟨(R u37 Z1961 37),Z5650,(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨Z2819,(R Z6972 u88 88),Z2819,Z2819⟩,⟨Z3637,(R Z7785 u99 99),Z3637,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u69 69) u81 81),Z3722,(R Z7807 u104 104),(R (R (R (R u65 Z34 65) u66 66) u69 69) u81 81)⟩,⟨(R u27 Z951 27),(R Z4797 u8 8),(R u27 Z951 27),(R u27 Z951 27)⟩,⟨(R u121 Z2102 121),Z5750,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨Z2887,(R Z7005 u99 99),Z2887,Z2887⟩⟩,⟨⟨(R u1 Z411 1),(R Z4004 u8 8),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z4995,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨Z2366,Z6098,Z2366,Z2366⟩,⟨(R Z3075 u44 44),(R Z7268 u104 104),(R Z3075 u44 44),(R Z3075 u44 44)⟩⟩,⟨⟨Z612,(R Z4300 u56 56),Z612,Z612⟩,⟨(R u30 Z1507 30),Z5162,(R u30 Z1507 30),(R u30 Z1507 30)⟩,⟨Z2541,(R (R (R Z6575 u44 44) u99 99) u108 108),Z2541,Z2541⟩,⟨Z3270,(R (R Z7426 u88 88) u104 104),Z3270,Z3270⟩⟩,⟨⟨(R u7 Z742 7),(R (R Z4576 u36 36) u56 56),(R u7 Z742 7),(R u7 Z742 7)⟩,⟨(R (R Z1735 u36 36) u38 38),Z5415,(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨Z2693,(R Z6826 u88 88),Z2693,Z2693⟩,⟨Z3443,(R (R (R Z7734 u44 44) u99 99) u108 108),Z3443,Z3443⟩⟩⟩,⟨⟨⟨Z141,Z3783,(R (R Z7826 u44 44) u108 108),Z141⟩,⟨Z1014,(R (R Z4845 u8 8) u56 56),Z1014,Z1014⟩,⟨Z2161,(R (R Z5783 u36 36) u56 56),Z2161,Z2161⟩,⟨(R u57 Z2929 57),(R (R Z7021 u44 44) u108 108),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z477,Z4072,Z477,Z477⟩,⟨(R u91 Z1378 91),Z5072,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2389,(R Z6248 u88 88),Z2389,Z2389⟩,⟨(R u57 Z3118 57),Z7290,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨(R Z666 u69 69),Z4368,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u30 Z1524 30),(R Z5187 u56 56),(R u30 Z1524 30),(R u30 Z1524 30)⟩,⟨Z2581,(R Z6605 u104 104),Z2581,Z2581⟩,⟨Z3300,(R (R Z7468 u44 44) u108 108),Z3300,Z3300⟩⟩,⟨⟨Z777,Z4656,Z777,Z777⟩,⟨(R (R Z1867 u99 99) u104 104),Z5479,(R (R Z1867 u99 99) u104 104),(R (R Z1867 u99 99) u104 104)⟩,⟨(R u101 Z2740 101),Z6869,(R u101 Z2740 101),(R u101 Z2740 101)⟩,⟨Z3545,(R (R Z7752 u44 44) u108 108),Z3545,Z3545⟩⟩⟩,⟨⟨⟨Z187,Z3823,Z7849,Z187⟩,⟨Z1095,(R (R Z4866 u8 8) u36 36),Z1095,Z1095⟩,⟨(R (R Z2220 u99 99) u108 108),(R Z5870 u56 56),(R (R Z2220 u99 99) u108 108),(R (R Z2220 u99 99) u108 108)⟩,⟨(R u57 Z2947 57),Z7185,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R Z510 u66 66),Z4148,(R Z510 u66 66),(R Z510 u66 66)⟩,⟨(R u27 Z1395 27),(R Z5111 u56 56),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2432,Z6332,Z2432,Z2432⟩,⟨Z3192,Z7357,Z3192,Z3192⟩⟩,⟨⟨(R u30 Z683 30),Z4452,(R u30 Z683 30),(R u30 Z683 30)⟩,⟨(R u91 Z1586 91),Z5242,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2621,Z6666,Z2621,Z2621⟩,⟨Z3316,(R (R Z7644 u88 88) u104 104),Z3316,Z3316⟩⟩,⟨⟨Z810,(R Z4716 u56 56),Z810,Z810⟩,⟨(R u101 Z1899 101),Z5591,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2794,(R Z6923 u99 99),Z2794,Z2794⟩,⟨Z3598,(R (R Z7773 u99 99) u104 104),Z3598,Z3598⟩⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z3874,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,⟨(R u85 Z1187 85),(R (R Z4900 u8 8) u56 56),(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨(R u101 Z2320 101),(R Z6056 u88 88),(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R u121 Z2979 121),(R Z7249 u104 104),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z565,Z4224,Z565,Z565⟩,⟨(R u91 Z1427 91),Z5137,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R Z2461 u44 44),(R Z6536 u99 99),(R Z2461 u44 44),(R Z2461 u44 44)⟩,⟨Z3239,(R Z7376 u104 104),Z3239,Z3239⟩⟩,⟨⟨Z710,(R Z4516 u36 36),Z710,Z710⟩,⟨Z1651,Z5341,Z1651,Z1651⟩,⟨Z2676,Z6759,Z2676,Z2676⟩,⟨Z3376,(R (R Z7664 u88 88) u104 104),Z3376,Z3376⟩⟩,⟨⟨Z827,(R (R Z4764 u8 8) u56 56),Z827,Z827⟩,⟨(R u37 (R u7 Z1971 7) 37),(R Z5689 u56 56),(R u37 (R u7 Z1971 7) 37),(R u37 (R u7 Z1971 7) 37)⟩,⟨(R Z2830 u56 56),(R Z6977 u88 88),(R Z2830 u56 56),(R Z2830 u56 56)⟩,⟨Z3661,(R Z7790 u99 99),Z3661,Z3661⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3745,(R Z7812 u104 104),(R u1 Z40 1)⟩,⟨(R u91 Z979 91),(R (R Z4803 u8 8) u36 36),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z2122,(R Z5767 u36 36),Z2122,Z2122⟩,⟨(R (R Z2908 u88 88) u104 104),(R (R (R Z7009 u44 44) u104 104) u108 108),(R (R Z2908 u88 88) u104 104),(R (R Z2908 u88 88) u104 104)⟩⟩,⟨⟨(R u65 Z443 65),(R Z4020 u8 8),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1307,(R Z5020 u36 36),Z1307,Z1307⟩,⟨Z2371,(R Z6188 u88 88),Z2371,Z2371⟩,⟨Z3096,(R (R Z7273 u44 44) u108 108),Z3096,Z3096⟩⟩,⟨⟨(R Z616 u108 108),Z4320,(R Z616 u108 108),(R Z616 u108 108)⟩,⟨(R u30 Z1511 30),Z5171,(R u30 Z1511 30),(R u30 Z1511 30)⟩,⟨Z2558,(R Z6580 u99 99),Z2558,Z2558⟩,⟨Z3277,(R Z7431 u88 88),Z3277,Z3277⟩⟩,⟨⟨Z753,Z4596,Z753,Z753⟩,⟨(R Z1760 u66 66),(R Z5439 u56 56),(R Z1760 u66 66),(R Z1760 u66 66)⟩,⟨Z2697,Z6842,Z2697,Z2697⟩,⟨Z3470,(R Z7740 u99 99),Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),Z3789,Z7833,(R (R Z164 u8 8) u36 36)⟩,⟨(R u82 Z1029 82),(R (R Z4849 u8 8) u36 36),(R u82 Z1029 82),(R u82 Z1029 82)⟩,⟨(R Z2165 u108 108),(R Z5798 u56 56),(R Z2165 u108 108),(R Z2165 u108 108)⟩,⟨(R u121 Z2933 121),Z7026,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z484,Z4088,Z484,Z484⟩,⟨(R u91 Z1382 91),(R Z5084 u56 56),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2394,(R Z6264 u104 104),Z2394,Z2394⟩,⟨(R u121 Z3143 121),Z7303,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨Z671,Z4388,Z671,Z671⟩,⟨(R u27 Z1554 27),Z5191,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u82 Z2585 82),(R Z6626 u104 104),(R u82 Z2585 82),(R u82 Z2585 82)⟩,⟨Z3304,(R (R Z7472 u44 44) u108 108),Z3304,Z3304⟩⟩,⟨⟨Z787,Z4668,Z787,Z787⟩,⟨(R u37 Z1879 37),(R Z5490 u56 56),(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2753,Z6901,Z2753,Z2753⟩,⟨Z3564,Z7756,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3833,(R Z191 u66 66),(R Z191 u66 66)⟩,⟨(R u30 Z1115 30),(R Z4876 u8 8),(R u30 Z1115 30),(R u30 Z1115 30)⟩,⟨(R u37 Z2281 37),Z5966,(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨(R u57 Z2951 57),(R (R Z7195 u44 44) u108 108),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u27 Z522 27),Z4164,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u27 Z1399 27),Z5121,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2437,(R (R Z6458 u88 88) u99 99),Z2437,Z2437⟩,⟨Z3201,Z7361,Z3201,Z3201⟩⟩,⟨⟨(R u30 Z687 30),Z4468,(R u30 Z687 30),(R u30 Z687 30)⟩,⟨(R u91 Z1596 91),Z5253,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2642,Z6677,Z2642,Z2642⟩,⟨Z3326,(R Z7648 u88 88),Z3326,Z3326⟩⟩,⟨⟨Z814,Z4732,Z814,Z814⟩,⟨(R u101 Z1937 101),Z5599,(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨Z2798,Z6927,Z2798,Z2798⟩,⟨Z3613,(R (R (R Z7777 u44 44) u99 99) u108 108),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R (R u7 (R Z322 u5 5) 7) u8 8),Z3882,(R (R u7 (R Z322 u5 5) 7) u8 8),(R (R u7 (R Z322 u5 5) 7) u8 8)⟩,⟨Z1203,Z4908,Z1203,Z1203⟩,⟨Z2342,(R Z6068 u99 99),Z2342,Z2342⟩,⟨Z2998,Z7253,Z2998,Z2998⟩⟩,⟨⟨(R Z587 u44 44),(R Z4240 u56 56),(R Z587 u44 44),(R Z587 u44 44)⟩,⟨Z1447,(R Z5144 u56 56),Z1447,Z1447⟩,⟨Z2477,(R (R Z6543 u44 44) u108 108),Z2477,Z2477⟩,⟨Z3247,(R (R Z7380 u44 44) u108 108),Z3247,Z3247⟩⟩,⟨⟨(R Z720 u94 94),Z4532,(R Z720 u94 94),(R Z720 u94 94)⟩,⟨(R Z1657 u88 88),Z5361,(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨Z2680,(R Z6767 u88 88),Z2680,Z2680⟩,⟨Z3384,(R (R (R Z7670 u44 44) u88 88) u108 108),Z3384,Z3384⟩⟩,⟨⟨(R u82 Z920 82),(R Z4772 u8 8),(R u82 Z920 82),(R u82 Z920 82)⟩,⟨(R u101 Z1998 101),(R Z5710 u36 36),(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨Z2839,(R Z6992 u99 99),Z2839,Z2839⟩,⟨Z3690,(R Z7794 u99 99),Z3690,Z3690⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3707,(R (R (R Z7800 u44 44) u104 104) u108 108),(R u1 Z5 1)⟩,⟨(R u82 (R Z931 u81 81) 82),(R Z4781 u8 8),(R u82 (R Z931 u81 81) 82),(R u82 (R Z931 u81 81) 82)⟩,⟨(R (R (R Z2035 u8 8) u38 38) u56 56),(R Z5734 u56 56),(R (R (R Z2035 u8 8) u38 38) u56 56),(R (R (R Z2035 u8 8) u38 38) u56 56)⟩,⟨Z2853,Z6997,Z2853,Z2853⟩⟩,⟨⟨(R (R Z400 u71 71) u88 88),(R Z3976 u8 8),(R (R Z400 u71 71) u88 88),(R (R Z400 u71 71) u88 88)⟩,⟨(R (R Z1225 u8 8) u56 56),Z4919,(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,⟨(R Z2353 u38 38),Z6078,(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨(R u121 (R u91 Z3029 91) 121),(R Z7259 u99 99),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z592,Z4264,Z592,Z592⟩,⟨(R Z1496 u94 94),(R Z5152 u36 36),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R (R Z2487 u104 104) u108 108),Z6556,(R (R Z2487 u104 104) u108 108),(R (R Z2487 u104 104) u108 108)⟩,⟨Z3260,Z7387,Z3260,Z3260⟩⟩,⟨⟨(R u7 Z726 7),Z4548,(R u7 Z726 7),(R u7 Z726 7)⟩,⟨(R u101 (R u65 Z1692 65) 101),(R Z5377 u36 36),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨Z2686,Z6776,Z2686,Z2686⟩,⟨Z3415,(R Z7675 u88 88),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3760,(R (R Z7819 u44 44) u108 108),(R u1 Z92 1)⟩,⟨Z995,(R Z4827 u8 8),Z995,Z995⟩,⟨(R Z2140 u44 44),(R Z5774 u36 36),(R Z2140 u44 44),(R Z2140 u44 44)⟩,⟨(R u57 Z2917 57),(R Z7014 u104 104),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z462,(R (R Z4036 u8 8) u56 56),Z462,Z462⟩,⟨(R u82 Z1353 82),Z5062,(R u82 Z1353 82),(R u82 Z1353 82)⟩,⟨Z2379,(R Z6204 u104 104),Z2379,Z2379⟩,⟨(R Z3103 u108 108),Z7280,(R Z3103 u108 108),(R Z3103 u108 108)⟩⟩,⟨⟨(R Z640 u5 5),Z4340,(R Z640 u5 5),(R Z640 u5 5)⟩,⟨(R u30 Z1516 30),Z5177,(R u30 Z1516 30),(R u30 Z1516 30)⟩,⟨(R u82 Z2571 82),(R Z6597 u99 99),(R u82 Z2571 82),(R u82 Z2571 82)⟩,⟨Z3293,(R Z7460 u99 99),Z3293,Z3293⟩⟩,⟨⟨Z766,Z4616,Z766,Z766⟩,⟨(R Z1787 u36 36),Z5462,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u37 Z2708 37),(R Z6852 u99 99),(R u37 Z2708 37),(R u37 Z2708 37)⟩,⟨Z3486,(R Z7745 u104 104),Z3486,Z3486⟩⟩⟩,⟨⟨⟨Z174,Z3811,Z7838,Z174⟩,⟨(R u85 Z1070 85),(R Z4857 u8 8),(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨Z2170,(R Z5848 u56 56),Z2170,Z2170⟩,⟨(R u121 Z2940 121),Z7034,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z497,Z4116,Z497,Z497⟩,⟨(R u91 Z1388 91),(R Z5092 u36 36),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2414,Z6284,Z2414,Z2414⟩,⟨Z3172,(R Z7338 u88 88),Z3172,Z3172⟩⟩,⟨⟨Z676,Z4416,Z676,Z676⟩,⟨(R u27 Z1566 27),Z5215,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2597,(R (R Z6636 u44 44) u108 108),Z2597,Z2597⟩,⟨Z3309,Z7478,Z3309,Z3309⟩⟩,⟨⟨(R Z802 u8 8),Z4688,(R Z802 u8 8),(R Z802 u8 8)⟩,⟨(R u101 Z1890 101),(R Z5505 u56 56),(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨(R (R Z2776 u38 38) u56 56),(R (R Z6910 u44 44) u108 108),(R (R Z2776 u38 38) u56 56),(R (R Z2776 u38 38) u56 56)⟩,⟨Z3575,Z7763,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R (R (R Z271 u5 5) u8 8) u38 38),Z3860,(R (R (R Z271 u5 5) u8 8) u38 38),(R (R (R Z271 u5 5) u8 8) u38 38)⟩,⟨Z1148,(R Z4886 u8 8),Z1148,Z1148⟩,⟨(R u101 Z2304 101),(R (R Z6002 u44 44) u108 108),(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u57 Z2956 57),(R (R (R Z7231 u44 44) u88 88) u108 108),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u91 Z548 91),Z4196,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u27 Z1404 27),(R Z5128 u36 36),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2445,(R (R (R Z6468 u44 44) u88 88) u108 108),Z2445,Z2445⟩,⟨(R Z3209 u94 94),(R Z7367 u99 99),(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩,⟨⟨Z698,Z4488,Z698,Z698⟩,⟨(R u30 Z1617 30),(R Z5276 u36 36),(R u30 Z1617 30),(R u30 Z1617 30)⟩,⟨Z2649,Z6727,Z2649,Z2649⟩,⟨Z3351,(R (R Z7654 u88 88) u99 99),Z3351,Z3351⟩⟩,⟨⟨Z819,(R Z4751 u8 8),Z819,Z819⟩,⟨(R Z1957 u104 104),(R Z5634 u56 56),(R Z1957 u104 104),(R Z1957 u104 104)⟩,⟨Z2804,Z6936,Z2804,Z2804⟩,⟨Z3632,(R Z7782 u99 99),Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3718,(R Z7804 u104 104),(R u65 Z25 65)⟩,⟨Z936,(R (R Z4789 u8 8) u36 36),Z936,Z936⟩,⟨(R u121 Z2093 121),(R Z5747 u56 56),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨Z2857,(R (R (R Z7002 u44 44) u99 99) u108 108),Z2857,Z2857⟩⟩,⟨⟨(R (R (R Z404 u71 71) u88 88) u104 104),(R Z3992 u8 8),(R (R (R Z404 u71 71) u88 88) u104 104),(R (R (R Z404 u71 71) u88 88) u104 104)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z4986,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2361,Z6087,Z2361,Z2361⟩,⟨Z3052,(R (R (R Z7265 u44 44) u104 104) u108 108),Z3052,Z3052⟩⟩,⟨⟨Z603,Z4280,Z603,Z603⟩,⟨(R u30 Z1504 30),(R Z5156 u36 36),(R u30 Z1504 30),(R u30 Z1504 30)⟩,⟨(R u57 Z2503 57),(R (R Z6572 u99 99) u104 104),(R u57 Z2503 57),(R u57 Z2503 57)⟩,⟨Z3265,Z7393,Z3265,Z3265⟩⟩,⟨⟨(R u7 Z733 7),(R Z4564 u36 36),(R u7 Z733 7),(R u7 Z733 7)⟩,⟨Z1732,(R Z5399 u56 56),Z1732,Z1732⟩,⟨Z2690,(R (R (R Z6822 u44 44) u88 88) u108 108),Z2690,Z2690⟩,⟨Z3437,(R Z7682 u88 88),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3775,(R (R Z7823 u44 44) u108 108),(R u65 Z116 65)⟩,⟨Z1009,(R (R Z4839 u8 8) u36 36),Z1009,Z1009⟩,⟨Z2150,(R (R Z5779 u36 36) u56 56),Z2150,Z2150⟩,⟨(R u57 Z2926 57),(R (R Z7018 u44 44) u108 108),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z472,Z4052,Z472,Z472⟩,⟨(R u27 Z1372 27),(R Z5069 u56 56),(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨Z2383,Z6226,Z2383,Z2383⟩,⟨(R u57 Z3111 57),Z7287,(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩,⟨⟨Z650,(R Z4356 u56 56),Z650,Z650⟩,⟨(R u30 Z1520 30),Z5182,(R u30 Z1520 30),(R u30 Z1520 30)⟩,⟨Z2578,(R (R (R Z6602 u44 44) u104 104) u108 108),Z2578,Z2578⟩,⟨Z3297,(R Z7464 u104 104),Z3297,Z3297⟩⟩,⟨⟨(R Z774 u71 71),Z4644,(R Z774 u71 71),(R Z774 u71 71)⟩,⟨Z1860,(R Z5472 u36 36),Z1860,Z1860⟩,⟨(R u101 Z2734 101),(R (R Z6863 u44 44) u108 108),(R u101 Z2734 101),(R u101 Z2734 101)⟩,⟨Z3539,(R (R Z7749 u44 44) u108 108),Z3539,Z3539⟩⟩⟩,⟨⟨⟨Z184,Z3817,Z7844,Z184⟩,⟨(R u85 (R Z1092 u69 69) 85),(R (R Z4863 u8 8) u36 36),(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,⟨Z2209,Z5852,Z2209,Z2209⟩,⟨(R u121 Z2944 121),(R Z7180 u104 104),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R Z506 u66 66),Z4140,(R Z506 u66 66),(R Z506 u66 66)⟩,⟨(R u91 Z1392 91),(R Z5098 u56 56),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2429,(R Z6320 u104 104),Z2429,Z2429⟩,⟨Z3179,(R Z7354 u104 104),Z3179,Z3179⟩⟩,⟨⟨Z680,Z4436,Z680,Z680⟩,⟨(R u91 Z1580 91),Z5235,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2613,(R (R Z6646 u44 44) u108 108),Z2613,Z2613⟩,⟨Z3313,Z7483,Z3313,Z3313⟩⟩,⟨⟨Z806,Z4704,Z806,Z806⟩,⟨(R u101 Z1895 101),Z5516,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2790,Z6917,Z2790,Z2790⟩,⟨Z3589,(R (R Z7770 u99 99) u104 104),Z3589,Z3589⟩⟩⟩,⟨⟨⟨Z289,Z3864,Z289,Z289⟩,⟨(R u7 Z1158 7),(R Z4892 u8 8),(R u7 Z1158 7),(R u7 Z1158 7)⟩,⟨(R u101 Z2313 101),Z6038,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u121 Z2976 121),(R Z7235 u88 88),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u91 Z557 91),Z4212,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u91 Z1424 91),(R Z5134 u56 56),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2455,(R Z6476 u88 88),Z2455,Z2455⟩,⟨Z3233,(R Z7372 u104 104),Z3233,Z3233⟩⟩,⟨⟨Z704,Z4504,Z704,Z704⟩,⟨Z1626,(R Z5323 u56 56),Z1626,Z1626⟩,⟨(R (R Z2673 u36 36) u56 56),Z6754,(R (R Z2673 u36 36) u56 56),(R (R Z2673 u36 36) u56 56)⟩,⟨Z3372,(R (R (R (R Z7660 u44 44) u88 88) u104 104) u108 108),Z3372,Z3372⟩⟩,⟨⟨Z823,(R Z4759 u8 8),Z823,Z823⟩,⟨(R u37 (R u7 Z1962 7) 37),(R Z5665 u36 36),(R u37 (R u7 Z1962 7) 37),(R u37 (R u7 Z1962 7) 37)⟩,⟨Z2824,(R (R Z6973 u88 88) u99 99),Z2824,Z2824⟩,⟨Z3641,(R Z7786 u99 99),Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3724,(R Z7808 u104 104),(R u1 Z36 1)⟩,⟨(R u27 Z954 27),(R Z4800 u8 8),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u121 Z2106 121),Z5751,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨Z2890,(R Z7006 u99 99),Z2890,Z2890⟩⟩,⟨⟨(R u65 Z434 65),(R Z4008 u8 8),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z4997,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2367,Z6170,Z2367,Z2367⟩,⟨(R Z3076 u44 44),(R Z7270 u104 104),(R Z3076 u44 44),(R Z3076 u44 44)⟩⟩,⟨⟨(R Z613 u108 108),Z4304,(R Z613 u108 108),(R Z613 u108 108)⟩,⟨(R u30 Z1508 30),Z5163,(R u30 Z1508 30),(R u30 Z1508 30)⟩,⟨Z2547,(R (R (R Z6576 u44 44) u99 99) u108 108),Z2547,Z2547⟩,⟨Z3271,(R (R (R Z7427 u44 44) u88 88) u108 108),Z3271,Z3271⟩⟩,⟨⟨(R u7 Z744 7),(R Z4580 u36 36),(R u7 Z744 7),(R u7 Z744 7)⟩,⟨(R Z1737 u38 38),Z5417,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2694,(R Z6839 u99 99),Z2694,Z2694⟩,⟨Z3446,(R Z7735 u99 99),Z3446,Z3446⟩⟩⟩,⟨⟨⟨Z149,Z3784,(R (R Z7828 u44 44) u108 108),Z149⟩,⟨(R u82 Z1018 82),(R Z4846 u8 8),(R u82 Z1018 82),(R u82 Z1018 82)⟩,⟨Z2162,(R (R Z5785 u36 36) u56 56),Z2162,Z2162⟩,⟨(R u121 Z2930 121),Z7022,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z478,Z4076,Z478,Z478⟩,⟨(R u91 Z1379 91),Z5074,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2390,Z6256,Z2390,Z2390⟩,⟨(R u121 Z3132 121),Z7297,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨(R Z668 u69 69),Z4372,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u30 Z1525 30),(R Z5188 u56 56),(R u30 Z1525 30),(R u30 Z1525 30)⟩,⟨(R u82 Z2582 82),(R Z6607 u104 104),(R u82 Z2582 82),(R u82 Z2582 82)⟩,⟨Z3301,(R (R Z7469 u44 44) u108 108),Z3301,Z3301⟩⟩,⟨⟨Z778,(R Z4659 u56 56),Z778,Z778⟩,⟨(R (R Z1868 u99 99) u108 108),Z5481,(R (R Z1868 u99 99) u108 108),(R (R Z1868 u99 99) u108 108)⟩,⟨(R u101 (R u85 Z2742 85) 101),Z6871,(R u101 (R u85 Z2742 85) 101),(R u101 (R u85 Z2742 85) 101)⟩,⟨Z3546,(R (R Z7753 u44 44) u108 108),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R Z188 u66 66),Z3824,(R Z188 u66 66),(R Z188 u66 66)⟩,⟨(R u30 Z1109 30),(R (R Z4867 u8 8) u36 36),(R u30 Z1109 30),(R u30 Z1109 30)⟩,⟨(R (R Z2221 u99 99) u108 108),(R Z5871 u56 56),(R (R Z2221 u99 99) u108 108),(R (R Z2221 u99 99) u108 108)⟩,⟨(R u57 Z2948 57),Z7186,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R Z511 u66 66),(R Z4152 u36 36),(R Z511 u66 66),(R Z511 u66 66)⟩,⟨(R u27 Z1396 27),Z5115,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2433,Z6336,Z2433,Z2433⟩,⟨Z3195,Z7358,Z3195,Z3195⟩⟩,⟨⟨Z684,(R Z4456 u56 56),Z684,Z684⟩,⟨(R u91 Z1590 91),(R Z5243 u56 56),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2627,Z6668,Z2627,Z2627⟩,⟨Z3317,(R (R (R Z7645 u44 44) u88 88) u108 108),Z3317,Z3317⟩⟩,⟨⟨Z811,(R Z4720 u56 56),Z811,Z811⟩,⟨(R u101 Z1901 101),Z5593,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2795,(R Z6924 u104 104),Z2795,Z2795⟩,⟨Z3602,(R (R Z7774 u99 99) u104 104),Z3602,Z3602⟩⟩⟩,⟨⟨⟨(R Z297 u69 69),Z3875,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R u85 Z1189 85),(R Z4901 u8 8),(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨(R u101 Z2322 101),Z6062,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R u121 Z2980 121),(R (R Z7250 u44 44) u108 108),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z567,Z4228,Z567,Z567⟩,⟨(R u91 Z1428 91),(R Z5138 u36 36),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2464,(R Z6540 u104 104),Z2464,Z2464⟩,⟨Z3240,(R (R Z7377 u44 44) u108 108),Z3240,Z3240⟩⟩,⟨⟨Z712,Z4520,Z712,Z712⟩,⟨(R (R Z1653 u88 88) u94 94),Z5347,(R (R Z1653 u88 88) u94 94),(R (R Z1653 u88 88) u94 94)⟩,⟨Z2677,Z6761,Z2677,Z2677⟩,⟨Z3378,(R (R (R Z7667 u44 44) u88 88) u108 108),Z3378,Z3378⟩⟩,⟨⟨Z828,(R Z4765 u8 8),Z828,Z828⟩,⟨(R u37 Z1972 37),(R Z5694 u56 56),(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨Z2834,(R Z6978 u88 88),Z2834,Z2834⟩,⟨Z3663,(R Z7791 u99 99),Z3663,Z3663⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3746,(R Z7814 u104 104),(R u1 Z42 1)⟩,⟨(R u91 Z980 91),(R (R Z4809 u8 8) u56 56),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z2134,(R (R Z5770 u36 36) u56 56),Z2134,Z2134⟩,⟨(R (R Z2909 u88 88) u104 104),(R Z7010 u104 104),(R (R Z2909 u88 88) u104 104),(R (R Z2909 u88 88) u104 104)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4024 u8 8),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u30 Z1319 30),(R Z5038 u56 56),(R u30 Z1319 30),(R u30 Z1319 30)⟩,⟨Z2374,Z6194,Z2374,Z2374⟩,⟨(R Z3099 u108 108),(R (R Z7274 u44 44) u108 108),(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨(R Z617 u108 108),Z4324,(R Z617 u108 108),(R Z617 u108 108)⟩,⟨(R u30 Z1512 30),Z5172,(R u30 Z1512 30),(R u30 Z1512 30)⟩,⟨Z2562,(R Z6582 u99 99),Z2562,Z2562⟩,⟨Z3280,(R Z7445 u104 104),Z3280,Z3280⟩⟩,⟨⟨Z754,Z4600,Z754,Z754⟩,⟨(R Z1761 u66 66),Z5441,(R Z1761 u66 66),(R Z1761 u66 66)⟩,⟨Z2699,Z6843,Z2699,Z2699⟩,⟨Z3472,(R (R (R Z7741 u44 44) u104 104) u108 108),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u36 36),Z3792,Z7834,(R (R Z166 u8 8) u36 36)⟩,⟨(R u82 Z1030 82),(R Z4850 u8 8),(R u82 Z1030 82),(R u82 Z1030 82)⟩,⟨(R Z2166 u108 108),(R Z5812 u56 56),(R Z2166 u108 108),(R Z2166 u108 108)⟩,⟨(R u121 Z2934 121),Z7027,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z488,Z4096,Z488,Z488⟩,⟨(R u91 Z1383 91),Z5085,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2395,(R (R Z6266 u44 44) u108 108),Z2395,Z2395⟩,⟨(R u121 Z3144 121),(R Z7333 u88 88),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z672,Z4396,Z672,Z672⟩,⟨(R u27 Z1558 27),Z5192,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u82 Z2586 82),(R Z6628 u104 104),(R u82 Z2586 82),(R u82 Z2586 82)⟩,⟨Z3305,(R (R Z7473 u44 44) u108 108),Z3305,Z3305⟩⟩,⟨⟨Z790,Z4672,Z790,Z790⟩,⟨(R u37 Z1880 37),Z5492,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2758,Z6902,Z2758,Z2758⟩,⟨Z3566,Z7757,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R Z193 u66 66),Z3835,(R Z193 u66 66),(R Z193 u66 66)⟩,⟨(R u85 (R u82 Z1127 82) 85),(R (R Z4879 u8 8) u56 56),(R u85 (R u82 Z1127 82) 85),(R u85 (R u82 Z1127 82) 85)⟩,⟨(R u37 Z2284 37),Z5968,(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨(R u57 Z2952 57),Z7196,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u27 Z531 27),(R Z4176 u56 56),(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u27 Z1400 27),Z5122,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2438,(R (R Z6460 u88 88) u99 99),Z2438,Z2438⟩,⟨Z3205,(R (R Z7362 u99 99) u104 104),Z3205,Z3205⟩⟩,⟨⟨(R u30 Z688 30),Z4472,(R u30 Z688 30),(R u30 Z688 30)⟩,⟨(R u91 Z1597 91),(R Z5254 u56 56),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R Z2644 u99 99),Z6715,(R Z2644 u99 99),(R Z2644 u99 99)⟩,⟨Z3327,(R Z7649 u88 88),Z3327,Z3327⟩⟩,⟨⟨Z815,(R Z4734 u8 8),Z815,Z815⟩,⟨(R u101 Z1938 101),Z5600,(R u101 Z1938 101),(R u101 Z1938 101)⟩,⟨Z2800,Z6928,Z2800,Z2800⟩,⟨Z3614,(R (R (R Z7778 u44 44) u99 99) u108 108),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R (R u7 (R Z323 u5 5) 7) u8 8),Z3883,(R (R u7 (R Z323 u5 5) 7) u8 8),(R (R u7 (R Z323 u5 5) 7) u8 8)⟩,⟨Z1206,Z4909,Z1206,Z1206⟩,⟨Z2345,(R (R Z6073 u44 44) u108 108),Z2345,Z2345⟩,⟨(R u57 (R u27 Z3003 27) 57),Z7254,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R Z588 u44 44),Z4244,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R Z1473 u21 21),Z5147,(R Z1473 u21 21),(R Z1473 u21 21)⟩,⟨(R (R Z2482 u104 104) u108 108),(R (R Z6544 u44 44) u108 108),(R (R Z2482 u104 104) u108 108),(R (R Z2482 u104 104) u108 108)⟩,⟨Z3251,(R (R Z7382 u44 44) u108 108),Z3251,Z3251⟩⟩,⟨⟨(R Z721 u94 94),Z4536,(R Z721 u94 94),(R Z721 u94 94)⟩,⟨(R (R Z1658 u88 88) u94 94),Z5366,(R (R Z1658 u88 88) u94 94),(R (R Z1658 u88 88) u94 94)⟩,⟨Z2681,Z6769,Z2681,Z2681⟩,⟨Z3385,(R (R (R Z7671 u44 44) u88 88) u108 108),Z3385,Z3385⟩⟩,⟨⟨(R u82 Z922 82),(R Z4775 u8 8),(R u82 Z922 82),(R u82 Z922 82)⟩,⟨(R (R (R Z2009 u71 71) u99 99) u104 104),(R (R Z5713 u36 36) u56 56),(R (R (R Z2009 u71 71) u99 99) u104 104),(R (R (R Z2009 u71 71) u99 99) u104 104)⟩,⟨Z2840,(R Z6993 u104 104),Z2840,Z2840⟩,⟨Z3691,(R Z7795 u99 99),Z3691,Z3691⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3708,(R (R (R Z7801 u44 44) u104 104) u108 108),(R u1 Z9 1)⟩,⟨(R u82 (R (R Z932 u66 66) u81 81) 82),(R Z4782 u8 8),(R u82 (R (R Z932 u66 66) u81 81) 82),(R u82 (R (R Z932 u66 66) u81 81) 82)⟩,⟨(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56),Z5735,(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56),(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56)⟩,⟨Z2854,Z6998,Z2854,Z2854⟩⟩,⟨⟨(R (R Z401 u71 71) u104 104),(R Z3980 u8 8),(R (R Z401 u71 71) u104 104),(R (R Z401 u71 71) u104 104)⟩,⟨(R (R Z1226 u8 8) u56 56),(R Z4962 u56 56),(R (R Z1226 u8 8) u56 56),(R (R Z1226 u8 8) u56 56)⟩,⟨(R Z2354 u38 38),Z6080,(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨(R u121 (R u91 Z3038 91) 121),(R Z7261 u99 99),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z593,Z4268,Z593,Z593⟩,⟨(R u30 Z1501 30),(R (R Z5153 u36 36) u56 56),(R u30 Z1501 30),(R u30 Z1501 30)⟩,⟨(R u57 Z2490 57),Z6562,(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3262,Z7388,Z3262,Z3262⟩⟩,⟨⟨Z728,Z4552,Z728,Z728⟩,⟨(R u101 (R u65 Z1703 65) 101),(R (R Z5378 u36 36) u56 56),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2687,Z6777,Z2687,Z2687⟩,⟨Z3417,(R Z7676 u88 88),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3762,(R (R Z7820 u44 44) u108 108),(R u7 (R u1 Z99 1) 7)⟩,⟨Z999,(R (R Z4828 u8 8) u36 36),Z999,Z999⟩,⟨(R Z2141 u44 44),(R (R Z5775 u36 36) u56 56),(R Z2141 u44 44),(R Z2141 u44 44)⟩,⟨(R u57 Z2918 57),(R Z7015 u104 104),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z463,(R Z4040 u8 8),Z463,Z463⟩,⟨(R Z1356 u94 94),Z5065,(R Z1356 u94 94),(R Z1356 u94 94)⟩,⟨Z2380,(R (R Z6206 u44 44) u108 108),Z2380,Z2380⟩,⟨Z3105,Z7281,Z3105,Z3105⟩⟩,⟨⟨(R Z642 u5 5),Z4344,(R Z642 u5 5),(R Z642 u5 5)⟩,⟨(R u30 Z1517 30),(R Z5179 u56 56),(R u30 Z1517 30),(R u30 Z1517 30)⟩,⟨Z2573,(R Z6599 u99 99),Z2573,Z2573⟩,⟨Z3294,(R (R (R Z7461 u44 44) u104 104) u108 108),Z3294,Z3294⟩⟩,⟨⟨(R Z771 u71 71),Z4620,(R Z771 u71 71),(R Z771 u71 71)⟩,⟨(R Z1788 u36 36),Z5463,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R Z2722 u21 21),(R Z6855 u99 99),(R Z2722 u21 21),(R Z2722 u21 21)⟩,⟨Z3508,(R Z7746 u104 104),Z3508,Z3508⟩⟩⟩,⟨⟨⟨Z175,Z3813,Z7839,Z175⟩,⟨(R u85 Z1077 85),(R Z4858 u8 8),(R u85 Z1077 85),(R u85 Z1077 85)⟩,⟨Z2181,(R Z5849 u56 56),Z2181,Z2181⟩,⟨(R u121 Z2941 121),(R Z7176 u88 88),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z498,Z4124,Z498,Z498⟩,⟨(R u91 Z1389 91),Z5093,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2418,(R Z6304 u88 88),Z2418,Z2418⟩,⟨(R u30 Z3173 30),(R Z7339 u88 88),(R u30 Z3173 30),(R u30 Z3173 30)⟩⟩,⟨⟨(R u30 Z677 30),Z4424,(R u30 Z677 30),(R u30 Z677 30)⟩,⟨(R u27 Z1570 27),(R Z5218 u56 56),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2600,(R (R Z6637 u44 44) u108 108),Z2600,Z2600⟩,⟨Z3310,Z7479,Z3310,Z3310⟩⟩,⟨⟨(R Z803 u8 8),Z4692,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨(R u101 Z1891 101),Z5506,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R (R Z2777 u38 38) u56 56),Z6911,(R (R Z2777 u38 38) u56 56),(R (R Z2777 u38 38) u56 56)⟩,⟨Z3577,Z7764,Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R (R Z272 u5 5) u38 38),Z3861,(R (R Z272 u5 5) u38 38),(R (R Z272 u5 5) u38 38)⟩,⟨(R u7 Z1154 7),(R Z4887 u8 8),(R u7 Z1154 7),(R u7 Z1154 7)⟩,⟨(R u101 Z2307 101),Z6010,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u121 Z2973 121),(R Z7232 u88 88),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u91 Z550 91),Z4200,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u91 Z1421 91),Z5131,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2449,(R Z6469 u88 88),Z2449,Z2449⟩,⟨(R Z3210 u94 94),(R Z7369 u99 99),(R Z3210 u94 94),(R Z3210 u94 94)⟩⟩,⟨⟨Z699,Z4492,Z699,Z699⟩,⟨(R u30 Z1620 30),(R Z5294 u56 56),(R u30 Z1620 30),(R u30 Z1620 30)⟩,⟨Z2651,Z6728,Z2651,Z2651⟩,⟨Z3352,(R (R Z7655 u88 88) u99 99),Z3352,Z3352⟩⟩,⟨⟨Z820,(R Z4752 u8 8),Z820,Z820⟩,⟨(R u37 Z1959 37),(R Z5639 u56 56),(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨Z2805,(R (R Z6939 u44 44) u108 108),Z2805,Z2805⟩,⟨Z3633,(R Z7783 u99 99),Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3719,(R Z7805 u104 104),(R u65 Z27 65)⟩,⟨(R u27 Z941 27),(R Z4792 u8 8),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u121 Z2096 121),(R Z5748 u56 56),(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨Z2858,(R Z7003 u99 99),Z2858,Z2858⟩⟩,⟨⟨(R (R Z405 u88 88) u104 104),(R Z3996 u8 8),(R (R Z405 u88 88) u104 104),(R (R Z405 u88 88) u104 104)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z4989,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2362,Z6088,Z2362,Z2362⟩,⟨(R Z3073 u44 44),(R Z7266 u104 104),(R Z3073 u44 44),(R Z3073 u44 44)⟩⟩,⟨⟨Z605,Z4292,Z605,Z605⟩,⟨(R u30 Z1505 30),Z5159,(R u30 Z1505 30),(R u30 Z1505 30)⟩,⟨(R u121 Z2516 121),(R (R (R Z6573 u44 44) u99 99) u108 108),(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3267,Z7395,Z3267,Z3267⟩⟩,⟨⟨Z737,(R Z4568 u36 36),Z737,Z737⟩,⟨(R (R Z1733 u36 36) u38 38),Z5401,(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨Z2691,(R Z6823 u88 88),Z2691,Z2691⟩,⟨Z3439,(R Z7683 u88 88),Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3776,(R (R Z7824 u44 44) u108 108),(R u65 Z117 65)⟩,⟨(R Z1011 u18 18),(R Z4840 u8 8),(R Z1011 u18 18),(R Z1011 u18 18)⟩,⟨Z2152,(R Z5780 u36 36),Z2152,Z2152⟩,⟨(R u57 Z2927 57),(R (R Z7019 u44 44) u108 108),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z473,Z4056,Z473,Z473⟩,⟨(R u27 Z1374 27),Z5070,(R u27 Z1374 27),(R u27 Z1374 27)⟩,⟨Z2385,Z6232,Z2385,Z2385⟩,⟨(R u57 Z3112 57),Z7288,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z654,Z4360,Z654,Z654⟩,⟨(R u30 Z1521 30),(R Z5183 u56 56),(R u30 Z1521 30),(R u30 Z1521 30)⟩,⟨Z2579,(R (R (R Z6603 u44 44) u104 104) u108 108),Z2579,Z2579⟩,⟨Z3298,(R Z7466 u104 104),Z3298,Z3298⟩⟩,⟨⟨(R Z775 u71 71),Z4648,(R Z775 u71 71),(R Z775 u71 71)⟩,⟨(R (R (R Z1865 u99 99) u104 104) u108 108),Z5474,(R (R (R Z1865 u99 99) u104 104) u108 108),(R (R (R Z1865 u99 99) u104 104) u108 108)⟩,⟨(R u101 (R u85 Z2736 85) 101),(R (R Z6866 u44 44) u108 108),(R u101 (R u85 Z2736 85) 101),(R u101 (R u85 Z2736 85) 101)⟩,⟨Z3540,(R (R Z7750 u44 44) u108 108),Z3540,Z3540⟩⟩⟩,⟨⟨⟨Z185,Z3818,Z7845,Z185⟩,⟨(R u85 (R (R Z1093 u69 69) u81 81) 85),(R (R (R Z4864 u8 8) u36 36) u56 56),(R u85 (R (R Z1093 u69 69) u81 81) 85),(R u85 (R (R Z1093 u69 69) u81 81) 85)⟩,⟨(R (R Z2217 u99 99) u108 108),(R Z5858 u56 56),(R (R Z2217 u99 99) u108 108),(R (R Z2217 u99 99) u108 108)⟩,⟨(R u121 Z2945 121),(R (R Z7181 u44 44) u108 108),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R Z507 u66 66),Z4143,(R Z507 u66 66),(R Z507 u66 66)⟩,⟨(R u91 Z1393 91),Z5100,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2430,(R (R Z6322 u44 44) u108 108),Z2430,Z2430⟩,⟨Z3186,(R (R Z7355 u44 44) u108 108),Z3186,Z3186⟩⟩,⟨⟨(R u30 Z681 30),Z4444,(R u30 Z681 30),(R u30 Z681 30)⟩,⟨(R u91 Z1584 91),Z5236,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2616,Z6656,Z2616,Z2616⟩,⟨Z3314,Z7488,Z3314,Z3314⟩⟩,⟨⟨Z808,Z4708,Z808,Z808⟩,⟨(R u101 Z1896 101),(R Z5550 u36 36),(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2791,(R Z6920 u88 88),Z2791,Z2791⟩,⟨Z3591,(R (R Z7771 u99 99) u104 104),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),Z3866,(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,⟨(R u7 Z1168 7),(R (R Z4898 u8 8) u56 56),(R u7 Z1168 7),(R u7 Z1168 7)⟩,⟨(R u101 Z2316 101),Z6040,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u121 Z2977 121),(R Z7236 u88 88),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u91 Z558 91),(R Z4216 u36 36),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u91 Z1425 91),Z5135,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R Z2458 u44 44),(R Z6480 u88 88),(R Z2458 u44 44),(R Z2458 u44 44)⟩,⟨Z3234,(R Z7373 u104 104),Z3234,Z3234⟩⟩,⟨⟨Z706,Z4508,Z706,Z706⟩,⟨Z1631,Z5327,Z1631,Z1631⟩,⟨Z2674,(R (R Z6757 u44 44) u108 108),Z2674,Z2674⟩,⟨Z3373,(R (R Z7661 u88 88) u104 104),Z3373,Z3373⟩⟩,⟨⟨Z825,(R Z4761 u8 8),Z825,Z825⟩,⟨(R u37 Z1969 37),(R (R Z5668 u36 36) u56 56),(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R Z2827 u56 56),(R (R (R Z6975 u44 44) u88 88) u108 108),(R Z2827 u56 56),(R Z2827 u56 56)⟩,⟨Z3642,(R Z7787 u99 99),Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3742,(R Z7810 u104 104),(R u1 Z37 1)⟩,⟨(R u91 Z967 91),(R Z4801 u8 8),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z2112,Z5752,Z2112,Z2112⟩,⟨Z2896,(R Z7007 u99 99),Z2896,Z2896⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4012 u8 8) u36 36),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5000,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2368,Z6172,Z2368,Z2368⟩,⟨(R Z3077 u44 44),(R Z7271 u104 104),(R Z3077 u44 44),(R Z3077 u44 44)⟩⟩,⟨⟨(R Z614 u108 108),Z4308,(R Z614 u108 108),(R Z614 u108 108)⟩,⟨(R u30 Z1509 30),Z5165,(R u30 Z1509 30),(R u30 Z1509 30)⟩,⟨Z2552,(R Z6577 u99 99),Z2552,Z2552⟩,⟨Z3274,(R Z7428 u88 88),Z3274,Z3274⟩⟩,⟨⟨Z747,(R Z4584 u36 36),Z747,Z747⟩,⟨Z1750,Z5431,Z1750,Z1750⟩,⟨Z2695,(R Z6840 u104 104),Z2695,Z2695⟩,⟨Z3463,(R Z7737 u99 99),Z3463,Z3463⟩⟩⟩,⟨⟨⟨Z155,Z3786,(R (R Z7830 u44 44) u108 108),Z155⟩,⟨(R u82 Z1019 82),(R Z4847 u8 8),(R u82 Z1019 82),(R u82 Z1019 82)⟩,⟨Z2163,(R Z5787 u36 36),Z2163,Z2163⟩,⟨(R u121 Z2931 121),Z7024,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z480,Z4080,Z480,Z480⟩,⟨(R u91 Z1380 91),Z5076,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2391,(R Z6258 u99 99),Z2391,Z2391⟩,⟨(R u121 Z3136 121),(R (R Z7300 u44 44) u108 108),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨(R Z669 u69 69),Z4380,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u30 Z1526 30),(R Z5189 u56 56),(R u30 Z1526 30),(R u30 Z1526 30)⟩,⟨(R u82 Z2583 82),(R Z6612 u104 104),(R u82 Z2583 82),(R u82 Z2583 82)⟩,⟨Z3302,(R (R Z7470 u44 44) u108 108),Z3302,Z3302⟩⟩,⟨⟨Z783,(R Z4660 u56 56),Z783,Z783⟩,⟨(R (R (R Z1869 u99 99) u104 104) u108 108),(R Z5484 u56 56),(R (R (R Z1869 u99 99) u104 104) u108 108),(R (R (R Z1869 u99 99) u104 104) u108 108)⟩,⟨(R u101 (R u85 Z2745 85) 101),Z6872,(R u101 (R u85 Z2745 85) 101),(R u101 (R u85 Z2745 85) 101)⟩,⟨Z3550,Z7754,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R Z189 u66 66),Z3825,(R Z189 u66 66),(R Z189 u66 66)⟩,⟨(R u30 Z1110 30),(R (R Z4872 u8 8) u56 56),(R u30 Z1110 30),(R u30 Z1110 30)⟩,⟨Z2276,Z5954,Z2276,Z2276⟩,⟨(R u57 Z2949 57),Z7192,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z512,Z4156,Z512,Z512⟩,⟨(R u27 Z1397 27),Z5116,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2434,(R Z6454 u88 88),Z2434,Z2434⟩,⟨Z3196,Z7359,Z3196,Z3196⟩⟩,⟨⟨(R u30 Z685 30),Z4460,(R u30 Z685 30),(R u30 Z685 30)⟩,⟨(R u91 Z1591 91),Z5245,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2633,Z6672,Z2633,Z2633⟩,⟨Z3319,(R Z7646 u88 88),Z3319,Z3319⟩⟩,⟨⟨Z812,Z4724,Z812,Z812⟩,⟨(R u101 (R Z1904 u69 69) 101),Z5595,(R u101 (R Z1904 u69 69) 101),(R u101 (R Z1904 u69 69) 101)⟩,⟨Z2796,(R (R Z6925 u44 44) u108 108),Z2796,Z2796⟩,⟨Z3603,(R (R Z7775 u99 99) u104 104),Z3603,Z3603⟩⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z3880,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,⟨(R (R Z1199 u71 71) u88 88),(R Z4902 u8 8),(R (R Z1199 u71 71) u88 88),(R (R Z1199 u71 71) u88 88)⟩,⟨Z2329,(R Z6065 u99 99),Z2329,Z2329⟩,⟨(R u121 Z2981 121),Z7251,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z576,Z4232,Z576,Z576⟩,⟨(R u91 Z1429 91),Z5139,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2465,(R (R Z6541 u44 44) u108 108),Z2465,Z2465⟩,⟨Z3245,(R (R Z7378 u44 44) u108 108),Z3245,Z3245⟩⟩,⟨⟨Z715,Z4524,Z715,Z715⟩,⟨(R (R Z1654 u88 88) u94 94),Z5356,(R (R Z1654 u88 88) u94 94),(R (R Z1654 u88 88) u94 94)⟩,⟨Z2678,Z6762,Z2678,Z2678⟩,⟨Z3380,(R (R (R Z7668 u44 44) u88 88) u108 108),Z3380,Z3380⟩⟩,⟨⟨Z829,(R Z4766 u8 8),Z829,Z829⟩,⟨(R u37 (R u7 Z1973 7) 37),Z5699,(R u37 (R u7 Z1973 7) 37),(R u37 (R u7 Z1973 7) 37)⟩,⟨Z2837,(R Z6979 u88 88),Z2837,Z2837⟩,⟨Z3670,(R Z7792 u99 99),Z3670,Z3670⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3749,(R Z7815 u104 104),(R u1 Z44 1)⟩,⟨(R u91 Z982 91),(R (R Z4816 u8 8) u36 36),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z2135,(R Z5771 u36 36),Z2135,Z2135⟩,⟨(R (R Z2910 u88 88) u104 104),(R Z7011 u104 104),(R (R Z2910 u88 88) u104 104),(R (R Z2910 u88 88) u104 104)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4028 u8 8),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R Z1331 u18 18),Z5058,(R Z1331 u18 18),(R Z1331 u18 18)⟩,⟨Z2376,Z6196,Z2376,Z2376⟩,⟨Z3100,(R (R Z7275 u44 44) u108 108),Z3100,Z3100⟩⟩,⟨⟨Z618,Z4328,Z618,Z618⟩,⟨(R u30 Z1513 30),(R Z5174 u56 56),(R u30 Z1513 30),(R u30 Z1513 30)⟩,⟨(R Z2563 u18 18),(R Z6584 u99 99),(R Z2563 u18 18),(R Z2563 u18 18)⟩,⟨Z3283,(R (R Z7446 u44 44) u108 108),Z3283,Z3283⟩⟩,⟨⟨Z757,Z4604,Z757,Z757⟩,⟨(R Z1762 u66 66),Z5443,(R Z1762 u66 66),(R Z1762 u66 66)⟩,⟨Z2700,Z6845,Z2700,Z2700⟩,⟨Z3475,(R Z7742 u104 104),Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),Z3799,Z7835,(R (R Z167 u8 8) u36 36)⟩,⟨(R u82 Z1031 82),(R Z4852 u8 8),(R u82 Z1031 82),(R u82 Z1031 82)⟩,⟨(R Z2167 u108 108),(R Z5819 u56 56),(R Z2167 u108 108),(R Z2167 u108 108)⟩,⟨(R u121 Z2935 121),Z7028,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z489,Z4100,Z489,Z489⟩,⟨(R u91 Z1384 91),Z5089,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2398,(R (R Z6268 u44 44) u108 108),Z2398,Z2398⟩,⟨(R u121 Z3150 121),(R (R Z7335 u88 88) u104 104),(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨Z673,Z4400,Z673,Z673⟩,⟨(R u27 Z1559 27),(R Z5204 u56 56),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R u82 Z2587 82),(R (R Z6632 u44 44) u108 108),(R u82 Z2587 82),(R u82 Z2587 82)⟩,⟨Z3306,Z7474,Z3306,Z3306⟩⟩,⟨⟨Z793,Z4676,Z793,Z793⟩,⟨(R u37 Z1885 37),Z5493,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2762,(R Z6905 u88 88),Z2762,Z2762⟩,⟨Z3568,Z7759,Z3568,Z3568⟩⟩⟩,⟨⟨⟨Z247,Z3854,Z247,Z247⟩,⟨(R u85 (R u82 Z1128 82) 85),(R Z4882 u8 8),(R u85 (R u82 Z1128 82) 85),(R u85 (R u82 Z1128 82) 85)⟩,⟨(R u37 Z2285 37),(R Z5982 u88 88),(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u57 Z2953 57),(R Z7228 u88 88),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u91 Z541 91),Z4180,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u27 Z1401 27),(R Z5123 u56 56),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2439,(R (R Z6462 u88 88) u104 104),Z2439,Z2439⟩,⟨(R Z3206 u94 94),(R (R (R Z7363 u44 44) u99 99) u108 108),(R Z3206 u94 94),(R Z3206 u94 94)⟩⟩,⟨⟨Z689,(R Z4476 u36 36),Z689,Z689⟩,⟨(R u91 Z1598 91),Z5256,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R Z2645 u99 99),(R (R Z6724 u44 44) u108 108),(R Z2645 u99 99),(R Z2645 u99 99)⟩,⟨Z3337,(R Z7650 u88 88),Z3337,Z3337⟩⟩,⟨⟨Z816,(R Z4740 u8 8),Z816,Z816⟩,⟨(R u101 Z1939 101),Z5606,(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨Z2801,Z6929,Z2801,Z2801⟩,⟨Z3616,(R (R (R Z7779 u44 44) u99 99) u108 108),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R (R u7 (R Z324 u5 5) 7) u8 8),Z3884,(R (R u7 (R Z324 u5 5) 7) u8 8),(R (R u7 (R Z324 u5 5) 7) u8 8)⟩,⟨Z1212,Z4910,Z1212,Z1212⟩,⟨Z2348,(R (R Z6074 u44 44) u108 108),Z2348,Z2348⟩,⟨(R u57 (R u27 Z3012 27) 57),Z7255,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R Z589 u44 44),Z4248,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R u85 Z1487 85),(R Z5148 u36 36),(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨(R (R Z2483 u104 104) u108 108),Z6548,(R (R Z2483 u104 104) u108 108),(R (R Z2483 u104 104) u108 108)⟩,⟨Z3257,Z7383,Z3257,Z3257⟩⟩,⟨⟨(R Z722 u94 94),(R Z4539 u56 56),(R Z722 u94 94),(R Z722 u94 94)⟩,⟨Z1659,Z5370,Z1659,Z1659⟩,⟨Z2682,(R (R Z6772 u44 44) u108 108),Z2682,Z2682⟩,⟨Z3386,(R (R (R Z7672 u44 44) u88 88) u108 108),Z3386,Z3386⟩⟩,⟨⟨(R u82 Z924 82),(R Z4776 u8 8),(R u82 Z924 82),(R u82 Z924 82)⟩,⟨(R (R (R Z2032 u36 36) u38 38) u56 56),(R Z5714 u36 36),(R (R (R Z2032 u36 36) u38 38) u56 56),(R (R (R Z2032 u36 36) u38 38) u56 56)⟩,⟨Z2841,(R (R Z6994 u44 44) u108 108),Z2841,Z2841⟩,⟨Z3692,(R (R (R Z7797 u44 44) u104 104) u108 108),Z3692,Z3692⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3712,(R (R (R Z7802 u44 44) u104 104) u108 108),(R u1 Z11 1)⟩,⟨(R u82 (R (R Z933 u66 66) u81 81) 82),(R Z4783 u8 8),(R u82 (R (R Z933 u66 66) u81 81) 82),(R u82 (R (R Z933 u66 66) u81 81) 82)⟩,⟨(R u57 Z2067 57),Z5736,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨Z2855,Z6999,Z2855,Z2855⟩⟩,⟨⟨(R (R (R Z402 u71 71) u88 88) u104 104),(R Z3984 u8 8),(R (R (R Z402 u71 71) u88 88) u104 104),(R (R (R Z402 u71 71) u88 88) u104 104)⟩,⟨(R (R Z1227 u8 8) u56 56),Z4979,(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,⟨(R Z2355 u38 38),Z6082,(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨(R u121 (R u91 Z3040 91) 121),(R Z7263 u99 99),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z596,Z4272,Z596,Z596⟩,⟨(R u30 Z1502 30),(R Z5154 u36 36),(R u30 Z1502 30),(R u30 Z1502 30)⟩,⟨(R u57 Z2497 57),Z6564,(R u57 Z2497 57),(R u57 Z2497 57)⟩,⟨Z3263,Z7389,Z3263,Z3263⟩⟩,⟨⟨(R u7 Z729 7),(R Z4556 u36 36),(R u7 Z729 7),(R u7 Z729 7)⟩,⟨(R u101 (R u65 Z1704 65) 101),(R Z5379 u36 36),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2688,Z6790,Z2688,Z2688⟩,⟨Z3432,(R Z7678 u88 88),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3763,(R (R Z7821 u44 44) u108 108),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1006,(R (R Z4834 u8 8) u56 56),Z1006,Z1006⟩,⟨(R Z2143 u44 44),(R Z5776 u36 36),(R Z2143 u44 44),(R Z2143 u44 44)⟩,⟨(R u57 Z2923 57),(R (R Z7016 u44 44) u108 108),(R u57 Z2923 57),(R u57 Z2923 57)⟩⟩,⟨⟨Z466,(R Z4044 u8 8),Z466,Z466⟩,⟨(R u27 Z1363 27),Z5066,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨Z2381,(R (R Z6208 u44 44) u108 108),Z2381,Z2381⟩,⟨(R u57 Z3106 57),Z7284,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨(R Z643 u5 5),Z4352,(R Z643 u5 5),(R Z643 u5 5)⟩,⟨(R u30 Z1518 30),Z5180,(R u30 Z1518 30),(R u30 Z1518 30)⟩,⟨(R u82 Z2574 82),(R Z6600 u99 99),(R u82 Z2574 82),(R u82 Z2574 82)⟩,⟨Z3295,(R Z7462 u104 104),Z3295,Z3295⟩⟩,⟨⟨(R Z772 u71 71),Z4624,(R Z772 u71 71),(R Z772 u71 71)⟩,⟨(R Z1789 u36 36),(R Z5466 u36 36),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u101 Z2729 101),(R (R (R Z6856 u44 44) u104 104) u108 108),(R u101 Z2729 101),(R u101 Z2729 101)⟩,⟨Z3512,(R Z7747 u104 104),Z3512,Z3512⟩⟩⟩,⟨⟨⟨Z176,Z3814,Z7840,Z176⟩,⟨(R u85 (R (R Z1089 u69 69) u81 81) 85),(R (R Z4861 u8 8) u36 36),(R u85 (R (R Z1089 u69 69) u81 81) 85),(R u85 (R (R Z1089 u69 69) u81 81) 85)⟩,⟨Z2188,Z5850,Z2188,Z2188⟩,⟨(R u121 Z2942 121),Z7178,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z501,Z4128,Z501,Z501⟩,⟨(R u91 Z1390 91),Z5094,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2425,(R Z6316 u99 99),Z2425,Z2425⟩,⟨(R u30 Z3174 30),(R Z7340 u88 88),(R u30 Z3174 30),(R u30 Z3174 30)⟩⟩,⟨⟨Z678,Z4428,Z678,Z678⟩,⟨(R u27 Z1571 27),Z5221,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2604,(R (R Z6640 u44 44) u108 108),Z2604,Z2604⟩,⟨Z3311,Z7481,Z3311,Z3311⟩⟩,⟨⟨Z804,(R Z4696 u56 56),Z804,Z804⟩,⟨(R u101 Z1892 101),Z5507,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨(R (R Z2779 u38 38) u56 56),Z6912,(R (R Z2779 u38 38) u56 56),(R (R Z2779 u38 38) u56 56)⟩,⟨Z3578,Z7766,Z3578,Z3578⟩⟩⟩,⟨⟨⟨Z287,Z3862,Z287,Z287⟩,⟨(R u7 Z1156 7),(R Z4888 u8 8),(R u7 Z1156 7),(R u7 Z1156 7)⟩,⟨(R u101 Z2310 101),Z6022,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u121 Z2974 121),(R Z7233 u88 88),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u91 Z554 91),Z4204,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u91 Z1422 91),Z5132,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2450,(R Z6471 u88 88),Z2450,Z2450⟩,⟨Z3211,(R (R (R Z7370 u44 44) u104 104) u108 108),Z3211,Z3211⟩⟩,⟨⟨Z701,Z4496,Z701,Z701⟩,⟨(R u30 Z1621 30),Z5301,(R u30 Z1621 30),(R u30 Z1621 30)⟩,⟨Z2656,Z6748,Z2656,Z2656⟩,⟨Z3353,(R (R Z7656 u88 88) u99 99),Z3353,Z3353⟩⟩,⟨⟨Z821,(R Z4756 u8 8),Z821,Z821⟩,⟨(R u37 Z1960 37),Z5644,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨Z2806,Z6940,Z2806,Z2806⟩,⟨Z3635,(R Z7784 u99 99),Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3721,(R Z7806 u104 104),(R u65 Z32 65)⟩,⟨(R u27 Z945 27),(R (R Z4795 u8 8) u56 56),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u121 Z2100 121),(R Z5749 u56 56),(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨Z2886,(R Z7004 u99 99),Z2886,Z2886⟩⟩,⟨⟨Z406,(R Z4000 u8 8),Z406,Z406⟩,⟨(R u57 (R u27 Z1269 27) 57),Z4990,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨Z2365,Z6094,Z2365,Z2365⟩,⟨Z3074,(R Z7267 u104 104),Z3074,Z3074⟩⟩,⟨⟨Z608,Z4296,Z608,Z608⟩,⟨(R u30 Z1506 30),(R Z5161 u56 56),(R u30 Z1506 30),(R u30 Z1506 30)⟩,⟨(R Z2537 u81 81),(R (R (R Z6574 u44 44) u99 99) u108 108),(R Z2537 u81 81),(R Z2537 u81 81)⟩,⟨Z3268,(R Z7424 u88 88),Z3268,Z3268⟩⟩,⟨⟨(R u7 Z739 7),(R Z4572 u36 36),(R u7 Z739 7),(R u7 Z739 7)⟩,⟨(R (R Z1734 u36 36) u38 38),(R Z5413 u56 56),(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨Z2692,(R Z6824 u88 88),Z2692,Z2692⟩,⟨Z3441,(R (R Z7733 u99 99) u104 104),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R (R Z139 u71 71) u99 99),Z3780,(R (R Z7825 u44 44) u108 108),(R (R Z139 u71 71) u99 99)⟩,⟨(R Z1013 u18 18),(R Z4842 u8 8),(R Z1013 u18 18),(R Z1013 u18 18)⟩,⟨Z2160,(R Z5782 u36 36),Z2160,Z2160⟩,⟨(R u57 Z2928 57),(R (R Z7020 u44 44) u108 108),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z475,Z4064,Z475,Z475⟩,⟨(R u27 Z1377 27),Z5071,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2388,(R Z6245 u88 88),Z2388,Z2388⟩,⟨(R u57 Z3117 57),Z7289,(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩,⟨⟨(R Z665 u69 69),Z4364,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u30 Z1522 30),Z5185,(R u30 Z1522 30),(R u30 Z1522 30)⟩,⟨(R u82 Z2580 82),(R (R (R Z6604 u44 44) u104 104) u108 108),(R u82 Z2580 82),(R u82 Z2580 82)⟩,⟨Z3299,(R Z7467 u104 104),Z3299,Z3299⟩⟩,⟨⟨(R Z776 u71 71),Z4652,(R Z776 u71 71),(R Z776 u71 71)⟩,⟨(R (R (R Z1866 u99 99) u104 104) u108 108),(R Z5477 u56 56),(R (R (R Z1866 u99 99) u104 104) u108 108),(R (R (R Z1866 u99 99) u104 104) u108 108)⟩,⟨(R u101 Z2738 101),(R (R Z6867 u44 44) u108 108),(R u101 Z2738 101),(R u101 Z2738 101)⟩,⟨Z3543,(R (R Z7751 u44 44) u108 108),Z3543,Z3543⟩⟩⟩,⟨⟨⟨Z186,Z3820,Z7846,Z186⟩,⟨(R u85 (R (R Z1094 u69 69) u81 81) 85),(R (R Z4865 u8 8) u36 36),(R u85 (R (R Z1094 u69 69) u81 81) 85),(R u85 (R (R Z1094 u69 69) u81 81) 85)⟩,⟨(R Z2219 u108 108),(R Z5869 u56 56),(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨Z2946,Z7182,Z2946,Z2946⟩⟩,⟨⟨(R Z509 u66 66),Z4144,(R Z509 u66 66),(R Z509 u66 66)⟩,⟨Z1394,Z5101,Z1394,Z1394⟩,⟨Z2431,(R (R Z6324 u44 44) u108 108),Z2431,Z2431⟩,⟨Z3187,Z7356,Z3187,Z3187⟩⟩,⟨⟨Z682,Z4448,Z682,Z682⟩,⟨(R u91 Z1585 91),Z5241,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2618,Z6664,Z2618,Z2618⟩,⟨Z3315,(R (R Z7643 u88 88) u99 99),Z3315,Z3315⟩⟩,⟨⟨Z809,(R Z4712 u56 56),Z809,Z809⟩,⟨(R u101 Z1898 101),Z5587,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2792,Z6922,Z2792,Z2792⟩,⟨Z3593,(R (R Z7772 u99 99) u104 104),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z3868,(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,⟨(R Z1170 u21 21),(R (R Z4899 u8 8) u56 56),(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨(R u101 Z2317 101),Z6044,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R u121 Z2978 121),(R Z7248 u99 99),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z560,Z4220,Z560,Z560⟩,⟨(R u91 Z1426 91),Z5136,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R Z2460 u44 44),(R Z6533 u99 99),(R Z2460 u44 44),(R Z2460 u44 44)⟩,⟨Z3236,(R Z7375 u104 104),Z3236,Z3236⟩⟩,⟨⟨Z708,Z4512,Z708,Z708⟩,⟨Z1642,Z5340,Z1642,Z1642⟩,⟨Z2675,Z6758,Z2675,Z2675⟩,⟨Z3375,(R (R Z7662 u88 88) u104 104),Z3375,Z3375⟩⟩,⟨⟨Z826,(R Z4762 u8 8),Z826,Z826⟩,⟨(R u37 Z1970 37),(R Z5671 u36 36),(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R Z2829 u56 56),(R Z6976 u88 88),(R Z2829 u56 56),(R Z2829 u56 56)⟩,⟨Z3645,(R Z7789 u99 99),Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3743,(R Z7811 u104 104),(R u1 Z39 1)⟩,⟨(R u91 Z971 91),(R Z4802 u8 8),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z2117,(R Z5760 u36 36),Z2117,Z2117⟩,⟨(R Z2907 u88 88),(R Z7008 u99 99),(R Z2907 u88 88),(R Z2907 u88 88)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4016 u8 8),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5003,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2370,(R Z6185 u88 88),Z2370,Z2370⟩,⟨Z3089,(R (R Z7272 u44 44) u108 108),Z3089,Z3089⟩⟩,⟨⟨(R Z615 u108 108),Z4312,(R Z615 u108 108),(R Z615 u108 108)⟩,⟨(R u30 Z1510 30),(R Z5168 u56 56),(R u30 Z1510 30),(R u30 Z1510 30)⟩,⟨Z2553,(R Z6579 u99 99),Z2553,Z2553⟩,⟨Z3276,(R Z7429 u88 88),Z3276,Z3276⟩⟩,⟨⟨Z751,(R Z4588 u36 36),Z751,Z751⟩,⟨Z1752,Z5432,Z1752,Z1752⟩,⟨Z2696,(R (R Z6841 u44 44) u108 108),Z2696,Z2696⟩,⟨Z3469,(R Z7739 u99 99),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),Z3787,(R (R Z7831 u44 44) u108 108),(R (R Z163 u8 8) u36 36)⟩,⟨Z1025,(R Z4848 u8 8),Z1025,Z1025⟩,⟨(R Z2164 u108 108),(R Z5788 u36 36),(R Z2164 u108 108),(R Z2164 u108 108)⟩,⟨(R u121 Z2932 121),Z7025,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z481,(R Z4084 u36 36),Z481,Z481⟩,⟨(R u91 Z1381 91),(R Z5078 u36 36),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2392,(R Z6260 u99 99),Z2392,Z2392⟩,⟨(R u121 Z3138 121),Z7301,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨(R Z670 u69 69),(R Z4384 u36 36),(R Z670 u69 69),(R Z670 u69 69)⟩,⟨Z1553,Z5190,Z1553,Z1553⟩,⟨Z2584,(R Z6624 u104 104),Z2584,Z2584⟩,⟨Z3303,(R (R Z7471 u44 44) u108 108),Z3303,Z3303⟩⟩,⟨⟨Z784,Z4664,Z784,Z784⟩,⟨(R (R Z1870 u104 104) u108 108),Z5487,(R (R Z1870 u104 104) u108 108),(R (R Z1870 u104 104) u108 108)⟩,⟨(R u101 (R u85 Z2746 85) 101),Z6875,(R u101 (R u85 Z2746 85) 101),(R u101 (R u85 Z2746 85) 101)⟩,⟨Z3551,Z7755,Z3551,Z3551⟩⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3830,(R Z190 u66 66),(R Z190 u66 66)⟩,⟨Z1111,(R Z4874 u8 8),Z1111,Z1111⟩,⟨(R u37 Z2278 37),Z5962,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u57 Z2950 57),(R Z7194 u104 104),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u27 Z518 27),Z4160,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u27 Z1398 27),(R Z5117 u36 36),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2435,(R Z6456 u88 88),Z2435,Z2435⟩,⟨Z3198,Z7360,Z3198,Z3198⟩⟩,⟨⟨Z686,Z4464,Z686,Z686⟩,⟨(R u91 Z1592 91),Z5247,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R Z2641 u99 99),Z6674,(R Z2641 u99 99),(R Z2641 u99 99)⟩,⟨Z3322,(R Z7647 u88 88),Z3322,Z3322⟩⟩,⟨⟨Z813,Z4728,Z813,Z813⟩,⟨(R u101 Z1936 101),Z5596,(R u101 Z1936 101),(R u101 Z1936 101)⟩,⟨Z2797,Z6926,Z2797,Z2797⟩,⟨Z3604,(R (R (R Z7776 u44 44) u99 99) u108 108),Z3604,Z3604⟩⟩⟩,⟨⟨⟨(R (R u7 (R Z321 u5 5) 7) u8 8),Z3881,(R (R u7 (R Z321 u5 5) 7) u8 8),(R (R u7 (R Z321 u5 5) 7) u8 8)⟩,⟨Z1202,(R Z4903 u8 8),Z1202,Z1202⟩,⟨Z2341,(R Z6067 u99 99),Z2341,Z2341⟩,⟨(R u121 Z2982 121),Z7252,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z582,Z4236,Z582,Z582⟩,⟨(R u91 Z1430 91),Z5140,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2471,(R (R Z6542 u44 44) u108 108),Z2471,Z2471⟩,⟨Z3246,(R (R Z7379 u44 44) u108 108),Z3246,Z3246⟩⟩,⟨⟨(R Z718 u94 94),Z4528,(R Z718 u94 94),(R Z718 u94 94)⟩,⟨(R (R Z1656 u88 88) u94 94),(R Z5359 u56 56),(R (R Z1656 u88 88) u94 94),(R (R Z1656 u88 88) u94 94)⟩,⟨Z2679,Z6763,Z2679,Z2679⟩,⟨Z3382,(R (R (R Z7669 u44 44) u88 88) u108 108),Z3382,Z3382⟩⟩,⟨⟨(R (R Z852 u18 18) u21 21),(R Z4767 u8 8),(R (R Z852 u18 18) u21 21),(R (R Z852 u18 18) u21 21)⟩,⟨(R u37 (R u7 Z1974 7) 37),Z5705,(R u37 (R u7 Z1974 7) 37),(R u37 (R u7 Z1974 7) 37)⟩,⟨Z2838,(R Z6980 u88 88),Z2838,Z2838⟩,⟨Z3689,(R Z7793 u99 99),Z3689,Z3689⟩⟩⟩⟩,⟨⟨⟨⟨Z88,Z3756,(R Z7816 u104 104),Z88⟩,⟨(R Z985 u81 81),(R (R Z4822 u8 8) u56 56),(R Z985 u81 81),(R Z985 u81 81)⟩,⟨(R Z2138 u44 44),(R Z5772 u36 36),(R Z2138 u44 44),(R Z2138 u44 44)⟩,⟨(R (R Z2911 u88 88) u104 104),(R Z7012 u104 104),(R (R Z2911 u88 88) u104 104),(R (R Z2911 u88 88) u104 104)⟩⟩,⟨⟨Z455,(R Z4032 u8 8),Z455,Z455⟩,⟨(R u82 Z1347 82),Z5060,(R u82 Z1347 82),(R u82 Z1347 82)⟩,⟨Z2377,(R Z6198 u99 99),Z2377,Z2377⟩,⟨(R Z3101 u108 108),(R (R Z7276 u44 44) u108 108),(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨Z621,(R Z4332 u36 36),Z621,Z621⟩,⟨(R u30 Z1514 30),Z5175,(R u30 Z1514 30),(R u30 Z1514 30)⟩,⟨(R Z2565 u18 18),(R Z6585 u99 99),(R Z2565 u18 18),(R Z2565 u18 18)⟩,⟨Z3291,(R (R (R Z7454 u44 44) u99 99) u108 108),Z3291,Z3291⟩⟩,⟨⟨Z760,(R Z4608 u56 56),Z760,Z760⟩,⟨(R Z1763 u66 66),(R Z5460 u56 56),(R Z1763 u66 66),(R Z1763 u66 66)⟩,⟨(R u37 Z2703 37),Z6846,(R u37 Z2703 37),(R u37 Z2703 37)⟩,⟨Z3479,(R Z7743 u104 104),Z3479,Z3479⟩⟩⟩,⟨⟨⟨Z172,Z3805,Z7836,Z172⟩,⟨Z1035,(R (R Z4855 u8 8) u56 56),Z1035,Z1035⟩,⟨Z2168,Z5829,Z2168,Z2168⟩,⟨(R u121 Z2937 121),Z7029,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z491,(R Z4108 u56 56),Z491,Z491⟩,⟨(R u91 Z1385 91),Z5090,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2401,Z6272,Z2401,Z2401⟩,⟨Z3155,(R (R (R Z7336 u44 44) u88 88) u108 108),Z3155,Z3155⟩⟩,⟨⟨(R u30 Z674 30),(R Z4408 u56 56),(R u30 Z674 30),(R u30 Z674 30)⟩,⟨(R u27 Z1560 27),Z5211,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2588,(R (R Z6633 u44 44) u108 108),Z2588,Z2588⟩,⟨Z3307,Z7475,Z3307,Z3307⟩⟩,⟨⟨Z796,(R Z4680 u56 56),Z796,Z796⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),(R Z5503 u56 56),(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,⟨Z2771,Z6907,Z2771,Z2771⟩,⟨Z3572,Z7760,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),Z3858,(R (R (R Z269 u5 5) u8 8) u38 38),(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨(R u85 Z1131 85),(R Z4883 u8 8),(R u85 Z1131 85),(R u85 Z1131 85)⟩,⟨(R u37 Z2291 37),Z5990,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u57 Z2954 57),(R (R Z7229 u88 88) u99 99),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u91 Z544 91),Z4184,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u27 Z1402 27),Z5124,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2443,(R (R (R Z6465 u44 44) u88 88) u108 108),Z2443,Z2443⟩,⟨(R Z3207 u94 94),(R Z7364 u99 99),(R Z3207 u94 94),(R Z3207 u94 94)⟩⟩,⟨⟨(R u30 Z690 30),Z4480,(R u30 Z690 30),(R u30 Z690 30)⟩,⟨Z1606,(R Z5264 u56 56),Z1606,Z1606⟩,⟨(R Z2646 u99 99),Z6725,(R Z2646 u99 99),(R Z2646 u99 99)⟩,⟨Z3339,(R (R (R Z7652 u88 88) u99 99) u104 104),Z3339,Z3339⟩⟩,⟨⟨Z817,(R Z4742 u8 8),Z817,Z817⟩,⟨(R u101 Z1940 101),Z5607,(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨Z2802,Z6931,Z2802,Z2802⟩,⟨Z3619,(R (R (R Z7780 u44 44) u99 99) u108 108),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u7 (R Z326 u5 5) 7),Z3885,(R u7 (R Z326 u5 5) 7),(R u7 (R Z326 u5 5) 7)⟩,⟨(R Z1222 u8 8),(R Z4917 u56 56),(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R Z2350 u38 38),(R (R Z6075 u44 44) u108 108),(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨(R u57 (R u27 Z3014 27) 57),(R (R Z7257 u99 99) u104 104),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨(R Z590 u44 44),Z4252,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u85 Z1488 85),(R Z5150 u36 36),(R u85 Z1488 85),(R u85 Z1488 85)⟩,⟨(R Z2485 u104 104),Z6552,(R Z2485 u104 104),(R Z2485 u104 104)⟩,⟨Z3258,Z7384,Z3258,Z3258⟩⟩,⟨⟨(R Z723 u94 94),(R Z4540 u56 56),(R Z723 u94 94),(R Z723 u94 94)⟩,⟨(R u37 (R u1 Z1666 1) 37),Z5372,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2684,Z6773,Z2684,Z2684⟩,⟨Z3388,(R Z7673 u88 88),Z3388,Z3388⟩⟩,⟨⟨(R u82 Z927 82),(R Z4777 u8 8),(R u82 Z927 82),(R u82 Z927 82)⟩,⟨(R (R (R Z2033 u8 8) u36 36) u38 38),(R Z5715 u36 36),(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R (R Z2033 u8 8) u36 36) u38 38)⟩,⟨Z2842,Z6995,Z2842,Z2842⟩,⟨Z3694,(R (R (R Z7798 u44 44) u104 104) u108 108),Z3694,Z3694⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33234 ok33234)
